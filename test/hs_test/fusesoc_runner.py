#+FHDR--------------------------------------------------------------------
# Copyright 2025-2026 Hasunosora IC Design Club
# SPDX-License-Identifier: Apache-2.0
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
# http://www.apache.org/licenses/LICENSE-2.0
#-------------------------------------------------------------------------
# FILE NAME: fusesoc_runner.py
# AUTHOR:    Onodera Tsusaki
# EMAIL:     apertureelectronic@outlook.com
#-------------------------------------------------------------------------
# RELEASE VERSION: 1.0
# VERSION DESCRIPTION: First Edition
#-------------------------------------------------------------------------
# RELEASES:
# VERSION    AUTHOR        RELEASE DATE  DESCRIPTION
# 1.0        O. Tsusaki    2026/12/08    First Edition
#-------------------------------------------------------------------------
# PURPOSE: Multi-simulator FuseSoC / Edalize / Cocotb simulation runner
#
#-FHDR--------------------------------------------------------------------

from __future__ import annotations

import functools
import hashlib
import os
import re
import shlex
import shutil
import stat
import subprocess
import sys
import tempfile
import warnings
import xml.etree.ElementTree as ET
from collections.abc import Mapping
from pathlib import Path
from typing import Any

from hs_test import CORES_ROOT, REPO_ROOT

# Derived test-runner paths
WAVE_SCRIPTS_DIR = REPO_ROOT / "test" / "wave_scripts"
DEFAULT_BUILD_ROOT = REPO_ROOT / "build" / "pytest"
TOOL_WRAPPER_DIR = DEFAULT_BUILD_ROOT / ".tool_wrappers"

# Supported waveform formats per simulator backend (first entry is preferred default)
SUPPORTED_WAVE_FORMATS: dict[str, tuple[str, ...]] = {
    "verilator": ("vcd", "fst"),
    "xcelium": ("ida", "shm"),
    "vcs": ("fsdb", "vpd"),
}
ALL_WAVE_FORMATS: tuple[str, ...] = ("auto", "vcd", "fst", "ida", "shm", "fsdb", "vpd")

# Build directory naming and error-reporting limits
MAX_PARAM_SIG_LEN = 64
PARAM_SIG_PREFIX_LEN = 48
PARAM_SIG_HASH_LEN = 10
ERROR_LOG_TAIL_CHARS = 4000


def resolve_wave_format(
    tool: str,
    wave_format: str = "auto",
    *,
    waves: bool = False,
    env: Mapping[str, str] | None = None,
) -> str | None:
    """Resolve the active waveform format for ``tool``, or ``None`` when disabled.

    Passing an explicit ``wave_format`` other than ``'auto'`` enables waveforms
    even when ``waves=False``.
    """
    fmt = wave_format.strip().lower()
    if fmt not in ALL_WAVE_FORMATS:
        valid = ", ".join(ALL_WAVE_FORMATS)
        raise ValueError(f"Unsupported --wave-format '{wave_format}' (choose from: {valid})")
    if not waves and fmt == "auto":
        return None

    supported = SUPPORTED_WAVE_FORMATS.get(tool)
    if supported is None:
        warnings.warn(
            f"--waves is not implemented for tool '{tool}' (ignored)",
            UserWarning,
            stacklevel=2,
        )
        return None

    cur_env = os.environ if env is None else env
    if fmt == "auto":
        if tool == "verilator":
            return "vcd"
        if tool == "xcelium":
            return "ida" if cur_env.get("INDAGO_ROOT") else "shm"
        if tool == "vcs":
            return "fsdb" if (cur_env.get("VERDI_HOME") or cur_env.get("NOVAS_HOME")) else "vpd"

    if fmt not in supported:
        allowed = ", ".join(supported)
        raise ValueError(
            f"Wave format '{fmt}' is not supported for tool '{tool}' (supported: {allowed})"
        )
    return fmt


def _venv_bin_dir() -> Path:
    # Avoid Path.resolve() because venv python binaries are symlinks to the base interpreter
    return Path(sys.executable).parent


def _resolve_venv_tool(name: str) -> str | None:
    """Locate a CLI tool in the active Python environment first, then on PATH."""
    return shutil.which(name, path=str(_venv_bin_dir())) or shutil.which(name)


def _get_cocotb_config(flag: str) -> str | None:
    cocotb_cfg = _resolve_venv_tool("cocotb-config")
    if cocotb_cfg is None:
        return None

    proc = subprocess.run(
        [cocotb_cfg, flag],
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        return None
    value = proc.stdout.strip()
    return value or None


@functools.lru_cache(maxsize=1)
def _xrun_supports_define_redefinition(real_xrun: str) -> bool:
    """Probe whether the installed xrun accepts -enable_cmdline_define_redefinition."""
    proc = subprocess.run(
        [real_xrun, "-helpargs", "enable_cmdline_define_redefinition"],
        capture_output=True,
        text=True,
        check=False,
    )
    combined = (proc.stdout + proc.stderr).lower()
    return "unknown" not in combined and proc.returncode == 0


def _write_wrapper(tool_name: str, exe_name: str, content: str) -> Path:
    wrapper_dir = TOOL_WRAPPER_DIR / tool_name
    wrapper_dir.mkdir(parents=True, exist_ok=True)
    wrapper_script = wrapper_dir / exe_name
    if wrapper_script.exists() and wrapper_script.read_bytes() == content.encode("utf-8"):
        return wrapper_dir

    # Write atomically via temp file + rename so concurrent pytest workers never
    # observe a truncated script or hit ETXTBSY while exec'ing the wrapper.
    tmp_path: Path | None = None
    try:
        with tempfile.NamedTemporaryFile(
            mode="wb",
            dir=wrapper_dir,
            prefix=f".{exe_name}.",
            delete=False,
        ) as handle:
            handle.write(content.encode("utf-8"))
            tmp_path = Path(handle.name)
        if os.name != "nt":
            tmp_path.chmod(tmp_path.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)
        os.replace(tmp_path, wrapper_script)
    except Exception:
        if tmp_path is not None:
            tmp_path.unlink(missing_ok=True)
        raise
    return wrapper_dir


def _strip_wrapper_dirs_from_path(raw_path: str) -> str:
    """Remove any entries inside ``TOOL_WRAPPER_DIR`` so wrappers never resolve to themselves."""
    wrapper_root = TOOL_WRAPPER_DIR.resolve()
    cleaned: list[str] = []
    for entry in raw_path.split(os.pathsep):
        if not entry:
            continue
        try:
            resolved = Path(entry).resolve()
        except OSError:
            cleaned.append(entry)
            continue
        if resolved == wrapper_root or wrapper_root in resolved.parents:
            continue
        cleaned.append(entry)
    return os.pathsep.join(cleaned)


def _ensure_tool_wrapper(tool_name: str, exe_name: str, real_bin: str, env_var: str) -> Path:
    """Create a cross-platform wrapper appending extra flags from ``env_var`` without
    overwriting flow_options defined in .core files.

    Emits a ``.cmd`` batch wrapper on Windows and a pure POSIX ``/bin/sh`` script
    elsewhere (no bash dependency).
    """
    if os.name == "nt":
        content = f'@echo off\r\n"{real_bin}" %* %{env_var}%\r\n'
        return _write_wrapper(tool_name, f"{exe_name}.cmd", content)

    # Disable pathname globbing (set -f) so unquoted word-splitting of extra flags is safe.
    content = (
        "#!/bin/sh\n"
        "set -f\n"
        f'exec {shlex.quote(real_bin)} "$@" ${{{env_var}:-}}\n'
    )
    return _write_wrapper(tool_name, exe_name, content)


def _ensure_xrun_wrapper(real_xrun: str) -> Path:
    """Create a Linux-only xrun wrapper for compat flag stripping and waveform hooks.

    Supports:
    - Stripping -enable_cmdline_define_redefinition when HS_XRUN_STRIP_REDEF=1
      (workaround for upstream olofk/edalize#532 on older Xcelium such as 22.09).
    - Appending elaboration flags from HS_XRUN_ELAB_EXTRA during -elaborate.
    - Passing -input "$HS_XRUN_WAVE_TCL" during -R simulation runs.
    """
    content = (
        "#!/usr/bin/env bash\n"
        "args=()\n"
        "is_elab=0\n"
        "is_run=0\n"
        'for a in "$@"; do\n'
        '  if [[ "${HS_XRUN_STRIP_REDEF:-0}" == "1"'
        ' && "$a" == "-enable_cmdline_define_redefinition" ]]; then\n'
        "    continue\n"
        "  fi\n"
        '  [[ "$a" == "-elaborate" ]] && is_elab=1\n'
        '  [[ "$a" == "-R" ]] && is_run=1\n'
        '  args+=("$a")\n'
        "done\n"
        'if [[ "$is_elab" == "1" && -n "${HS_XRUN_ELAB_EXTRA:-}" ]]; then\n'
        '  read -r -a elab_extra <<< "${HS_XRUN_ELAB_EXTRA}"\n'
        '  args+=("${elab_extra[@]}")\n'
        "fi\n"
        'if [[ "$is_run" == "1" && -n "${HS_XRUN_WAVE_TCL:-}" ]]; then\n'
        '  args+=("-input" "${HS_XRUN_WAVE_TCL}")\n'
        "fi\n"
        f'exec {shlex.quote(real_xrun)} "${{args[@]}}"\n'
    )
    return _write_wrapper("xcelium", "xrun", content)


def _build_env(
    tool: str,
    tb_dir: Path | None = None,
    extra_env: dict[str, str] | None = None,
    wave_format: str | None = None,
) -> dict[str, str]:
    env = os.environ.copy()
    for var in (
        "HS_VERILATOR_EXTRA",
        "HS_XRUN_ELAB_EXTRA",
        "HS_XRUN_WAVE_TCL",
        "HS_VCS_ELAB_EXTRA",
    ):
        env.pop(var, None)

    # Prepend the active virtualenv bin directory so Edalize resolves fusesoc
    # and cocotb-config from the same Python environment.
    path_entries: list[str] = [str(_venv_bin_dir())]
    raw_path = _strip_wrapper_dirs_from_path(env.get("PATH", ""))

    if tool == "xcelium":
        # Expose the active Python shared library and interpreter paths before
        # elaboration because xrun loads the Cocotb VPI library during both
        # elaboration and simulation, whereas Edalize sets these only for run().
        libpy = _get_cocotb_config("--libpython")
        if libpy is not None:
            libpy_dir = Path(libpy).resolve().parent
            existing_ld = env.get("LD_LIBRARY_PATH", "")
            env["LD_LIBRARY_PATH"] = (
                f"{libpy_dir}{os.pathsep}{existing_ld}" if existing_ld else str(libpy_dir)
            )
            env.setdefault("LIBPYTHON_LOC", libpy)

        pybin = _get_cocotb_config("--python-bin")
        if pybin is not None:
            env.setdefault("PYGPI_PYTHON_BIN", pybin)

        # Resolve the real xrun before modifying PATH so the wrapper never execs itself
        real_xrun = shutil.which("xrun", path=raw_path)
        strip_redef = bool(real_xrun and not _xrun_supports_define_redefinition(real_xrun))

        if real_xrun and (strip_redef or wave_format is not None):
            wrapper_dir = _ensure_xrun_wrapper(real_xrun)
            path_entries.insert(0, str(wrapper_dir))
            env["HS_XRUN_STRIP_REDEF"] = "1" if strip_redef else "0"

            # Append -linedebug -lwdgen for waveform generation,
            # and pass the waveform TCL script to xrun.
            if wave_format == "ida":
                env["HS_XRUN_ELAB_EXTRA"] = "-linedebug -lwdgen"
                env["HS_XRUN_WAVE_TCL"] = str(WAVE_SCRIPTS_DIR / "xrun_ida.tcl")
            elif wave_format == "shm":
                env["HS_XRUN_ELAB_EXTRA"] = "-linedebug"
                env["HS_XRUN_WAVE_TCL"] = str(WAVE_SCRIPTS_DIR / "xrun_shm.tcl")
    elif tool == "verilator" and wave_format is not None:
        real_verilator = shutil.which("verilator", path=raw_path)
        if real_verilator:
            wrapper_dir = _ensure_tool_wrapper(
                "verilator", "verilator", real_verilator, "HS_VERILATOR_EXTRA"
            )
            path_entries.insert(0, str(wrapper_dir))

            # Append --trace and --trace-fst for waveform generation
            trace_flag = "--trace-fst" if wave_format == "fst" else "--trace"
            env["HS_VERILATOR_EXTRA"] = f"{trace_flag} --trace-structs"
    elif tool == "vcs" and wave_format is not None:
        real_vcs = shutil.which("vcs", path=raw_path)
        if real_vcs:
            wrapper_dir = _ensure_tool_wrapper("vcs", "vcs", real_vcs, "HS_VCS_ELAB_EXTRA")
            path_entries.insert(0, str(wrapper_dir))

            # Append -kdb, -debug_access, etc. for waveform generation
            if wave_format == "fsdb":
                env["HS_VCS_ELAB_EXTRA"] = "-kdb -debug_access+all -fsdb"
            elif wave_format == "vpd":
                env["HS_VCS_ELAB_EXTRA"] = "-debug_access+all"

    env["PATH"] = os.pathsep.join(path_entries + ([raw_path] if raw_path else []))

    if tb_dir is not None:
        existing_py = env.get("PYTHONPATH", "")
        env["PYTHONPATH"] = f"{tb_dir}{os.pathsep}{existing_py}" if existing_py else str(tb_dir)

    if extra_env:
        env.update(extra_env)
    return env


def _parse_cocotb_results(xml_path: Path) -> tuple[int, list[str]]:
    """Parse Cocotb JUnit XML output and return (passed_count, failed_descriptions)."""
    try:
        root = ET.parse(xml_path).getroot()
    except ET.ParseError as exc:
        return 0, [f"Malformed results.xml ({xml_path}): {exc}"]
    passed = 0
    failed: list[str] = []

    for tc in root.iter("testcase"):
        name = tc.attrib.get("name", "<unknown>")
        classname = tc.attrib.get("classname", "")
        full_name = f"{classname}.{name}" if classname else name
        failure = tc.find("failure")
        error = tc.find("error")
        if failure is not None or error is not None:
            detail = (failure if failure is not None else error).attrib.get("message", "")
            failed.append(f"{full_name}: {detail}" if detail else full_name)
        else:
            passed += 1
    return passed, failed


def _find_results_xml(build_root: Path) -> Path | None:
    candidates = sorted(
        build_root.rglob("results.xml"),
        key=lambda p: p.stat().st_mtime,
        reverse=True,
    )
    return candidates[0] if candidates else None


def _derive_build_root(
    core: str,
    target: str,
    tool: str,
    params: dict[str, Any],
    *,
    wave_format: str | None = None,
) -> Path:
    # Isolate build directories per (core, target, tool, params, wave_format) so
    # parameter sweeps and waveform formats never clobber compiled artifacts.
    param_items = sorted((str(k), str(v)) for k, v in params.items())
    param_sig = "_".join(f"{k}={v}" for k, v in param_items) if param_items else "default"
    if len(param_sig) > MAX_PARAM_SIG_LEN:
        digest = hashlib.sha1(param_sig.encode("utf-8")).hexdigest()[:PARAM_SIG_HASH_LEN]
        param_sig = f"{param_sig[:PARAM_SIG_PREFIX_LEN]}_{digest}"
    wave_tag = f"__waves_{wave_format}" if wave_format else ""
    raw_tag = f"{core}__{target}__{tool}__{param_sig}{wave_tag}"
    run_tag = re.sub(r"[^A-Za-z0-9._-]+", "_", raw_tag).strip("_")
    return DEFAULT_BUILD_ROOT / run_tag


def run_fusesoc_sim(
    core: str,
    *,
    target: str = "sim",
    tool: str = "verilator",
    params: dict[str, Any] | None = None,
    waves: bool = False,
    wave_format: str = "auto",
    tb_dir: Path | None = None,
    extra_env: dict[str, str] | None = None,
) -> None:
    """Build and run a FuseSoC Cocotb simulation target, raising on failure."""
    params = params or {}
    fusesoc_bin = _resolve_venv_tool("fusesoc") or str(_venv_bin_dir() / "fusesoc")
    active_wave_fmt = resolve_wave_format(tool, wave_format, waves=waves)
    build_root = _derive_build_root(core, target, tool, params, wave_format=active_wave_fmt)

    # Clear stale results.xml before running so a failed build cannot pick up a previous report
    if build_root.exists():
        for old_xml in build_root.rglob("results.xml"):
            old_xml.unlink(missing_ok=True)

    # Assemble FuseSoC command line.
    # For Edalize Flow API targets, --tool must follow the core VLNV to override
    # flow_options.tool; --flag=tool_<tool> activates conditional filesets.
    cmd: list[str] = [
        fusesoc_bin,
        f"--cores-root={CORES_ROOT}",
        "run",
        f"--target={target}",
        f"--flag=tool_{tool}",
        f"--build-root={build_root}",
        core,
        f"--tool={tool}",
    ]
    for key, val in sorted(params.items()):
        cmd.append(f"--{key}={val}")

    # Pass runtime-only waveform triggers via --run_options; compile/elaboration
    # flags are appended via tool wrappers so .core flow_options are never overwritten.
    if active_wave_fmt is not None:
        if tool == "verilator":
            cmd.append("--run_options=--trace")
        elif tool == "vcs":
            tcl_name = "vcs_fsdb.tcl" if active_wave_fmt == "fsdb" else "vcs_vpd.tcl"
            tcl_quoted = shlex.quote(str(WAVE_SCRIPTS_DIR / tcl_name))
            cmd.append(f"--run_options=-ucli -do {tcl_quoted}")

    # Execute simulation
    proc = subprocess.run(
        cmd,
        cwd=REPO_ROOT,
        env=_build_env(tool, tb_dir=tb_dir, extra_env=extra_env, wave_format=active_wave_fmt),
        capture_output=True,
        text=True,
        check=False,
    )

    # Collect and verify Cocotb test results.
    # Require >= 1 passing test and 0 failures because some simulators exit 0
    # even when Cocotb assertions fail or no tests run.
    xml_path = _find_results_xml(build_root) if build_root.exists() else None
    passed_tests, failed_tests = (
        _parse_cocotb_results(xml_path) if xml_path is not None else (0, [])
    )

    if proc.returncode != 0 or passed_tests <= 0 or failed_tests:
        lines = [
            f"FuseSoC simulation failed for {core} (target={target}, tool={tool})",
            f"Command: {shlex.join(cmd)}",
            f"Return code: {proc.returncode}",
            f"results.xml: {xml_path}",
            f"Passed: {passed_tests}, Failed: {failed_tests}",
        ]
        if proc.stdout:
            lines.append("--- STDOUT (tail) ---\n" + proc.stdout[-ERROR_LOG_TAIL_CHARS:])
        if proc.stderr:
            lines.append("--- STDERR (tail) ---\n" + proc.stderr[-ERROR_LOG_TAIL_CHARS:])
        raise AssertionError("\n".join(lines))
