#+FHDR--------------------------------------------------------------------
# Copyright 2025-2026 Hasunosora IC Design Club
# SPDX-License-Identifier: Apache-2.0
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
# http://www.apache.org/licenses/LICENSE-2.0
#-------------------------------------------------------------------------
# FILE NAME: lint_runner.py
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
# PURPOSE: FuseSoC-driven static lint runner for Slang, Verilator, and Verible
#
#-FHDR--------------------------------------------------------------------

from __future__ import annotations

import functools
import shlex
import shutil
import subprocess
from pathlib import Path

from fusesoc.config import Config
from fusesoc.coremanager import CoreManager
from fusesoc.librarymanager import Library
from fusesoc.vlnv import Vlnv

from hs_test import CORES_ROOT, REPO_ROOT

# Shared linter configuration path
VERIBLE_RULES_FILE = REPO_ROOT / ".rules.verible_lint"


@functools.lru_cache(maxsize=1)
def _get_core_manager() -> CoreManager:
    cm = CoreManager(Config())
    cm.add_library(Library("hasunosora", str(CORES_ROOT)), [])
    return cm


def discover_lint_cores() -> list[str]:
    """Return sorted versionless VLNVs for all cores that define a ``flow: lint`` target."""
    cm = _get_core_manager()
    return sorted(
        {
            f"{core.name.vendor}:{core.name.library}:{core.name.name}"
            for core in cm.get_cores().values()
            if core.get_flow({"target": "lint"}) == "lint"
        }
    )


def _resolve_core_files(
    core: str,
) -> tuple[list[Path], list[Path], list[Path], str | None]:
    """Resolve (src_files, own_files, incdirs, top_module) for a core via FuseSoC."""
    cm = _get_core_manager()
    flags = {"target": "lint"}

    # CoreManager.get_depends returns cores in post-order (dependencies before target)
    deps = cm.get_depends(Vlnv(core), flags)
    target_core = deps[-1]

    # Separate full dependency chain (src_files) from target-only files (own_files)
    # so style linters (Verible) check each core once without re-checking dependencies.
    src_files: list[Path] = []
    own_files: list[Path] = []
    incdirs: list[Path] = []
    seen_src: set[Path] = set()
    seen_inc: set[Path] = set()

    for dep in deps:
        is_self = dep.name == target_core.name
        for f in dep.get_files(flags):
            ft = f.get("file_type", "")
            if not (ft.startswith("systemVerilogSource") or ft.startswith("verilogSource")):
                continue
            path = (Path(dep.core_root) / f["name"]).resolve()
            if f.get("is_include_file", False):
                if path.parent not in seen_inc:
                    seen_inc.add(path.parent)
                    incdirs.append(path.parent)
            elif path not in seen_src:
                seen_src.add(path)
                src_files.append(path)
            if is_self:
                own_files.append(path)

    # Read toplevel directly from FuseSoC core metadata (packages omit toplevel)
    top_module: str | None = None
    for target_name in ("lint", "default"):
        try:
            raw_top = target_core.get_toplevel({"target": target_name})
        except SyntaxError:
            continue
        tokens = raw_top.split() if isinstance(raw_top, str) else []
        if len(tokens) == 1:
            top_module = tokens[0]
            break

    return src_files, own_files, incdirs, top_module


def _fail_lint(
    core: str, linter: str, cmd: list[str], returncode: int, stdout: str, stderr: str
) -> None:
    raise AssertionError(
        f"[{linter}] lint failed for {core}\n"
        f"Command: {shlex.join(cmd)}\n"
        f"Return code: {returncode}\n"
        f"STDOUT:\n{stdout}\n"
        f"STDERR:\n{stderr}"
    )


def _check_raw_whitespace_and_eof(sv_file: Path) -> list[str]:
    """Check trailing whitespace and POSIX EOF newline on the unexpanded source file."""
    text = sv_file.read_text(encoding="utf-8")
    errors: list[str] = []
    for line_no, line in enumerate(text.splitlines(), 1):
        if line.endswith((" ", "\t")):
            errors.append(
                f"{sv_file}:{line_no}: Remove trailing spaces. [Style: no-trailing-spaces]"
            )
    if text and not text.endswith("\n"):
        errors.append(f"{sv_file}: File must end with a newline. [Style: posix-eof]")
    return errors


def _run_verible_lint(core: str, own_files: list[Path], incdirs: list[Path]) -> str | None:
    if not shutil.which("verible-verilog-lint"):
        return "verible-verilog-lint not found in PATH"

    # Skip header-only files (.svh) since they contain macro/typedef fragments
    # rather than standalone SystemVerilog compilation units
    sv_own = [p for p in own_files if p.suffix in {".sv", ".v"}]
    if not sv_own:
        return "no .sv/.v source files in core"

    base_args = ["--lint_fatal", "--parse_fatal"]
    if VERIBLE_RULES_FILE.exists():
        base_args.append(f"--rules_config={VERIBLE_RULES_FILE}")

    all_stdout: list[str] = []
    all_stderr: list[str] = []
    failed_cmd: list[str] = []
    rc = 0

    for sv_file in sv_own:
        cmd = ["verible-verilog-lint", *base_args, str(sv_file)]
        proc = subprocess.run(cmd, cwd=REPO_ROOT, capture_output=True, text=True, check=False)

        # Verible parses standalone files without following `include directives.
        # When Verible reports a preprocessing error on an unexpanded macro from
        # an included header, expand the file with slang and lint via stdin.
        if (
            proc.returncode != 0
            and "preprocessing error at token" in (proc.stdout + proc.stderr)
            and shutil.which("slang")
        ):
            pp_cmd = ["slang", "--preprocess"]
            for inc in incdirs:
                pp_cmd.extend(["-I", str(inc)])
            pp_cmd.append(str(sv_file))
            pp = subprocess.run(pp_cmd, cwd=REPO_ROOT, capture_output=True, text=True, check=False)
            if pp.returncode == 0:
                # Disable whitespace/EOF rules on preprocessed stdin because macro
                # expansion introduces synthetic blank lines, then check the raw
                # source directly so trailing spaces / missing EOF are never missed.
                cmd = [
                    "verible-verilog-lint",
                    *base_args,
                    "--rules=-no-trailing-spaces,-posix-eof",
                    "-",
                ]
                proc = subprocess.run(
                    cmd, input=pp.stdout, cwd=REPO_ROOT, capture_output=True, text=True, check=False
                )
                raw_ws_errors = _check_raw_whitespace_and_eof(sv_file)
                if raw_ws_errors:
                    all_stderr.extend(raw_ws_errors)
                    if rc == 0:
                        rc = 1
                        failed_cmd = cmd

        if proc.stdout:
            all_stdout.append(proc.stdout)
        if proc.stderr:
            all_stderr.append(proc.stderr)
        if proc.returncode != 0 and rc == 0:
            rc = proc.returncode
            failed_cmd = cmd

    if rc != 0:
        _fail_lint(core, "verible", failed_cmd, rc, "\n".join(all_stdout), "\n".join(all_stderr))
    return None


def lint_core(core: str, linter: str) -> str | None:
    """Run ``linter`` ('slang', 'verilator', or 'verible') on ``core``.

    Returns a skip reason string when the check is not applicable or the binary
    is absent, returns ``None`` on pass, and raises ``AssertionError`` on failure.
    """
    src_files, own_files, incdirs, top = _resolve_core_files(core)

    if linter == "verible":
        return _run_verible_lint(core, own_files, incdirs)

    if linter == "slang":
        if not shutil.which("slang"):
            return "slang not found in PATH"
        if not src_files:
            return "header-only core"
        cmd = ["slang", "--lint-only"]
        for inc in incdirs:
            cmd.extend(["-I", str(inc)])
        if top:
            cmd.extend(["--top", top])
    elif linter == "verilator":
        if not shutil.which("verilator"):
            return "verilator not found in PATH"
        if not src_files:
            return "header-only core"
        cmd = [
            "verilator",
            "--lint-only",
            "-Wall",
            # Allow explicit .port() for intentionally unconnected outputs;
            # missing ports and undriven inputs remain checked by PINMISSING/UNDRIVEN.
            "-Wno-PINCONNECTEMPTY",
        ]
        for inc in incdirs:
            cmd.append(f"-I{inc}")
        if top:
            cmd.extend(["--top-module", top])
    else:
        raise ValueError(f"Unsupported linter '{linter}'. Choose from slang, verilator, verible.")

    cmd.extend(str(p) for p in src_files)
    proc = subprocess.run(cmd, cwd=REPO_ROOT, capture_output=True, text=True, check=False)
    if proc.returncode != 0:
        _fail_lint(core, linter, cmd, proc.returncode, proc.stdout, proc.stderr)
    return None
