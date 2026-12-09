#+FHDR--------------------------------------------------------------------
# Copyright 2025-2026 Hasunosora IC Design Club
# SPDX-License-Identifier: Apache-2.0
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
# http://www.apache.org/licenses/LICENSE-2.0
#-------------------------------------------------------------------------
# FILE NAME: pytest_plugin.py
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
# PURPOSE: Pytest CLI options and session simulation configuration hook
#
#-FHDR--------------------------------------------------------------------

from __future__ import annotations

from pathlib import Path
from typing import Any

import pytest

from hs_test.fusesoc_runner import ALL_WAVE_FORMATS, resolve_wave_format
from hs_test.sim_config import (
    DEFAULT_SIM_CONFIG_PATH,
    SimConfig,
    load_sim_config,
    parse_seed,
    parse_sim_opt,
)

# Stash keys holding session-scoped CLI overrides and resolved base config
_CLI_OVERRIDES_KEY = pytest.StashKey[dict[str, Any]]()
_BASE_CFG_KEY = pytest.StashKey[SimConfig]()


def pytest_addoption(parser: pytest.Parser) -> None:
    group = parser.getgroup("hasunosora", "Hasunosora HDL verification options")
    group.addoption(
        "--tool",
        default="verilator",
        help="Simulator backend passed to FuseSoC/Edalize (default: verilator)",
    )
    group.addoption(
        "--waves",
        action="store_true",
        default=False,
        help="Enable waveform dumping (auto-selects format per simulator)",
    )
    group.addoption(
        "--wave-format",
        default="auto",
        choices=ALL_WAVE_FORMATS,
        help=(
            "Waveform format override: auto (default), vcd/fst (verilator), "
            "ida/shm (xcelium), fsdb/vpd (vcs). Implies --waves when not 'auto'."
        ),
    )
    group.addoption(
        "--lint-tools",
        default="slang,verilator,verible",
        help="Comma-separated linters for lint tests (default: slang,verilator,verible)",
    )
    group.addoption(
        "--sim-config",
        default=None,
        help="Path to global simulation config YAML (default: test/sim_config.yaml)",
    )
    group.addoption(
        "--profile",
        default="default",
        help="Simulation stimulus profile in sim_config.yaml (e.g. default, quick, long)",
    )
    group.addoption(
        "--seed",
        default=None,
        help="Global RNG seed (integer or 'random') propagated to all Cocotb runs",
    )
    group.addoption(
        "--cycles",
        type=int,
        default=None,
        help="Override global random_cycles for Cocotb randomized tests",
    )
    group.addoption(
        "--sim-opt",
        action="append",
        default=[],
        metavar="KEY=VALUE",
        help="Repeatable simulation override (e.g. --sim-opt async_reset_prob=0.2)",
    )
    group.addoption(
        "--cases",
        default=None,
        help="Comma-separated path(s) to custom cases.yaml manifest(s)",
    )


def sim_config_path(config: pytest.Config) -> Path:
    raw = config.getoption("--sim-config")
    return Path(raw).resolve() if raw else DEFAULT_SIM_CONFIG_PATH


def resolve_session_config(config: pytest.Config) -> tuple[SimConfig, dict[str, Any]]:
    """Resolve and cache base SimConfig and explicit CLI overrides for this session."""
    if _BASE_CFG_KEY in config.stash:
        return config.stash[_BASE_CFG_KEY], dict(config.stash[_CLI_OVERRIDES_KEY])

    # Collect explicit CLI overrides (generic --sim-opt first, dedicated flags on top)
    cli_overrides: dict[str, Any] = dict(
        parse_sim_opt(spec) for spec in (config.getoption("--sim-opt") or [])
    )
    if config.getoption("--seed") is not None:
        cli_overrides["seed"] = parse_seed(config.getoption("--seed"))
    if config.getoption("--cycles") is not None:
        cli_overrides["random_cycles"] = config.getoption("--cycles")

    base_cfg = load_sim_config(
        config_path=sim_config_path(config),
        profile=str(config.getoption("--profile")),
        overrides=cli_overrides,
    )
    config.stash[_CLI_OVERRIDES_KEY] = cli_overrides
    config.stash[_BASE_CFG_KEY] = base_cfg
    return base_cfg, dict(cli_overrides)


def pytest_report_header(config: pytest.Config) -> str:
    cfg, _ = resolve_session_config(config)
    tool = str(config.getoption("--tool"))
    wave_fmt = resolve_wave_format(
        tool,
        str(config.getoption("--wave-format")),
        waves=bool(config.getoption("--waves")),
    )
    wave_str = f" waves={wave_fmt}" if wave_fmt else ""
    return (
        f"hs_test: tool={tool}{wave_str} profile={cfg.profile} "
        f"seed={cfg.seed} cycles={cfg.random_cycles} "
        f"async_reset_prob={cfg.async_reset_prob} clk_period_ns={cfg.clk_period_ns}"
    )
