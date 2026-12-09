#+FHDR--------------------------------------------------------------------
# Copyright 2025-2026 Hasunosora IC Design Club
# SPDX-License-Identifier: Apache-2.0
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
# http://www.apache.org/licenses/LICENSE-2.0
#-------------------------------------------------------------------------
# FILE NAME: test_sim.py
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
# PURPOSE: Unified pytest runner for declarative YAML simulation test cases
#
#-FHDR--------------------------------------------------------------------

from __future__ import annotations

from pathlib import Path

import pytest

from hs_test.case_loader import SimTestCase, discover_sim_cases
from hs_test.fusesoc_runner import run_fusesoc_sim
from hs_test.pytest_plugin import resolve_session_config, sim_config_path
from hs_test.sim_config import ENV_SIM_CONFIG_JSON, load_sim_config


def pytest_generate_tests(metafunc: pytest.Metafunc) -> None:
    if "sim_case" not in metafunc.fixturenames:
        return
    raw_cases = metafunc.config.getoption("--cases")
    cases_paths = (
        [Path(p.strip()) for p in str(raw_cases).split(",") if p.strip()]
        if raw_cases
        else None
    )
    cases = discover_sim_cases(cases_paths=cases_paths)
    metafunc.parametrize("sim_case", cases, ids=[case.full_id for case in cases])


@pytest.mark.sim
def test_sim(request: pytest.FixtureRequest, sim_case: SimTestCase) -> None:
    config = request.config
    _, cli_overrides = resolve_session_config(config)

    # Precedence: defaults < profile < per-case sim overrides < CLI overrides
    resolved = load_sim_config(
        config_path=sim_config_path(config),
        profile=str(config.getoption("--profile")),
        overrides={**sim_case.sim, **cli_overrides},
    )
    run_fusesoc_sim(
        sim_case.core,
        target=sim_case.target,
        tool=str(config.getoption("--tool")),
        params=sim_case.params,
        waves=bool(config.getoption("--waves")),
        wave_format=str(config.getoption("--wave-format")),
        tb_dir=sim_case.source.parent,
        extra_env={ENV_SIM_CONFIG_JSON: resolved.to_json()},
    )
