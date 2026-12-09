#+FHDR--------------------------------------------------------------------
# Copyright 2025-2026 Hasunosora IC Design Club
# SPDX-License-Identifier: Apache-2.0
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
# http://www.apache.org/licenses/LICENSE-2.0
#-------------------------------------------------------------------------
# FILE NAME: test_lint.py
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
# PURPOSE: Static lint test suite for FuseSoC cores
#
#-FHDR--------------------------------------------------------------------

from __future__ import annotations

import pytest

from hs_test.lint_runner import discover_lint_cores, lint_core

# Auto-discover all FuseSoC cores that declare a `flow: lint` target
LINT_CORES = discover_lint_cores()


@pytest.mark.lint
@pytest.mark.parametrize("core", LINT_CORES)
@pytest.mark.parametrize("linter", ["slang", "verilator", "verible"])
def test_core_lint(request: pytest.FixtureRequest, core: str, linter: str) -> None:
    enabled = [
        t.strip() for t in str(request.config.getoption("--lint-tools")).split(",") if t.strip()
    ]
    if linter not in enabled:
        pytest.skip(f"{linter} disabled via --lint-tools")
    skip_reason = lint_core(core, linter)
    if skip_reason:
        pytest.skip(skip_reason)
