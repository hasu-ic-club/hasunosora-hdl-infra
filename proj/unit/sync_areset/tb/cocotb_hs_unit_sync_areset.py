#+FHDR--------------------------------------------------------------------
# Copyright 2025-2026 Hasunosora IC Design Club
# SPDX-License-Identifier: Apache-2.0
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
# http://www.apache.org/licenses/LICENSE-2.0
#-------------------------------------------------------------------------
# FILE NAME: cocotb_hs_unit_sync_areset.py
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
# PURPOSE: Cocotb unit tests for hs_unit_sync_areset
#
#-FHDR--------------------------------------------------------------------

from __future__ import annotations

import cocotb
from cocotb.triggers import FallingEdge, ReadOnly, RisingEdge

from hs_test.cocotb_utils import read_uint, settle, start_clock
from hs_test.sim_config import get_sim_config


@cocotb.test()
async def test_async_assert_sync_release(duv) -> None:
    """Verify immediate asynchronous assertion and 2-cycle synchronous release."""
    start_clock(duv.clk)

    # Assert reset initially and confirm immediate low output
    duv.aresetn.value = 0
    await settle()
    assert read_uint(duv.synced_aresetn) == 0

    # Release reset on the falling edge; output must stay low until synchronized
    await FallingEdge(duv.clk)
    duv.aresetn.value = 1
    await settle()
    assert read_uint(duv.synced_aresetn) == 0

    # First rising edge captures 1 into prepare_dff; output_dff remains 0
    await RisingEdge(duv.clk)
    await ReadOnly()
    assert read_uint(duv.synced_aresetn) == 0

    # Second rising edge shifts 1 into output_dff
    await RisingEdge(duv.clk)
    await ReadOnly()
    assert read_uint(duv.synced_aresetn) == 1

    # Assert reset on the falling edge; output must drop before the next rising edge
    await FallingEdge(duv.clk)
    duv.aresetn.value = 0
    await settle()
    assert read_uint(duv.synced_aresetn) == 0

    # Stay low across clocks while aresetn remains low
    for _ in range(get_sim_config().reset_cycles):
        await RisingEdge(duv.clk)
        await ReadOnly()
        assert read_uint(duv.synced_aresetn) == 0


@cocotb.test()
async def test_reassert_during_release(duv) -> None:
    """Verify a mid-release reset glitch restarts the 2-cycle release sequence."""
    start_clock(duv.clk)

    # Establish known reset state before beginning the release sequence
    duv.aresetn.value = 0
    await settle()
    assert read_uint(duv.synced_aresetn) == 0
    await RisingEdge(duv.clk)

    # Release reset and advance one rising edge (prepare_dff=1, output_dff=0)
    await FallingEdge(duv.clk)
    duv.aresetn.value = 1
    await RisingEdge(duv.clk)
    await ReadOnly()
    assert read_uint(duv.synced_aresetn) == 0

    # Inject a 1-step asynchronous reset glitch on the falling edge before the
    # second rising edge; both synchronizer flip-flops must clear back to 0.
    await FallingEdge(duv.clk)
    duv.aresetn.value = 0
    await settle()
    assert read_uint(duv.synced_aresetn) == 0

    duv.aresetn.value = 1
    await settle()
    assert read_uint(duv.synced_aresetn) == 0

    # A full two rising edges are again required before synced_aresetn releases
    await RisingEdge(duv.clk)
    await ReadOnly()
    assert read_uint(duv.synced_aresetn) == 0

    await RisingEdge(duv.clk)
    await ReadOnly()
    assert read_uint(duv.synced_aresetn) == 1
