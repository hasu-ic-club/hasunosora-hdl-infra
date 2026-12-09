#+FHDR--------------------------------------------------------------------
# Copyright 2025-2026 Hasunosora IC Design Club
# SPDX-License-Identifier: Apache-2.0
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
# http://www.apache.org/licenses/LICENSE-2.0
#-------------------------------------------------------------------------
# FILE NAME: cocotb_hs_unit_dff_noreset.py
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
# PURPOSE: Cocotb unit tests for hs_unit_dff_noreset
#
#-FHDR--------------------------------------------------------------------

from __future__ import annotations

import cocotb
from cocotb.triggers import FallingEdge, ReadOnly, RisingEdge

from hs_test.cocotb_utils import (
    bitmask,
    directed_bit_patterns,
    read_uint,
    settle,
    start_clock,
)
from hs_test.sim_config import get_sim_config


async def _init_known_state(duv, value: int = 0) -> None:
    # Unreset flip-flops start at X in 4-state simulators and Clock.start() fires
    # its first rising edge at t=0; wait for FallingEdge to avoid a startup race
    # before latching a known initial value.
    await FallingEdge(duv.clk)
    duv.din.value = value
    await RisingEdge(duv.clk)
    await ReadOnly()
    assert read_uint(duv.dout) == value


@cocotb.test()
async def test_directed_edge_capture(duv) -> None:
    """Verify edge-triggered capture without mid-cycle transparency."""
    start_clock(duv.clk)
    width = len(duv.din)

    await _init_known_state(duv, 0)
    expected = 0

    for pat in directed_bit_patterns(width):
        await FallingEdge(duv.clk)
        duv.din.value = pat
        await settle()
        assert read_uint(duv.dout) == expected

        await RisingEdge(duv.clk)
        await ReadOnly()
        expected = pat
        assert read_uint(duv.dout) == expected


@cocotb.test()
async def test_randomized_stream(duv) -> None:
    """Check randomized stimulus against a 1-cycle reference model."""
    cfg = get_sim_config()
    rng = cfg.make_rng("hs_unit_dff_noreset.randomized_stream")
    cocotb.log.info(
        "hs_unit_dff_noreset randomized_stream: seed=%d cycles=%d",
        cfg.seed,
        cfg.random_cycles,
    )

    start_clock(duv.clk)
    mask = bitmask(len(duv.din))

    await _init_known_state(duv, 0)

    for _ in range(cfg.random_cycles):
        await FallingEdge(duv.clk)
        val = rng.randint(0, mask)
        duv.din.value = val
        await RisingEdge(duv.clk)
        await ReadOnly()
        assert read_uint(duv.dout) == val
