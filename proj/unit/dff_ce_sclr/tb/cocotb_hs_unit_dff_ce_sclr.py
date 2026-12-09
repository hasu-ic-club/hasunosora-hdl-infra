#+FHDR--------------------------------------------------------------------
# Copyright 2025-2026 Hasunosora IC Design Club
# SPDX-License-Identifier: Apache-2.0
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
# http://www.apache.org/licenses/LICENSE-2.0
#-------------------------------------------------------------------------
# FILE NAME: cocotb_hs_unit_dff_ce_sclr.py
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
# PURPOSE: Cocotb unit tests for hs_unit_dff_ce_sclr
#
#-FHDR--------------------------------------------------------------------

from __future__ import annotations

import cocotb
from cocotb.triggers import FallingEdge, ReadOnly, RisingEdge

from hs_test.cocotb_utils import (
    bitmask,
    pulse_async_reset,
    read_uint,
    reset_async_low,
    settle,
    start_clock,
)
from hs_test.sim_config import get_sim_config

# Default sclr assertion probability in randomized tests (overridable via --sim-opt sclr_prob=...)
DEFAULT_SCLR_PROB = 0.25


def _duv_config(duv) -> tuple[int, int, int]:
    width = len(duv.din)
    mask = bitmask(width)
    reset_val = read_uint(duv.tb_reset_val)
    return width, mask, reset_val


@cocotb.test()
async def test_async_reset_immediate(duv) -> None:
    """Verify active-low async reset clears immediately regardless of sclr/ce."""
    start_clock(duv.clk)
    duv.sclr.value = 0
    duv.ce.value = 0
    duv.din.value = 0
    await reset_async_low(duv.clk, duv.aresetn)

    _, mask, reset_val = _duv_config(duv)
    non_reset = (~reset_val) & mask

    await FallingEdge(duv.clk)
    duv.ce.value = 1
    duv.din.value = non_reset
    await RisingEdge(duv.clk)
    await ReadOnly()
    assert read_uint(duv.dout) == non_reset

    # Assert async reset on the falling edge with sclr=0 and ce=0
    await FallingEdge(duv.clk)
    duv.ce.value = 0
    duv.aresetn.value = 0
    await settle()
    assert read_uint(duv.dout) == reset_val


@cocotb.test()
async def test_sclr_sync_and_priority(duv) -> None:
    """Verify sclr is synchronous, ungated by ce, and takes priority over ce."""
    start_clock(duv.clk)
    duv.sclr.value = 0
    duv.ce.value = 0
    duv.din.value = 0
    await reset_async_low(duv.clk, duv.aresetn)

    _, mask, reset_val = _duv_config(duv)
    non_reset = (~reset_val) & mask

    # Synchronous clear with ce=0: must clear only on the rising clock edge
    await FallingEdge(duv.clk)
    duv.sclr.value = 0
    duv.ce.value = 1
    duv.din.value = non_reset
    await RisingEdge(duv.clk)
    await ReadOnly()
    assert read_uint(duv.dout) == non_reset

    await FallingEdge(duv.clk)
    duv.sclr.value = 1
    duv.ce.value = 0
    await settle()
    assert read_uint(duv.dout) == non_reset

    await RisingEdge(duv.clk)
    await ReadOnly()
    assert read_uint(duv.dout) == reset_val

    # Synchronous clear priority over ce: sclr=1 and ce=1 must clear rather than capture din
    await FallingEdge(duv.clk)
    duv.sclr.value = 0
    duv.ce.value = 1
    duv.din.value = non_reset
    await RisingEdge(duv.clk)
    await ReadOnly()
    assert read_uint(duv.dout) == non_reset

    await FallingEdge(duv.clk)
    duv.sclr.value = 1
    duv.ce.value = 1
    duv.din.value = non_reset
    await RisingEdge(duv.clk)
    await ReadOnly()
    assert read_uint(duv.dout) == reset_val

    # Hold state when both sclr=0 and ce=0
    await FallingEdge(duv.clk)
    duv.sclr.value = 0
    duv.ce.value = 0
    duv.din.value = non_reset
    await RisingEdge(duv.clk)
    await ReadOnly()
    assert read_uint(duv.dout) == reset_val


@cocotb.test()
async def test_randomized_stream(duv) -> None:
    """Check randomized din/ce/sclr and async resets against the priority model."""
    cfg = get_sim_config()
    sclr_prob = cfg.get_prob("sclr_prob", DEFAULT_SCLR_PROB)
    rng = cfg.make_rng("hs_unit_dff_ce_sclr.randomized_stream")
    cocotb.log.info(
        "hs_unit_dff_ce_sclr randomized_stream: "
        "seed=%d cycles=%d async_reset_prob=%.3f sclr_prob=%.3f",
        cfg.seed,
        cfg.random_cycles,
        cfg.async_reset_prob,
        sclr_prob,
    )

    start_clock(duv.clk)
    duv.sclr.value = 0
    duv.ce.value = 0
    duv.din.value = 0
    await reset_async_low(duv.clk, duv.aresetn)

    _, mask, reset_val = _duv_config(duv)
    expected = reset_val

    for _ in range(cfg.random_cycles):
        await FallingEdge(duv.clk)
        sclr_val = 1 if rng.random() < sclr_prob else 0
        ce_val = rng.randint(0, 1)
        data_val = rng.randint(0, mask)
        duv.sclr.value = sclr_val
        duv.ce.value = ce_val
        duv.din.value = data_val

        # Randomly assert asynchronous reset on the falling edge
        if rng.random() < cfg.async_reset_prob:
            expected = reset_val
            await pulse_async_reset(duv.clk, duv.aresetn, duv.dout, expected)
            continue

        await RisingEdge(duv.clk)
        await ReadOnly()
        if sclr_val:
            expected = reset_val
        elif ce_val:
            expected = data_val
        assert read_uint(duv.dout) == expected
