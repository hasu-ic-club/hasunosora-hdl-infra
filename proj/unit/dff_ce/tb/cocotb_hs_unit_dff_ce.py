#+FHDR--------------------------------------------------------------------
# Copyright 2025-2026 Hasunosora IC Design Club
# SPDX-License-Identifier: Apache-2.0
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
# http://www.apache.org/licenses/LICENSE-2.0
#-------------------------------------------------------------------------
# FILE NAME: cocotb_hs_unit_dff_ce.py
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
# PURPOSE: Cocotb unit tests for hs_unit_dff_ce
#
#-FHDR--------------------------------------------------------------------

from __future__ import annotations

import cocotb
from cocotb.triggers import FallingEdge, ReadOnly, RisingEdge

from hs_test.cocotb_utils import (
    alternating_pattern,
    bitmask,
    pulse_async_reset,
    read_uint,
    reset_async_low,
    settle,
    start_clock,
)
from hs_test.sim_config import get_sim_config


def _duv_config(duv) -> tuple[int, int, int]:
    width = len(duv.din)
    mask = bitmask(width)
    reset_val = read_uint(duv.tb_reset_val)
    return width, mask, reset_val


@cocotb.test()
async def test_async_reset_overrides_ce(duv) -> None:
    """Verify active-low reset takes effect asynchronously regardless of ce."""
    start_clock(duv.clk)
    duv.ce.value = 0
    duv.din.value = 0
    await reset_async_low(duv.clk, duv.aresetn)

    _, mask, reset_val = _duv_config(duv)
    non_reset = (~reset_val) & mask

    # Capture a non-reset value with ce asserted
    await FallingEdge(duv.clk)
    duv.ce.value = 1
    duv.din.value = non_reset
    await RisingEdge(duv.clk)
    await ReadOnly()
    assert read_uint(duv.dout) == non_reset

    # Assert reset on the falling edge with ce=0; output must still clear asynchronously
    await FallingEdge(duv.clk)
    duv.ce.value = 0
    duv.aresetn.value = 0
    await settle()
    assert read_uint(duv.dout) == reset_val

    # Keep reset asserted while toggling ce and din
    for ce_val, data_val in ((1, non_reset), (0, mask), (1, 0)):
        await FallingEdge(duv.clk)
        duv.ce.value = ce_val
        duv.din.value = data_val
        await RisingEdge(duv.clk)
        await ReadOnly()
        assert read_uint(duv.dout) == reset_val


@cocotb.test()
async def test_ce_hold_and_capture(duv) -> None:
    """Verify ce=0 holds the stored value and ce=1 captures on rising edges."""
    start_clock(duv.clk)
    duv.ce.value = 0
    duv.din.value = 0
    await reset_async_low(duv.clk, duv.aresetn)

    width, mask, reset_val = _duv_config(duv)
    patterns = list(
        dict.fromkeys(
            (
                0,
                mask,
                alternating_pattern(width, lsb_one=True),
                alternating_pattern(width, lsb_one=False),
            )
        )
    )
    expected = reset_val

    for pat in patterns:
        # Hold previous output across a rising edge when ce=0
        await FallingEdge(duv.clk)
        duv.ce.value = 0
        duv.din.value = pat
        await RisingEdge(duv.clk)
        await ReadOnly()
        assert read_uint(duv.dout) == expected

        # Enable ce on the falling edge; output must not change before rising edge
        await FallingEdge(duv.clk)
        duv.ce.value = 1
        duv.din.value = pat
        await settle()
        assert read_uint(duv.dout) == expected

        await RisingEdge(duv.clk)
        await ReadOnly()
        expected = pat
        assert read_uint(duv.dout) == expected


@cocotb.test()
async def test_randomized_stream(duv) -> None:
    """Check randomized din/ce and async resets against a 1-cycle reference model."""
    cfg = get_sim_config()
    rng = cfg.make_rng("hs_unit_dff_ce.randomized_stream")
    cocotb.log.info(
        "hs_unit_dff_ce randomized_stream: seed=%d cycles=%d async_reset_prob=%.3f",
        cfg.seed,
        cfg.random_cycles,
        cfg.async_reset_prob,
    )

    start_clock(duv.clk)
    duv.ce.value = 0
    duv.din.value = 0
    await reset_async_low(duv.clk, duv.aresetn)

    _, mask, reset_val = _duv_config(duv)
    expected = reset_val

    for _ in range(cfg.random_cycles):
        await FallingEdge(duv.clk)
        ce_val = rng.randint(0, 1)
        data_val = rng.randint(0, mask)
        duv.ce.value = ce_val
        duv.din.value = data_val

        # Randomly assert asynchronous reset on the falling edge
        if rng.random() < cfg.async_reset_prob:
            expected = reset_val
            await pulse_async_reset(duv.clk, duv.aresetn, duv.dout, expected)
            continue

        await RisingEdge(duv.clk)
        await ReadOnly()
        if ce_val:
            expected = data_val
        assert read_uint(duv.dout) == expected
