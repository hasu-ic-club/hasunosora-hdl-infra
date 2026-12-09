#+FHDR--------------------------------------------------------------------
# Copyright 2025-2026 Hasunosora IC Design Club
# SPDX-License-Identifier: Apache-2.0
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
# http://www.apache.org/licenses/LICENSE-2.0
#-------------------------------------------------------------------------
# FILE NAME: cocotb_hs_unit_dff.py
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
# PURPOSE: Cocotb unit tests for hs_unit_dff
#
#-FHDR--------------------------------------------------------------------

from __future__ import annotations

import cocotb
from cocotb.triggers import FallingEdge, ReadOnly, RisingEdge

from hs_test.cocotb_utils import (
    bitmask,
    directed_bit_patterns,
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
async def test_async_reset_immediate(duv) -> None:
    """Verify active-low reset takes effect asynchronously and holds across clocks."""
    start_clock(duv.clk)
    duv.din.value = 0
    await reset_async_low(duv.clk, duv.aresetn)

    _, mask, reset_val = _duv_config(duv)
    non_reset = (~reset_val) & mask

    # Capture a non-reset value on a rising clock edge
    await FallingEdge(duv.clk)
    duv.din.value = non_reset
    await RisingEdge(duv.clk)
    await ReadOnly()
    assert read_uint(duv.dout) == non_reset

    # Assert reset on the falling edge; output must clear before the next rising edge
    await FallingEdge(duv.clk)
    duv.aresetn.value = 0
    await settle()
    assert read_uint(duv.dout) == reset_val

    # Toggle din across clock edges while reset remains asserted
    for val in dict.fromkeys((non_reset, mask, 0)):
        await FallingEdge(duv.clk)
        duv.din.value = val
        await RisingEdge(duv.clk)
        await ReadOnly()
        assert read_uint(duv.dout) == reset_val

    # Release reset off the active edge and confirm normal capture resumes
    await FallingEdge(duv.clk)
    duv.aresetn.value = 1
    duv.din.value = non_reset
    await RisingEdge(duv.clk)
    await ReadOnly()
    assert read_uint(duv.dout) == non_reset


@cocotb.test()
async def test_directed_edge_capture(duv) -> None:
    """Verify edge-triggered capture without mid-cycle transparency."""
    start_clock(duv.clk)
    duv.din.value = 0
    await reset_async_low(duv.clk, duv.aresetn)

    width, _, reset_val = _duv_config(duv)
    expected = reset_val

    for pat in directed_bit_patterns(width):
        # Drive new input on the falling edge; output must still hold previous value
        await FallingEdge(duv.clk)
        duv.din.value = pat
        await settle()
        assert read_uint(duv.dout) == expected

        # Next rising edge captures the new pattern
        await RisingEdge(duv.clk)
        await ReadOnly()
        expected = pat
        assert read_uint(duv.dout) == expected


@cocotb.test()
async def test_randomized_stream(duv) -> None:
    """Check randomized stimulus and async resets against a 1-cycle reference model."""
    cfg = get_sim_config()
    rng = cfg.make_rng("hs_unit_dff.randomized_stream")
    cocotb.log.info(
        "hs_unit_dff randomized_stream: seed=%d cycles=%d async_reset_prob=%.3f",
        cfg.seed,
        cfg.random_cycles,
        cfg.async_reset_prob,
    )

    start_clock(duv.clk)
    duv.din.value = 0
    await reset_async_low(duv.clk, duv.aresetn)

    _, mask, reset_val = _duv_config(duv)
    expected = reset_val

    for _ in range(cfg.random_cycles):
        await FallingEdge(duv.clk)
        val = rng.randint(0, mask)
        duv.din.value = val

        # Randomly assert asynchronous reset on the falling edge
        if rng.random() < cfg.async_reset_prob:
            expected = reset_val
            await pulse_async_reset(duv.clk, duv.aresetn, duv.dout, expected)
            continue

        await RisingEdge(duv.clk)
        await ReadOnly()
        expected = val
        assert read_uint(duv.dout) == expected
