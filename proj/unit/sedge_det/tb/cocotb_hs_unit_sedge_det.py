#+FHDR--------------------------------------------------------------------
# Copyright 2025-2026 Hasunosora IC Design Club
# SPDX-License-Identifier: Apache-2.0
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
# http://www.apache.org/licenses/LICENSE-2.0
#-------------------------------------------------------------------------
# FILE NAME: cocotb_hs_unit_sedge_det.py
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
# PURPOSE: Cocotb unit tests for hs_unit_sedge_det
#
#-FHDR--------------------------------------------------------------------

from __future__ import annotations

import cocotb
from cocotb.triggers import FallingEdge, ReadOnly, RisingEdge

from hs_test.cocotb_utils import (
    pulse_async_reset,
    read_uint,
    reset_async_low,
    settle,
    start_clock,
)
from hs_test.sim_config import get_sim_config

# Edge detector mode encoding matching hs_unit_sedge_det_tb_wrap
EDGE_POSEDGE = 0
EDGE_NEGEDGE = 1
EDGE_BOTH = 2

# Transition sequence covering all 4 pairs: 0->0, 0->1, 1->1, 1->0
EXHAUSTIVE_SEQ = (0, 0, 1, 1, 0, 1, 0, 0)


def _expected_edge(edge_mode: int, prev: int, curr: int) -> int:
    if edge_mode == EDGE_POSEDGE:
        return int((prev == 0) and (curr == 1))
    if edge_mode == EDGE_NEGEDGE:
        return int((prev == 1) and (curr == 0))
    return int(prev != curr)


def _duv_config(duv) -> tuple[int, int]:
    edge_mode = read_uint(duv.tb_edge_mode)
    reset_val = read_uint(duv.tb_reset_val)
    return edge_mode, reset_val


@cocotb.test()
async def test_reset_no_false_edge(duv) -> None:
    """Verify matching signal_in == RESET_VALUE across reset produces no spurious edge."""
    start_clock(duv.clk)
    # Settle t=0 continuous assignments on tb_* ports before reading in 4-state simulators
    await settle()
    edge_mode, reset_val = _duv_config(duv)

    # Hold signal_in equal to RESET_VALUE throughout reset and after release
    duv.signal_in.value = reset_val
    await reset_async_low(duv.clk, duv.aresetn)
    assert read_uint(duv.edge_dete) == 0

    for _ in range(get_sim_config().reset_cycles):
        await RisingEdge(duv.clk)
        await ReadOnly()
        assert read_uint(duv.edge_dete) == 0

    # Flipping signal_in away from RESET_VALUE during reset triggers only the configured edge
    await FallingEdge(duv.clk)
    duv.aresetn.value = 0
    duv.signal_in.value = 1 - reset_val
    await settle()
    assert read_uint(duv.edge_dete) == _expected_edge(edge_mode, reset_val, 1 - reset_val)


@cocotb.test()
async def test_exhaustive_transitions(duv) -> None:
    """Verify all 0/1 transitions and single-cycle pulse deassertion after clock edge."""
    start_clock(duv.clk)
    # Settle t=0 continuous assignments on tb_* ports before reading in 4-state simulators
    await settle()
    edge_mode, reset_val = _duv_config(duv)

    duv.signal_in.value = reset_val
    await reset_async_low(duv.clk, duv.aresetn)
    prev = reset_val

    # edge_dete is combinational (comparing current signal_in against the 1-cycle
    # delayed register): it asserts as soon as signal_in changes and deasserts once
    # the next rising clock edge latches the new value.
    for curr in EXHAUSTIVE_SEQ:
        await FallingEdge(duv.clk)
        duv.signal_in.value = curr
        await settle()
        assert read_uint(duv.edge_dete) == _expected_edge(edge_mode, prev, curr)

        await RisingEdge(duv.clk)
        await ReadOnly()
        prev = curr
        assert read_uint(duv.edge_dete) == 0


@cocotb.test()
async def test_randomized_stream(duv) -> None:
    """Check randomized input toggling and async resets against the reference model."""
    cfg = get_sim_config()
    rng = cfg.make_rng("hs_unit_sedge_det.randomized_stream")
    cocotb.log.info(
        "hs_unit_sedge_det randomized_stream: seed=%d cycles=%d async_reset_prob=%.3f",
        cfg.seed,
        cfg.random_cycles,
        cfg.async_reset_prob,
    )

    start_clock(duv.clk)
    # Settle t=0 continuous assignments on tb_* ports before reading in 4-state simulators
    await settle()
    edge_mode, reset_val = _duv_config(duv)

    duv.signal_in.value = reset_val
    await reset_async_low(duv.clk, duv.aresetn)
    prev = reset_val

    for _ in range(cfg.random_cycles):
        await FallingEdge(duv.clk)
        curr = rng.randint(0, 1)
        duv.signal_in.value = curr

        # Randomly assert asynchronous reset on the falling edge
        if rng.random() < cfg.async_reset_prob:
            prev = reset_val
            await pulse_async_reset(
                duv.clk, duv.aresetn, duv.edge_dete, _expected_edge(edge_mode, prev, curr)
            )
            continue

        await settle()
        assert read_uint(duv.edge_dete) == _expected_edge(edge_mode, prev, curr)

        await RisingEdge(duv.clk)
        await ReadOnly()
        prev = curr
        assert read_uint(duv.edge_dete) == 0
