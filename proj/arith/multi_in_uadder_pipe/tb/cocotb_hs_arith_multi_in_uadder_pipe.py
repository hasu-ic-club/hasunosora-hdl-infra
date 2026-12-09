#+FHDR--------------------------------------------------------------------
# Copyright 2025-2026 Hasunosora IC Design Club
# SPDX-License-Identifier: Apache-2.0
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
# http://www.apache.org/licenses/LICENSE-2.0
#-------------------------------------------------------------------------
# FILE NAME: cocotb_hs_arith_multi_in_uadder_pipe.py
# AUTHOR:    Onodera Tsusaki
# EMAIL:     apertureelectronic@outlook.com
#-------------------------------------------------------------------------
# RELEASE VERSION: 1.0
# VERSION DESCRIPTION: First Edition
#-------------------------------------------------------------------------
# RELEASES:
# VERSION    AUTHOR        RELEASE DATE  DESCRIPTION
# 1.0        O. Tsusaki    2026/12/09    First Edition
#-------------------------------------------------------------------------
# PURPOSE: Cocotb unit tests for hs_arith_multi_in_uadder_pipe
#
#-FHDR--------------------------------------------------------------------

from __future__ import annotations

from collections import deque

import cocotb
from cocotb.triggers import FallingEdge, ReadOnly, RisingEdge

from hs_test.cocotb_utils import bitmask, read_uint, reset_async_low, settle, start_clock
from hs_test.sim_config import get_sim_config


def _pack_lanes(values: list[int], width: int) -> int:
    packed = 0
    for idx, val in enumerate(values):
        packed |= val << (idx * width)
    return packed


async def _duv_config(duv) -> tuple[int, int, int, int]:
    # Settle t=0 continuous assignments on tb_* ports before reading in 4-state simulators
    await settle()
    input_num = read_uint(duv.tb_input_num)
    data_width = read_uint(duv.tb_data_width)
    latency = read_uint(duv.tb_latency)
    return input_num, data_width, bitmask(data_width), latency


@cocotb.test()
async def test_directed_throughput_and_boundaries(duv) -> None:
    """Verify continuous ce=1 streaming (or combinational behavior when latency==0)."""
    start_clock(duv.clk)
    duv.ce.value = 0
    duv.din_flat.value = 0
    input_num, data_width, mask, latency = await _duv_config(duv)
    await reset_async_low(duv.clk, duv.aresetn)

    vectors = [
        [0] * input_num,
        [mask] * input_num,
        *[
            [mask if i == lane else 0 for i in range(input_num)]
            for lane in range(input_num)
        ],
        [mask if i % 2 == 0 else 0 for i in range(input_num)],
    ]

    if latency == 0:
        # Pure combinational mode: dout tracks sum(din) regardless of ce
        for ce_val in (0, 1):
            duv.ce.value = ce_val
            for vec in vectors:
                duv.din_flat.value = _pack_lanes(vec, data_width)
                await settle()
                assert read_uint(duv.dout) == sum(vec)
        return

    # Pipelined mode: feed continuous ce=1 stream and drain with ce=0 bubbles
    pipe: deque[tuple[bool, int]] = deque([(False, 0)] * (latency - 1))
    last_out: int | None = None

    stream = [(1, vec) for vec in vectors] + [(0, [0] * input_num)] * latency
    for ce_val, vec in stream:
        await FallingEdge(duv.clk)
        duv.ce.value = ce_val
        duv.din_flat.value = _pack_lanes(vec, data_width)

        await RisingEdge(duv.clk)
        await ReadOnly()

        pipe.append((bool(ce_val), sum(vec)))
        out_valid, out_sum = pipe.popleft()
        if out_valid:
            last_out = out_sum
            assert read_uint(duv.dout) == last_out
        elif last_out is not None:
            assert read_uint(duv.dout) == last_out


@cocotb.test()
async def test_randomized_ce_bubbles_and_reset(duv) -> None:
    """Verify randomized inputs with ce bubbles and async ce_chain reset."""
    cfg = get_sim_config()
    rng = cfg.make_rng("hs_arith_multi_in_uadder_pipe.randomized_stream")
    cocotb.log.info(
        "hs_arith_multi_in_uadder_pipe randomized_stream: seed=%d cycles=%d",
        cfg.seed,
        cfg.random_cycles,
    )

    start_clock(duv.clk)
    duv.ce.value = 0
    duv.din_flat.value = 0
    input_num, data_width, mask, latency = await _duv_config(duv)
    await reset_async_low(duv.clk, duv.aresetn)

    if latency == 0:
        for _ in range(cfg.random_cycles):
            vec = [rng.randint(0, mask) for _ in range(input_num)]
            duv.ce.value = rng.randint(0, 1)
            duv.din_flat.value = _pack_lanes(vec, data_width)
            await settle()
            assert read_uint(duv.dout) == sum(vec)
        return

    pipe: deque[tuple[bool, int]] = deque([(False, 0)] * (latency - 1))
    last_out: int | None = None

    # Prime the pipeline with one known valid transaction so dout becomes resolved
    prime_vec = [1] * input_num
    for step in range(latency):
        await FallingEdge(duv.clk)
        ce_val = 1 if step == 0 else 0
        duv.ce.value = ce_val
        duv.din_flat.value = _pack_lanes(prime_vec if step == 0 else [0] * input_num, data_width)
        await RisingEdge(duv.clk)
        await ReadOnly()
        pipe.append((bool(ce_val), sum(prime_vec) if step == 0 else 0))
        out_valid, out_sum = pipe.popleft()
        if out_valid:
            last_out = out_sum
            assert read_uint(duv.dout) == last_out

    assert last_out == sum(prime_vec)

    # Randomized stream with ce bubbles and occasional async reset of ce_chain
    for _ in range(cfg.random_cycles):
        await FallingEdge(duv.clk)
        ce_val = rng.randint(0, 1)
        vec = [rng.randint(0, mask) for _ in range(input_num)]
        duv.ce.value = ce_val
        duv.din_flat.value = _pack_lanes(vec, data_width)

        # When ce_chain is present (latency >= 2), randomly assert async reset to
        # verify in-flight ce pulses are cleared without corrupting the held output.
        if latency >= 2 and rng.random() < cfg.async_reset_prob:
            duv.aresetn.value = 0
            duv.ce.value = 0
            await settle()
            pipe = deque([(False, 0)] * (latency - 1))
            await RisingEdge(duv.clk)
            await ReadOnly()
            assert read_uint(duv.dout) == last_out
            await settle()
            duv.aresetn.value = 1
            continue

        await RisingEdge(duv.clk)
        await ReadOnly()
        pipe.append((bool(ce_val), sum(vec)))
        out_valid, out_sum = pipe.popleft()
        if out_valid:
            last_out = out_sum
        assert read_uint(duv.dout) == last_out
