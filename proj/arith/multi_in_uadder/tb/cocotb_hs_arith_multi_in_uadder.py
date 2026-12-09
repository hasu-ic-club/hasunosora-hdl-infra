#+FHDR--------------------------------------------------------------------
# Copyright 2025-2026 Hasunosora IC Design Club
# SPDX-License-Identifier: Apache-2.0
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
# http://www.apache.org/licenses/LICENSE-2.0
#-------------------------------------------------------------------------
# FILE NAME: cocotb_hs_arith_multi_in_uadder.py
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
# PURPOSE: Cocotb unit tests for hs_arith_multi_in_uadder
#
#-FHDR--------------------------------------------------------------------

from __future__ import annotations

import cocotb

from hs_test.cocotb_utils import bitmask, read_uint, settle
from hs_test.sim_config import get_sim_config


def _pack_lanes(values: list[int], width: int) -> int:
    packed = 0
    for idx, val in enumerate(values):
        packed |= val << (idx * width)
    return packed


async def _duv_config(duv) -> tuple[int, int, int]:
    # Settle t=0 continuous assignments on tb_* ports before reading in 4-state simulators
    await settle()
    input_num = read_uint(duv.tb_input_num)
    data_width = read_uint(duv.tb_data_width)
    return input_num, data_width, bitmask(data_width)


@cocotb.test()
async def test_directed_boundaries_and_lanes(duv) -> None:
    """Verify zero, full-overflow sum, and independent contribution of every input lane."""
    input_num, data_width, mask = await _duv_config(duv)

    # All zeros and all maximum values (verifies full OUTPUT_WIDTH carry propagation)
    for vec in ([0] * input_num, [mask] * input_num):
        duv.din_flat.value = _pack_lanes(vec, data_width)
        await settle()
        assert read_uint(duv.dout) == sum(vec)

    # Walk a non-zero value across every lane independently
    for lane in range(input_num):
        vec = [0] * input_num
        vec[lane] = mask
        duv.din_flat.value = _pack_lanes(vec, data_width)
        await settle()
        assert read_uint(duv.dout) == mask


@cocotb.test()
async def test_randomized_stream(duv) -> None:
    """Compare randomized multi-input unsigned sums against Python sum()."""
    cfg = get_sim_config()
    rng = cfg.make_rng("hs_arith_multi_in_uadder.randomized_stream")
    cocotb.log.info(
        "hs_arith_multi_in_uadder randomized_stream: seed=%d cycles=%d",
        cfg.seed,
        cfg.random_cycles,
    )

    input_num, data_width, mask = await _duv_config(duv)

    for _ in range(cfg.random_cycles):
        vec = [rng.randint(0, mask) for _ in range(input_num)]
        duv.din_flat.value = _pack_lanes(vec, data_width)
        await settle()
        assert read_uint(duv.dout) == sum(vec)
