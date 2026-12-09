#+FHDR--------------------------------------------------------------------
# Copyright 2025-2026 Hasunosora IC Design Club
# SPDX-License-Identifier: Apache-2.0
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
# http://www.apache.org/licenses/LICENSE-2.0
#-------------------------------------------------------------------------
# FILE NAME: cocotb_hs_arith_multi_in_uminimize.py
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
# PURPOSE: Cocotb unit tests for hs_arith_multi_in_uminimize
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


async def _duv_config(duv) -> tuple[int, int, int, int, int, bool]:
    # Settle t=0 continuous assignments on tb_* ports before reading in 4-state simulators
    await settle()
    input_num = read_uint(duv.tb_input_num)
    data_width = read_uint(duv.tb_data_width)
    aux_width = read_uint(duv.tb_aux_width)
    enable_aux = bool(read_uint(duv.tb_enable_aux))
    return (
        input_num,
        data_width,
        bitmask(data_width),
        aux_width,
        bitmask(aux_width),
        enable_aux,
    )


async def _drive_and_check(
    duv,
    dins: list[int],
    auxs: list[int],
    valids: list[int],
    data_width: int,
    aux_width: int,
    enable_aux: bool,
) -> None:
    duv.din_flat.value = _pack_lanes(dins, data_width)
    duv.aux_din_flat.value = _pack_lanes(auxs, aux_width)
    duv.valid_flat.value = _pack_lanes(valids, 1)
    await settle()

    valid_lanes = [i for i, v in enumerate(valids) if v]
    got_valid = read_uint(duv.minimal_valid)
    got_idx = read_uint(duv.minimal_index)
    got_val = read_uint(duv.minimal_value)
    got_aux = read_uint(duv.minimal_aux_data)

    if not valid_lanes:
        assert got_valid == 0
        if not enable_aux:
            assert got_aux == 0
        return

    # Specification invariant: when multiple lanes tie for minimum, any tied
    # valid lane index is acceptable, and aux must match the selected index.
    min_val = min(dins[i] for i in valid_lanes)
    assert got_valid == 1
    assert 0 <= got_idx < len(dins)
    assert valids[got_idx] == 1
    assert got_val == min_val
    assert dins[got_idx] == min_val
    assert got_aux == (auxs[got_idx] if enable_aux else 0)


@cocotb.test()
async def test_directed_single_lane_and_ties(duv) -> None:
    """Verify all-invalid, single-valid (with 0 on invalid lanes), and multi-way ties."""
    input_num, data_width, data_mask, aux_width, aux_mask, enable_aux = await _duv_config(duv)
    distinct_aux = [(i + 1) & aux_mask for i in range(input_num)]

    # All invalid: minimal_valid must stay 0
    await _drive_and_check(
        duv, [0] * input_num, distinct_aux, [0] * input_num, data_width, aux_width, enable_aux
    )

    # Single valid lane carrying max while invalid lanes carry 0: must pick the valid lane
    for lane in range(input_num):
        dins = [data_mask if i == lane else 0 for i in range(input_num)]
        valids = [1 if i == lane else 0 for i in range(input_num)]
        await _drive_and_check(duv, dins, distinct_aux, valids, data_width, aux_width, enable_aux)

    # All valid with equal minimum values: must pick a valid tied lane with matching aux
    await _drive_and_check(
        duv,
        [data_mask] * input_num,
        distinct_aux,
        [1] * input_num,
        data_width,
        aux_width,
        enable_aux,
    )


@cocotb.test()
async def test_randomized_stream(duv) -> None:
    """Verify randomized inputs, valid masks, and auxiliary payloads against spec invariants."""
    cfg = get_sim_config()
    rng = cfg.make_rng("hs_arith_multi_in_uminimize.randomized_stream")
    cocotb.log.info(
        "hs_arith_multi_in_uminimize randomized_stream: seed=%d cycles=%d",
        cfg.seed,
        cfg.random_cycles,
    )

    input_num, data_width, data_mask, aux_width, aux_mask, enable_aux = await _duv_config(duv)

    for _ in range(cfg.random_cycles):
        dins = [rng.randint(0, data_mask) for _ in range(input_num)]
        auxs = [rng.randint(0, aux_mask) for _ in range(input_num)]
        valids = [rng.randint(0, 1) for _ in range(input_num)]
        await _drive_and_check(duv, dins, auxs, valids, data_width, aux_width, enable_aux)
