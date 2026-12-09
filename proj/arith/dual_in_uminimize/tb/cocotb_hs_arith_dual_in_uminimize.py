#+FHDR--------------------------------------------------------------------
# Copyright 2025-2026 Hasunosora IC Design Club
# SPDX-License-Identifier: Apache-2.0
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
# http://www.apache.org/licenses/LICENSE-2.0
#-------------------------------------------------------------------------
# FILE NAME: cocotb_hs_arith_dual_in_uminimize.py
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
# PURPOSE: Cocotb unit tests for hs_arith_dual_in_uminimize
#
#-FHDR--------------------------------------------------------------------

from __future__ import annotations

import cocotb

from hs_test.cocotb_utils import alternating_pattern, bitmask, read_uint, settle
from hs_test.sim_config import get_sim_config


def _reference_model(
    d0: int, d1: int, v0: int, v1: int, aux0: int, aux1: int, enable_aux: bool
) -> tuple[int, int, int, int]:
    """Return (minimal_value, minimal_aux_data, minimal_index, minimal_valid)."""
    valid = int(bool(v0 or v1))
    if v0 == 0 and v1 == 1:
        sel = 1
    elif v0 == 1 and v1 == 1:
        sel = int(d1 < d0)
    else:
        sel = 0
    val = d1 if sel else d0
    aux = (aux1 if sel else aux0) if enable_aux else 0
    return val, aux, sel, valid


async def _drive_and_check(
    duv, d0: int, d1: int, v0: int, v1: int, aux0: int, aux1: int, enable_aux: bool
) -> None:
    duv.din0.value = d0
    duv.din1.value = d1
    duv.din0_valid.value = v0
    duv.din1_valid.value = v1
    duv.aux_din0.value = aux0
    duv.aux_din1.value = aux1
    await settle()

    exp_val, exp_aux, exp_idx, exp_valid = _reference_model(
        d0, d1, v0, v1, aux0, aux1, enable_aux
    )
    assert read_uint(duv.minimal_valid) == exp_valid
    assert read_uint(duv.minimal_index) == exp_idx
    assert read_uint(duv.minimal_value) == exp_val
    assert read_uint(duv.minimal_aux_data) == exp_aux


async def _duv_config(duv) -> tuple[int, int, bool]:
    # Settle t=0 continuous assignments on tb_enable_aux before reading in 4-state simulators
    await settle()
    data_mask = bitmask(len(duv.din0))
    aux_mask = bitmask(len(duv.aux_din0))
    return data_mask, aux_mask, bool(read_uint(duv.tb_enable_aux))


@cocotb.test()
async def test_directed_valid_and_ties(duv) -> None:
    """Verify all valid combinations, tie-breaking (din0 == din1), and aux path gating."""
    data_mask, aux_mask, enable_aux = await _duv_config(duv)
    aux_a = alternating_pattern(len(duv.aux_din0), lsb_one=True)
    aux_b = alternating_pattern(len(duv.aux_din0), lsb_one=False)

    # Test all 4 valid combinations against boundary data pairs (equal, d0<d1, d1<d0)
    data_pairs = [
        (0, 0),
        (data_mask, data_mask),
        (0, data_mask),
        (data_mask, 0),
    ]
    for v0 in (0, 1):
        for v1 in (0, 1):
            for d0, d1 in data_pairs:
                await _drive_and_check(duv, d0, d1, v0, v1, aux_a, aux_b, enable_aux)
                await _drive_and_check(duv, d0, d1, v0, v1, aux_mask, 0, enable_aux)


@cocotb.test()
async def test_randomized_stream(duv) -> None:
    """Check randomized inputs, valids, and auxiliary payloads against the reference model."""
    cfg = get_sim_config()
    rng = cfg.make_rng("hs_arith_dual_in_uminimize.randomized_stream")
    cocotb.log.info(
        "hs_arith_dual_in_uminimize randomized_stream: seed=%d cycles=%d",
        cfg.seed,
        cfg.random_cycles,
    )

    data_mask, aux_mask, enable_aux = await _duv_config(duv)

    for _ in range(cfg.random_cycles):
        d0 = rng.randint(0, data_mask)
        d1 = rng.randint(0, data_mask)
        v0 = rng.randint(0, 1)
        v1 = rng.randint(0, 1)
        aux0 = rng.randint(0, aux_mask)
        aux1 = rng.randint(0, aux_mask)
        await _drive_and_check(duv, d0, d1, v0, v1, aux0, aux1, enable_aux)
