#+FHDR--------------------------------------------------------------------
# Copyright 2025-2026 Hasunosora IC Design Club
# SPDX-License-Identifier: Apache-2.0
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
# http://www.apache.org/licenses/LICENSE-2.0
#-------------------------------------------------------------------------
# FILE NAME: cocotb_hs_arith_binary_gray_cvt.py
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
# PURPOSE: Cocotb unit tests for hs_arith_binary_gray_cvt
#
#-FHDR--------------------------------------------------------------------

from __future__ import annotations

import cocotb

from hs_test.cocotb_utils import bitmask, directed_bit_patterns, read_uint, settle
from hs_test.sim_config import get_sim_config

# Maximum bit width for full 2^W exhaustive enumeration
EXHAUSTIVE_MAX_WIDTH = 8


def _bin_to_gray(val: int) -> int:
    return val ^ (val >> 1)


def _gray_to_bin(val: int, width: int) -> int:
    res = 0
    bit = 0
    for shift in range(width - 1, -1, -1):
        bit ^= (val >> shift) & 1
        res |= bit << shift
    return res


async def _duv_config(duv) -> tuple[int, int, bool]:
    # Settle t=0 continuous assignments on tb_reverse before reading in 4-state simulators
    await settle()
    width = len(duv.din)
    return width, bitmask(width), bool(read_uint(duv.tb_reverse))


@cocotb.test()
async def test_directed_and_adjacency(duv) -> None:
    """Verify exact conversion on directed/exhaustive patterns and Gray adjacency."""
    width, mask, reverse = await _duv_config(duv)

    if width <= EXHAUSTIVE_MAX_WIDTH:
        # Exhaustive check across all 2^W inputs
        prev_gray = None
        first_gray = None
        for val in range(1 << width):
            duv.din.value = val
            await settle()
            got = read_uint(duv.dout)
            expected = _gray_to_bin(val, width) if reverse else _bin_to_gray(val)
            assert got == expected, f"val=0x{val:x}: got=0x{got:x} expected=0x{expected:x}"

            if not reverse:
                if first_gray is None:
                    first_gray = got
                if prev_gray is not None:
                    assert (got ^ prev_gray).bit_count() == 1
                prev_gray = got
        # Wrap-around adjacency between mask and 0
        if not reverse:
            assert (prev_gray ^ first_gray).bit_count() == 1
        return

    # Wide bit widths: verify directed patterns and adjacent-increment Gray distance
    for pat in directed_bit_patterns(width):
        duv.din.value = pat
        await settle()
        got = read_uint(duv.dout)
        expected = _gray_to_bin(pat, width) if reverse else _bin_to_gray(pat)
        assert got == expected

        if not reverse:
            nxt = (pat + 1) & mask
            duv.din.value = nxt
            await settle()
            got_nxt = read_uint(duv.dout)
            assert (got ^ got_nxt).bit_count() == 1


@cocotb.test()
async def test_randomized_stream(duv) -> None:
    """Verify randomized inputs and inverse consistency against the reference model."""
    cfg = get_sim_config()
    rng = cfg.make_rng("hs_arith_binary_gray_cvt.randomized_stream")
    cocotb.log.info(
        "hs_arith_binary_gray_cvt randomized_stream: seed=%d cycles=%d",
        cfg.seed,
        cfg.random_cycles,
    )

    width, mask, reverse = await _duv_config(duv)

    for _ in range(cfg.random_cycles):
        val = rng.randint(0, mask)
        duv.din.value = val
        await settle()
        got = read_uint(duv.dout)
        if reverse:
            assert got == _gray_to_bin(val, width)
            assert _bin_to_gray(got) == val
        else:
            assert got == _bin_to_gray(val)
            assert _gray_to_bin(got, width) == val
