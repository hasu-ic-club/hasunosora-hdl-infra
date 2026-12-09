#+FHDR--------------------------------------------------------------------
# Copyright 2025-2026 Hasunosora IC Design Club
# SPDX-License-Identifier: Apache-2.0
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
# http://www.apache.org/licenses/LICENSE-2.0
#-------------------------------------------------------------------------
# FILE NAME: cocotb_utils.py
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
# PURPOSE: Shared Cocotb testbench helper utilities
#
#-FHDR--------------------------------------------------------------------

from __future__ import annotations

import cocotb
from cocotb.clock import Clock
from cocotb.triggers import ReadOnly, RisingEdge, Timer

from hs_test.sim_config import get_sim_config


def bitmask(width: int) -> int:
    if width <= 0:
        raise ValueError(f"width must be > 0, got {width}")
    return (1 << width) - 1


def alternating_pattern(width: int, *, lsb_one: bool = True) -> int:
    """Build an alternating bit pattern (0101... or 1010...) of arbitrary width."""
    if width <= 0:
        raise ValueError(f"width must be > 0, got {width}")
    value = 0
    for bit_idx in range(width):
        if (bit_idx % 2 == 0) == lsb_one:
            value |= 1 << bit_idx
    return value


def directed_bit_patterns(width: int) -> list[int]:
    """Return deduplicated boundary, alternating, and walking-one patterns."""
    mask = bitmask(width)
    raw = [
        0,
        mask,
        alternating_pattern(width, lsb_one=True),
        alternating_pattern(width, lsb_one=False),
        *(1 << bit_idx for bit_idx in range(width)),
    ]
    return list(dict.fromkeys(raw))


def start_clock(clk, period_ns: float | None = None):
    effective_period = (
        get_sim_config().clk_period_ns if period_ns is None else period_ns
    )
    return cocotb.start_soon(Clock(clk, effective_period, unit="ns").start())


async def settle() -> None:
    """Advance one simulator time step to exit ReadOnly and settle combinational/async updates."""
    await Timer(1, unit="step")


async def reset_async_low(clk, aresetn, *, cycles: int | None = None) -> None:
    """Assert active-low asynchronous reset for ``cycles`` clocks, then release.

    Advances by one simulator step around reset transitions so outputs settle
    and release occurs off the active clock edge.
    """
    hold_cycles = get_sim_config().reset_cycles if cycles is None else cycles
    aresetn.value = 0
    await settle()
    for _ in range(hold_cycles):
        await RisingEdge(clk)
    await settle()
    aresetn.value = 1
    await settle()


async def pulse_async_reset(clk, aresetn, sig, expected: int) -> None:
    """Assert active-low reset across one rising edge and release before the next falling edge.

    Checks ``read_uint(sig) == expected`` immediately after asynchronous assertion
    and again after the rising clock edge, then exits ReadOnly via ``settle()``.
    """
    aresetn.value = 0
    await settle()
    assert read_uint(sig) == expected
    await RisingEdge(clk)
    await ReadOnly()
    assert read_uint(sig) == expected
    await settle()
    aresetn.value = 1


def read_uint(sig) -> int:
    """Read a signal as an unsigned int and fail if any bit is X or Z."""
    val = sig.value
    sig_path = getattr(sig, "_path", str(sig))
    assert val.is_resolvable, f"Signal {sig_path} contains X/Z: {val}"
    return int(val)
