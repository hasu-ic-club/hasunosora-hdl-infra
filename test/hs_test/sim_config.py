#+FHDR--------------------------------------------------------------------
# Copyright 2025-2026 Hasunosora IC Design Club
# SPDX-License-Identifier: Apache-2.0
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
# http://www.apache.org/licenses/LICENSE-2.0
#-------------------------------------------------------------------------
# FILE NAME: sim_config.py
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
# PURPOSE: Global simulation configuration loader and RNG helpers
#
#-FHDR--------------------------------------------------------------------

from __future__ import annotations

import functools
import hashlib
import json
import os
import random
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any

import yaml

from hs_test import REPO_ROOT

DEFAULT_SIM_CONFIG_PATH = REPO_ROOT / "test" / "sim_config.yaml"

# Single JSON channel used by pytest to pass resolved SimConfig into Cocotb
ENV_SIM_CONFIG_JSON = "HS_SIM_CONFIG_JSON"

_CORE_FIELDS = {
    "seed",
    "random_cycles",
    "async_reset_prob",
    "reset_cycles",
    "clk_period_ns",
}


@dataclass(frozen=True)
class SimConfig:
    """Resolved simulation stimulus configuration for a Cocotb run."""

    seed: int
    random_cycles: int
    async_reset_prob: float
    reset_cycles: int
    clk_period_ns: float
    profile: str = "default"
    extra: dict[str, Any] = field(default_factory=dict)

    def to_json(self) -> str:
        return json.dumps(asdict(self))

    @classmethod
    def from_json(cls, raw: str) -> SimConfig:
        data = json.loads(raw)
        return cls(**data)

    def get_prob(self, key: str, default: float) -> float:
        """Read a module-specific probability from ``extra`` within [0.0, 1.0]."""
        val = float(self.extra.get(key, default))
        if not (0.0 <= val <= 1.0):
            raise ValueError(f"{key} must be within [0.0, 1.0], got {val}")
        return val

    def make_rng(self, tag: str) -> random.Random:
        """Create a deterministic per-test RNG derived from ``self.seed`` and ``tag``."""
        # Use blake2b rather than Python's built-in hash(), which varies across processes
        digest = hashlib.blake2b(f"{self.seed}:{tag}".encode("utf-8"), digest_size=8).digest()
        return random.Random(int.from_bytes(digest, "big"))


def parse_seed(raw: str | int) -> int:
    """Parse an integer seed or generate a fresh 32-bit seed for ``random``."""
    if isinstance(raw, int) and not isinstance(raw, bool):
        return raw
    text = str(raw).strip().lower()
    if text == "random":
        return random.SystemRandom().randrange(1, 1 << 31)
    return int(text, 0)


def parse_sim_opt(spec: str) -> tuple[str, Any]:
    """Parse a ``KEY=VALUE`` CLI override using YAML scalar typing."""
    if "=" not in spec:
        raise ValueError(f"Expected KEY=VALUE for --sim-opt, got '{spec}'")
    key, raw_val = spec.split("=", 1)
    key = key.strip()
    if not key:
        raise ValueError(f"Empty key in --sim-opt '{spec}'")
    return key, yaml.safe_load(raw_val)


def load_sim_config(
    *,
    config_path: Path = DEFAULT_SIM_CONFIG_PATH,
    profile: str = "default",
    overrides: dict[str, Any] | None = None,
) -> SimConfig:
    """Load ``sim_config.yaml``, apply ``profile`` and optional ``overrides``."""
    raw = yaml.safe_load(config_path.read_text(encoding="utf-8")) or {}
    profiles = raw.get("profiles") or {}
    if profile not in profiles:
        valid = ", ".join(sorted(profiles))
        raise ValueError(f"Unknown profile '{profile}' in {config_path} (available: {valid})")

    merged: dict[str, Any] = dict(raw.get("defaults") or {})
    merged.update(profiles[profile] or {})
    if overrides:
        merged.update(overrides)

    seed = parse_seed(merged["seed"])
    random_cycles = int(merged["random_cycles"])
    async_reset_prob = float(merged["async_reset_prob"])
    reset_cycles = int(merged["reset_cycles"])
    clk_period_ns = float(merged["clk_period_ns"])

    if random_cycles <= 0:
        raise ValueError(f"random_cycles must be > 0, got {random_cycles}")
    if not (0.0 <= async_reset_prob <= 1.0):
        raise ValueError(f"async_reset_prob must be within [0.0, 1.0], got {async_reset_prob}")
    if reset_cycles <= 0:
        raise ValueError(f"reset_cycles must be > 0, got {reset_cycles}")
    if clk_period_ns <= 0.0:
        raise ValueError(f"clk_period_ns must be > 0, got {clk_period_ns}")

    extra = {k: v for k, v in merged.items() if k not in _CORE_FIELDS}
    return SimConfig(
        seed=seed,
        random_cycles=random_cycles,
        async_reset_prob=async_reset_prob,
        reset_cycles=reset_cycles,
        clk_period_ns=clk_period_ns,
        profile=profile,
        extra=extra,
    )


@functools.lru_cache(maxsize=1)
def get_sim_config() -> SimConfig:
    """Return the active simulation config (from pytest JSON env or default YAML)."""
    raw_json = os.environ.get(ENV_SIM_CONFIG_JSON)
    if raw_json:
        return SimConfig.from_json(raw_json)
    return load_sim_config()
