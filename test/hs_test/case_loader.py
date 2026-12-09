#+FHDR--------------------------------------------------------------------
# Copyright 2025-2026 Hasunosora IC Design Club
# SPDX-License-Identifier: Apache-2.0
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
# http://www.apache.org/licenses/LICENSE-2.0
#-------------------------------------------------------------------------
# FILE NAME: case_loader.py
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
# PURPOSE: Declarative YAML test-case discovery and orthogonal matrix expansion
#
#-FHDR--------------------------------------------------------------------

from __future__ import annotations

import itertools
from dataclasses import dataclass
from pathlib import Path
from typing import Any

import yaml

from hs_test import CORES_ROOT

CASE_FILENAME = "cases.yaml"


@dataclass(frozen=True)
class SimTestCase:
    """A single simulation test case generated from ``cases.yaml``."""

    module: str
    case_id: str
    core: str
    target: str
    params: dict[str, Any]
    sim: dict[str, Any]
    source: Path

    @property
    def full_id(self) -> str:
        return f"{self.module}/{self.case_id}"


def _format_case_id(params: dict[str, Any]) -> str:
    if not params:
        return "default"
    return ",".join(f"{key}={val}" for key, val in params.items())


def _is_excluded(params: dict[str, Any], excludes: list[dict[str, Any]]) -> bool:
    return any(
        all(params.get(key) == val and key in params for key, val in rule.items())
        for rule in excludes
    )


def load_cases_file(path: Path) -> list[SimTestCase]:
    """Parse a ``cases.yaml`` manifest into expanded simulation test cases.

    Schema keys: ``core`` (required), ``target`` (default ``sim``), ``name``,
    ``matrix`` (mapping of parameter lists expanded orthogonally), ``exclude``
    (partial parameter dicts dropped from ``matrix``), and ``cases`` (explicit
    ``{params, id?, sim?}`` entries). Emits one ``default`` case if both
    ``matrix`` and ``cases`` are omitted.
    """
    raw = yaml.safe_load(path.read_text(encoding="utf-8"))
    if not isinstance(raw, dict) or not raw.get("core"):
        raise ValueError(f"Case manifest must be a YAML mapping with 'core': {path}")

    core = str(raw["core"]).strip()
    module_dir = path.parent.parent if path.parent.name == "tb" else path.parent
    default_module = (
        f"{module_dir.parent.name}/{module_dir.name}"
        if path.parent.name == "tb"
        else module_dir.name
    )
    module = str(raw.get("name") or default_module)
    target = str(raw.get("target") or "sim")
    excludes: list[dict[str, Any]] = raw.get("exclude") or []
    matrix = raw.get("matrix")
    explicit_cases = raw.get("cases")

    cases: list[SimTestCase] = []
    seen_ids: set[str] = set()

    def _add(case_id: str, params: dict[str, Any], sim: dict[str, Any]) -> None:
        if case_id in seen_ids:
            raise ValueError(f"Duplicate case id '{case_id}' in {path}")
        seen_ids.add(case_id)
        cases.append(SimTestCase(module, case_id, core, target, params, sim, path))

    # Expand orthogonal parameter matrix first (filtered by exclude rules)
    if matrix is not None:
        if not isinstance(matrix, dict) or not matrix:
            raise ValueError(f"'matrix' in {path} must be a non-empty YAML mapping")
        keys = [str(k) for k in matrix]
        axes = []
        for k, vals in matrix.items():
            if not isinstance(vals, list) or not vals:
                raise ValueError(f"Matrix axis '{k}' in {path} must be a non-empty list")
            axes.append(vals)
        for combo in itertools.product(*axes):
            params = dict(zip(keys, combo))
            if not _is_excluded(params, excludes):
                _add(_format_case_id(params), params, {})

    # Append explicit cases after matrix expansion
    if explicit_cases is not None:
        for entry in explicit_cases:
            params = dict(entry.get("params") or {})
            sim = dict(entry.get("sim") or {})
            case_id = str(entry.get("id") or "").strip() or _format_case_id(params)
            _add(case_id, params, sim)

    if matrix is None and explicit_cases is None:
        _add("default", {}, {})

    if not cases:
        raise ValueError(f"Case manifest produced zero test cases: {path}")

    return cases


def discover_sim_cases(
    cores_root: Path = CORES_ROOT,
    *,
    cases_paths: list[Path] | None = None,
) -> list[SimTestCase]:
    """Discover all declarative simulation cases under ``cores_root`` or explicit files."""
    manifests = list(cases_paths) if cases_paths else sorted(cores_root.rglob(CASE_FILENAME))
    return [case for manifest in manifests for case in load_cases_file(manifest)]
