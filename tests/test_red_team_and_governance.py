#!/usr/bin/env python3
"""Red-team (RT1-RT4), golden-vector parity, Channel-1 read-only, and Dual-TCB governance tests."""

from __future__ import annotations

import json
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
for p in (str(REPO_ROOT / "python"), str(REPO_ROOT)):
    if p not in sys.path:
        sys.path.insert(0, p)

from redteam_suite import run_all_redteam  # noqa: E402
from verify_parity import verify_golden_vectors  # noqa: E402

from scripts.channel1_connectome_pid_audit import run_channel1_pid_audit  # noqa: E402
from scripts.trust_audit import run_hard_negative_self_tests, scan_trust_boundary  # noqa: E402


def test_golden_vector_parity_128_of_128() -> None:
    golden_path = REPO_ROOT / "artifacts" / "golden_vectors.json"
    assert golden_path.is_file(), "artifacts/golden_vectors.json must exist"
    rep = verify_golden_vectors(golden_path)
    assert rep["pass"] is True
    assert rep["total_vectors"] == 128
    assert rep["exact_matches"] == 128
    assert rep["agreement_rate"] == 1.0
    assert rep["pearson_r"] == 1.0
    assert rep["max_abs_drift"] == 0.0
    assert len(rep["families"]) == 8


def test_redteam_suite_all_4_classes() -> None:
    rep = run_all_redteam()
    assert rep["ok"] is True
    assert rep["gpu_vram_mib"] == 0
    assert rep["classes_passed"] == 4
    assert rep["classes_total"] == 4
    for cls_rep in rep["classes"]:
        assert cls_rep["ok"] is True, f"Red-team class failed: {cls_rep['class']}"


def test_channel1_audit_read_only_live_and_ci_fallback() -> None:
    # Always verify deterministic offline CI fallback fixture
    fb = run_channel1_pid_audit(force_ci_fallback=True)
    assert fb["ok"] is True
    assert fb["read_only_enforced"] is True
    assert fb["external_writes"] == 0
    assert fb["gpu_vram_mib"] == 0
    assert fb["ev_calibration_stream"]["telemetry"]["source_mode"] == "ci_fallback_fixture"
    assert fb["ev_calibration_stream"]["pid_ewma_within_bound"] is True
    assert fb["reflex_ab_crc_stream"]["crc_within_bound"] is True

    # Also run default path (uses live Connectome stores ?mode=ro if present, else CI fallback)
    live = run_channel1_pid_audit()
    assert live["ok"] is True
    assert live["read_only_enforced"] is True
    assert live["external_writes"] == 0
    assert live["gpu_vram_mib"] == 0


def test_dual_tcb_boundary_and_8_self_tests() -> None:
    st = run_hard_negative_self_tests()
    assert st["ok"] is True
    assert st["passed_cases"] == 8
    assert st["total_cases"] == 8

    rep = scan_trust_boundary(REPO_ROOT, max_tier1_ratio=0.05)
    assert rep["ok"] is True
    assert rep["anti_goodhart_vendor_excluded"] is True
    assert rep["lean_holes_count"] == 0
    assert rep["python_violations_count"] == 0
    assert rep["strata_4_project_owned"]["tier1_ratio"] <= 0.05
    assert rep["stratum_5_vendored_canon"]["vendored_canon_loc"] > 4000


def test_constellation_core_v160_pin_integrity() -> None:
    pin = json.loads((REPO_ROOT / "artifacts" / "constellation_core_pin.json").read_text(encoding="utf-8"))
    assert pin["version"] == "1.6.0"
    assert pin["zenodo_doi"] == "10.5281/zenodo.25638756"
    assert pin["sha256"] == "aa3d18ed6de75b19050bd8e0b7acca3351fb356badb751b01542c44d2dffefe1"
    assert len(pin["pillars_consumed"]) == 6
