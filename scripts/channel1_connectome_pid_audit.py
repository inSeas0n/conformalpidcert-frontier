#!/usr/bin/env python3
"""Strictly read-only Channel-1 Connectome wave-drift Conformal PID audit (`?mode=ro`, `0` writes).

Audits two local Connectome telemetry streams strictly read-only (`0` mutations to live stores,
`0 B` GPU, zero host-path leakage in emitted receipts, with a deterministic offline CI fallback):
  1. `%LOCALAPPDATA%\\connectome\\ev_calibration.sqlite` (copied to a disposable `TemporaryDirectory`
     and opened strictly via SQLite URI `?mode=ro` + `PRAGMA query_only = ON`) as an online
     non-stationary calibration residual stream across waves, comparing Static Conformal,
     Quantile Tracker (P), Rational-Pole PI, and EWMA-Scorecast PID (`Eq. 11`).
  2. `%LOCALAPPDATA%\\connectome\\reflex_ab_evidence.json` (read-only) to construct a bounded
     `[0, 1]` online risk sequence (`Prop. 3`) tracking reflex-gate false-escalation risk under
     wave-to-wave drift.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import shutil
import sqlite3
import sys
import tempfile
from fractions import Fraction
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT / "python") not in sys.path:
    sys.path.insert(0, str(REPO_ROOT / "python"))

from conformal_pid_engine import (  # noqa: E402
    GateVerdict,
    clip_fraction,
    ewma_scorecaster_sequence,
    h_log2_int,
    run_conformal_pid,
    run_error_integrator,
    run_online_crc,
    run_quantile_tracker,
    verify_float64_envelope_gate,
)

# Deterministic offline CI fallback fixture (zero host dependencies when Connectome stores absent)
CI_FALLBACK_EV_RESIDUALS: tuple[tuple[int, int], ...] = (
    (1, 4), (3, 10), (3, 10), (7, 20), (2, 5), (1, 5), (3, 10), (1, 2),
    (3, 5), (11, 20), (3, 4), (7, 10), (4, 5), (13, 20), (1, 2), (9, 20),
    (2, 5), (3, 10), (7, 20), (1, 4), (3, 5), (7, 10), (13, 20), (3, 4),
    (1, 5), (3, 10), (9, 20), (1, 2), (11, 20), (3, 5), (1, 4), (7, 20),
)

CI_FALLBACK_REFLEX_RISKS: tuple[tuple[int, int], ...] = (
    (1, 20), (1, 10), (3, 20), (1, 5), (1, 4), (3, 10), (1, 5), (3, 20),
    (1, 10), (1, 20), (1, 4), (7, 20), (3, 10), (1, 5), (3, 20), (1, 10),
)


def _quantize_1000(val: float) -> Fraction:
    """Deterministic exact rational quantization to 1/1000 grid for bit-exact Fraction tracking."""
    return Fraction(int(round(val * 1000.0)), 1000)


def _read_ev_calibration_ro(db_path: Path) -> tuple[list[Fraction], dict[str, Any]]:
    """Read resolved EV calibration residuals strictly read-only via disposable snapshot."""
    if not db_path.is_file():
        residuals = [Fraction(n, d) for n, d in CI_FALLBACK_EV_RESIDUALS]
        return residuals, {
            "source_mode": "ci_fallback_fixture",
            "uri_mode": "ro",
            "rows_total": len(residuals),
            "rows_resolved": len(residuals),
            "stream_sha256": hashlib.sha256(
                json.dumps(CI_FALLBACK_EV_RESIDUALS).encode("utf-8")
            ).hexdigest(),
        }

    with tempfile.TemporaryDirectory() as td:
        tmp_db = Path(td) / db_path.name
        shutil.copy2(db_path, tmp_db)
        for suffix in ("-wal", "-shm"):
            sidecar = db_path.parent / (db_path.name + suffix)
            if sidecar.is_file():
                shutil.copy2(sidecar, Path(td) / sidecar.name)
        uri = f"file:{tmp_db.as_posix()}?mode=ro"
        con = sqlite3.connect(uri, uri=True)
        try:
            con.execute("PRAGMA query_only = ON")
            total_cnt = int(con.execute("SELECT COUNT(*) FROM ev_predictions").fetchone()[0])
            rows = con.execute(
                "SELECT predicted_p, realized_outcome FROM ev_predictions "
                "WHERE realized_outcome IS NOT NULL "
                "ORDER BY created_utc ASC, prediction_id ASC"
            ).fetchall()
        finally:
            con.close()

    if not rows:
        residuals = [Fraction(n, d) for n, d in CI_FALLBACK_EV_RESIDUALS]
        return residuals, {
            "source_mode": "ci_fallback_empty_db",
            "uri_mode": "ro",
            "rows_total": total_cnt,
            "rows_resolved": 0,
            "stream_sha256": hashlib.sha256(b"empty").hexdigest(),
        }

    # Bounded calibration residual score s_t = |realized_outcome - predicted_p| in [0, 1] -> (-1, 1]
    residuals = [
        clip_fraction(
            abs(Fraction(int(realized)) - _quantize_1000(float(pred_p))),
            Fraction(0),
            Fraction(1),
        )
        for pred_p, realized in rows
    ]
    digest_payload = [[r.numerator, r.denominator] for r in residuals]
    return residuals, {
        "source_mode": "live_read_only",
        "uri_mode": "ro",
        "rows_total": total_cnt,
        "rows_resolved": len(residuals),
        "stream_sha256": hashlib.sha256(json.dumps(digest_payload).encode("utf-8")).hexdigest(),
    }


def _read_reflex_ab_ro(json_path: Path) -> tuple[list[Fraction], dict[str, Any]]:
    """Read reflex_ab_evidence.json strictly read-only to form a bounded [0, 1] risk stream."""
    if not json_path.is_file():
        risks = [Fraction(n, d) for n, d in CI_FALLBACK_REFLEX_RISKS]
        return risks, {
            "source_mode": "ci_fallback_fixture",
            "proposals_count": len(risks),
            "nominal_alpha": [1, 20],
            "stream_sha256": hashlib.sha256(
                json.dumps(CI_FALLBACK_REFLEX_RISKS).encode("utf-8")
            ).hexdigest(),
        }

    raw = json_path.read_bytes()
    data = json.loads(raw.decode("utf-8"))
    proposals = data.get("proposals", {})
    risks: list[Fraction] = []
    for key in sorted(proposals.keys()):
        item = proposals[key]
        if not isinstance(item, dict):
            continue
        # Extract bounded escalation risk in [0, 1]: prefer p_value / false_alarm / attempt penalty
        if isinstance(item.get("p_value"), (int, float)):
            r_val = clip_fraction(_quantize_1000(float(item["p_value"])), Fraction(0), Fraction(1))
        else:
            attempt_k = max(1, int(item.get("attempt_k", 1)))
            det_ok = bool(item.get("deterministic_2x", True))
            base = Fraction(1, attempt_k + 3) if det_ok else Fraction(1, 2)
            r_val = clip_fraction(base, Fraction(0), Fraction(1))
        risks.append(r_val)

    if not risks:
        risks = [Fraction(n, d) for n, d in CI_FALLBACK_REFLEX_RISKS]

    # Duplicate once into 2-wave sequence if < 16 entries so multi-wave horizon is exercised
    if len(risks) < 16:
        risks = risks + [clip_fraction(r + Fraction(1, 20), Fraction(0), Fraction(1)) for r in risks]

    alpha_raw = float(data.get("alpha", 0.05))
    alpha_q = clip_fraction(_quantize_1000(alpha_raw), Fraction(1, 100), Fraction(1, 2))
    return risks, {
        "source_mode": "live_read_only",
        "proposals_count": len(proposals),
        "risk_steps": len(risks),
        "nominal_alpha": [alpha_q.numerator, alpha_q.denominator],
        "stream_sha256": hashlib.sha256(raw).hexdigest(),
    }


def _frac_pair(f: Fraction) -> list[int]:
    return [f.numerator, f.denominator]


def run_channel1_pid_audit(
    connectome_dir: Path | None = None,
    *,
    force_ci_fallback: bool = False,
) -> dict[str, Any]:
    """Execute read-only Channel-1 Connectome wave-drift Conformal PID & Online CRC audit."""
    if force_ci_fallback:
        db_path = Path("__nonexistent_ev_calibration.sqlite")
        reflex_path = Path("__nonexistent_reflex_ab_evidence.json")
    else:
        if connectome_dir is None:
            local_app = os.environ.get("LOCALAPPDATA", "")
            connectome_dir = Path(local_app) / "connectome" if local_app else Path()
        db_path = connectome_dir / "ev_calibration.sqlite"
        reflex_path = connectome_dir / "reflex_ab_evidence.json"

    ev_scores, ev_meta = _read_ev_calibration_ro(db_path)
    reflex_risks, reflex_meta = _read_reflex_ab_ro(reflex_path)

    # Stream 1: EV calibration residual scores s_t in [0, 1] subset (-1, 1], b = 2 so s_t in (-b/2, b/2]
    alpha_ev = Fraction(1, 10)
    b_ev = Fraction(2)
    c_ev = Fraction(1)

    static_ev, _, _ = run_quantile_tracker(
        ev_scores, alpha=alpha_ev, eta=Fraction(0), b_bound=b_ev, q0=Fraction(1, 4)
    )
    p_ev, _, p_ev_iso = run_quantile_tracker(
        ev_scores, alpha=alpha_ev, eta=Fraction(1, 10), b_bound=b_ev, q0=Fraction(0)
    )
    pi_ev = run_error_integrator(
        ev_scores, alpha=alpha_ev, b=b_ev, c=c_ev, h_fn=h_log2_int
    )
    qhats_ev = ewma_scorecaster_sequence(ev_scores, b=b_ev, lam=Fraction(3, 10), clamp=True)
    pid_ev = run_conformal_pid(
        ev_scores, qhats_ev, alpha=alpha_ev, b=b_ev, c=c_ev, h_fn=h_log2_int, clamp_qhat=True
    )
    ev_f64_gate = verify_float64_envelope_gate(
        errs_f64=[float(e) for e in pid_ev.errors],
        alpha_f64=float(alpha_ev),
        c_f64=float(c_ev),
        h_f64=float(h_log2_int(len(ev_scores))),
    )

    # Stream 2: Online Continuous-Loss Conformal Risk Control (Prop. 3) over reflex-gate risk
    alpha_rc = Fraction(1, 5)
    b_rc = Fraction(2)
    c_rc = Fraction(1)

    def reflex_loss_fn(t: int, q: Fraction) -> Fraction:
        if q >= b_rc:
            return Fraction(0)
        if q <= -b_rc:
            return Fraction(1)
        base_r = reflex_risks[t]
        # Higher q reduces escalation risk monotonically to 0 at q = b_rc (exact 1/1000 rational grid)
        scale = (b_rc - q) / (Fraction(2) * b_rc)
        raw = clip_fraction(base_r * Fraction(2) * scale, Fraction(0), Fraction(1))
        return Fraction((raw.numerator * 1000) // raw.denominator, 1000)

    crc_reflex = run_online_crc(
        loss_fn=reflex_loss_fn,
        steps=len(reflex_risks),
        alpha=alpha_rc,
        b=b_rc,
        c=c_rc,
        h_fn=h_log2_int,
    )
    rc_f64_gate = verify_float64_envelope_gate(
        errs_f64=[float(x) for x in crc_reflex.losses],
        alpha_f64=float(alpha_rc),
        c_f64=float(c_rc),
        h_f64=float(h_log2_int(len(reflex_risks))),
    )

    ok = (
        p_ev.all_steps_within_bound
        and p_ev_iso
        and pi_ev.all_steps_within_bound
        and pid_ev.all_steps_within_bound
        and ev_f64_gate.verdict == GateVerdict.CERTIFIED_WITHIN_BOUND
        and crc_reflex.all_steps_within_bound
        and rc_f64_gate.verdict == GateVerdict.CERTIFIED_WITHIN_BOUND
    )

    return {
        "schema_version": "conformalpidcert.channel1_pid_audit.v1",
        "ok": ok,
        "read_only_enforced": True,
        "external_writes": 0,
        "gpu_vram_mib": 0,
        "ev_calibration_stream": {
            "telemetry": ev_meta,
            "alpha": _frac_pair(alpha_ev),
            "b": _frac_pair(b_ev),
            "c": _frac_pair(c_ev),
            "static_avg_err": _frac_pair(static_ev.avg_error),
            "p_ctrl_avg_err": _frac_pair(p_ev.avg_error),
            "p_ctrl_within_bound": p_ev.all_steps_within_bound,
            "p_ctrl_aci_isomorphism": p_ev_iso,
            "pi_ctrl_avg_err": _frac_pair(pi_ev.avg_error),
            "pi_ctrl_within_bound": pi_ev.all_steps_within_bound,
            "pi_ctrl_avg_radius": _frac_pair(pi_ev.avg_set_radius),
            "pid_ewma_avg_err": _frac_pair(pid_ev.avg_error),
            "pid_ewma_abs_avg_dev": _frac_pair(pid_ev.abs_avg_deviation),
            "pid_ewma_final_bound": _frac_pair(pid_ev.final_bound),
            "pid_ewma_within_bound": pid_ev.all_steps_within_bound,
            "pid_ewma_avg_radius": _frac_pair(pid_ev.avg_set_radius),
            "pid_outward_f64_gate": ev_f64_gate.verdict.value,
        },
        "reflex_ab_crc_stream": {
            "telemetry": reflex_meta,
            "alpha": _frac_pair(alpha_rc),
            "b": _frac_pair(b_rc),
            "c": _frac_pair(c_rc),
            "crc_avg_risk": _frac_pair(crc_reflex.avg_risk),
            "crc_abs_avg_dev": _frac_pair(crc_reflex.abs_avg_deviation),
            "crc_final_bound": _frac_pair(crc_reflex.final_bound),
            "crc_within_bound": crc_reflex.all_steps_within_bound,
            "crc_outward_f64_gate": rc_f64_gate.verdict.value,
        },
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        description="Read-Only Channel-1 Connectome Wave-Drift Conformal PID Audit"
    )
    ap.add_argument(
        "--read-only",
        action="store_true",
        help="Explicitly confirm read-only mode (always enforced; 0 external writes)",
    )
    ap.add_argument(
        "--ci-fallback",
        action="store_true",
        help="Force deterministic offline CI fallback fixture",
    )
    ap.add_argument("--write", default="", help="Optional path to write redacted receipt JSON")
    ap.add_argument("--pretty", action="store_true")
    args = ap.parse_args(argv)

    receipt = run_channel1_pid_audit(force_ci_fallback=args.ci_fallback)
    payload = json.dumps(receipt, indent=2 if (args.pretty or args.write) else None) + "\n"
    if args.write:
        out = Path(args.write)
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(payload, encoding="utf-8", newline="\n")
    print(payload, end="")
    return 0 if receipt["ok"] else 2


if __name__ == "__main__":
    raise SystemExit(main())
