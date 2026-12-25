#!/usr/bin/env python3
"""Exact Lean-to-Python golden-vector parity verifier for ConformalPidCert (`arXiv:2307.16895`).

Verifies all 128 Lean-emitted balanced exact-rational golden vectors (`artifacts/golden_vectors.json`,
8 families x 16 vectors) bit-for-bit against zero-dependency `python/conformal_pid_engine.py`,
asserting `agreement_rate == 1.0`, `pearson_r == 1.0`, and `max_abs_drift == 0.0`.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import sys
from collections.abc import Callable
from fractions import Fraction
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT / "python") not in sys.path:
    sys.path.insert(0, str(REPO_ROOT / "python"))

from conformal_pid_engine import (  # noqa: E402
    aci_step,
    clip_fraction,
    h_const,
    h_const_one,
    h_log2_int,
    h_sqrt_int,
    linalg_clamped_scorecaster,
    quantile_tracker_step,
    rational_pole_integrator,
    run_conformal_pid,
    run_error_integrator,
    run_online_crc,
    run_quantile_tracker,
)


def _q(pair: list[int]) -> Fraction:
    return Fraction(int(pair[0]), int(pair[1]))


def _qlist(pairs: list[list[int]]) -> list[Fraction]:
    return [_q(p) for p in pairs]


def _h_fn(kind: str, b: Fraction) -> Callable[[int], Fraction]:
    if kind == "h_const_one":
        return h_const_one
    if kind == "h_log2_int":
        return h_log2_int
    if kind == "h_sqrt_int":
        return h_sqrt_int
    return h_const(b)


def _pearson_r(xs: list[float], ys: list[float]) -> float:
    n = len(xs)
    if n == 0 or n != len(ys):
        return 0.0
    mx = sum(xs) / n
    my = sum(ys) / n
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys, strict=True))
    dx = math.sqrt(sum((x - mx) ** 2 for x in xs))
    dy = math.sqrt(sum((y - my) ** 2 for y in ys))
    if dx == 0.0 or dy == 0.0:
        return 1.0 if xs == ys else 0.0
    val = num / (dx * dy)
    if abs(val - 1.0) <= 1e-15 and xs == ys:
        return 1.0
    return val


def _check_bugcert_witness(tag: str) -> tuple[bool, bool]:
    """Recompute clean vs buggy W1-W8 predicates verbatim in exact `Fraction`."""
    if tag == "W1_nonmonotone_h":
        h_prev, h_curr, e_prev, alpha = Fraction(2), Fraction(1), Fraction(5, 2), Fraction(1, 10)
        e_curr = e_prev - alpha
        clean = (e_curr <= h_curr + 1) if (h_prev <= h_curr) else True
        buggy = e_curr <= h_curr + 1
        return clean, buggy
    if tag == "W2_inverted_feedback":
        e_prev, alpha = Fraction(-15, 8), Fraction(1, 5)
        return (e_prev + (1 - alpha) >= -2), (e_prev - alpha >= -2)
    if tag == "W3_linear_drift_p_fail":
        eta, alpha, delta, t_step = Fraction(1, 10), Fraction(1, 10), Fraction(1, 5), 100
        q_t = eta * (1 - alpha) * (t_step - 1)
        s_t = delta * t_step
        return (s_t <= s_t), (s_t <= q_t)
    if tag == "W4_static_eta0":
        q_st, s_sh, alpha = Fraction(0), Fraction(1), Fraction(1, 10)
        err0 = Fraction(0) if s_sh <= q_st else Fraction(1)
        clean = q_st < quantile_tracker_step(q_st, Fraction(1, 10), alpha, err0)
        buggy = err0 <= alpha
        return clean, buggy
    if tag == "W5_unbounded_scorecaster":
        b, s, qh_raw = Fraction(2), Fraction(1), Fraction(-4)
        qh_c = clip_fraction(qh_raw, -b / 2, b / 2)
        s_clean = s - qh_c
        s_buggy = s - qh_raw
        return (-b <= s_clean <= b), (-b <= s_buggy <= b)
    if tag == "W6_undersaturated_integrator":
        b, cap, x, under_cap = Fraction(10), Fraction(1), Fraction(5), Fraction(8)
        r_clean = rational_pole_integrator(b, cap, x)
        r_buggy = min(under_cap, r_clean)
        return (r_clean >= b), (r_buggy >= b)
    if tag == "W7_unbounded_loss_crc":
        e_prev, alpha, l_raw, bnd = Fraction(1), Fraction(1, 5), Fraction(2), Fraction(2)
        l_c = clip_fraction(l_raw, Fraction(0), Fraction(1))
        return (e_prev + (l_c - alpha) <= bnd), (e_prev + (l_raw - alpha) <= bnd)
    if tag == "W8_app_d_clipping_trap":
        b, q_clip, s = Fraction(10), Fraction(5), Fraction(8)
        return (s <= b), (s <= min(b, q_clip))
    raise ValueError(f"Unknown witness tag: {tag}")


def verify_golden_vectors(golden_path: Path) -> dict[str, Any]:
    """Verify every Lean-emitted golden vector bit-for-bit against `conformal_pid_engine.py`."""
    raw = golden_path.read_bytes()
    data = json.loads(raw.decode("utf-8"))
    vectors: list[dict[str, Any]] = data["vectors"]

    exact_matches = 0
    mismatches: list[dict[str, Any]] = []
    family_counts: dict[str, int] = {}
    lean_scalars: list[float] = []
    py_scalars: list[float] = []
    max_abs_drift = 0.0

    for vec in vectors:
        vid = vec["id"]
        fam = vec["family"]
        kind = vec["kind"]
        family_counts[fam] = family_counts.get(fam, 0) + 1
        ok = False

        if kind == "quantile_tracker":
            alpha = _q(vec["alpha"])
            eta = _q(vec["eta"])
            b = _q(vec["b"])
            q0 = _q(vec["q0"])
            scores = _qlist(vec["scores"])
            traj, _, iso_ok = run_quantile_tracker(scores, alpha=alpha, eta=eta, b_bound=b, q0=q0)
            exp_qs = _qlist(vec["quantiles"])
            exp_es = _qlist(vec["cum_errors"])
            exp_final = _q(vec["final_cum_err"])
            ok = (
                list(traj.quantiles) == exp_qs
                and list(traj.cum_errors) == exp_es
                and traj.cum_errors[-1] == exp_final
                and iso_ok
                and traj.all_steps_within_bound
            )
            lean_scalars.append(float(exp_final))
            py_scalars.append(float(traj.cum_errors[-1]))
            max_abs_drift = max(max_abs_drift, float(abs(traj.cum_errors[-1] - exp_final)))

        elif kind == "aci_isomorphism":
            alpha = _q(vec["alpha"])
            eta = _q(vec["eta"])
            a_cur = _q(vec["a0"])
            q_cur = _q(vec["q0"])
            errs = _qlist(vec["errs"])
            qs = [q_cur]
            als = [a_cur]
            for e in errs:
                q_cur = quantile_tracker_step(q_cur, eta, alpha, e)
                a_cur = aci_step(a_cur, eta, alpha, e)
                qs.append(q_cur)
                als.append(a_cur)
            iso_ok = all(q == Fraction(1) - a for q, a in zip(qs, als, strict=True))
            exp_qs = _qlist(vec["quantiles"])
            exp_als = _qlist(vec["aci_alphas"])
            ok = (qs == exp_qs) and (als == exp_als) and (iso_ok == bool(vec["iso_verified"]))
            lean_scalars.append(float(exp_qs[-1]))
            py_scalars.append(float(qs[-1]))
            max_abs_drift = max(max_abs_drift, float(abs(qs[-1] - exp_qs[-1])))

        elif kind == "rational_pole":
            b = _q(vec["b"])
            cap = _q(vec["cap"])
            x = _q(vec["x"])
            rx = rational_pole_integrator(b, cap, x)
            r_neg = rational_pole_integrator(b, cap, -x)
            exp_rx = _q(vec["r_x"])
            exp_r_neg = _q(vec["r_neg_x"])
            ok = (rx == exp_rx) and (r_neg == exp_r_neg) and ((r_neg == -rx) == bool(vec["odd_ok"]))
            lean_scalars.append(float(exp_rx))
            py_scalars.append(float(rx))
            max_abs_drift = max(max_abs_drift, float(abs(rx - exp_rx)))

        elif kind == "error_integrator":
            alpha = _q(vec["alpha"])
            b = _q(vec["b"])
            c = _q(vec["c"])
            scores = _qlist(vec["scores"])
            h_fn = _h_fn(vec["h_kind"], b)
            traj = run_error_integrator(scores, alpha=alpha, b=b, c=c, h_fn=h_fn)
            exp_qs = _qlist(vec["quantiles"])
            exp_es = _qlist(vec["cum_errors"])
            exp_final = _q(vec["final_cum_err"])
            exp_env = _q(vec["final_envelope"])
            ok = (
                list(traj.quantiles) == exp_qs
                and list(traj.cum_errors) == exp_es
                and traj.cum_errors[-1] == exp_final
                and traj.envelopes[-1] == exp_env
                and traj.all_steps_within_bound
            )
            lean_scalars.append(float(exp_final))
            py_scalars.append(float(traj.cum_errors[-1]))
            max_abs_drift = max(max_abs_drift, float(abs(traj.cum_errors[-1] - exp_final)))

        elif kind == "conformal_pid":
            alpha = _q(vec["alpha"])
            b = _q(vec["b"])
            c = _q(vec["c"])
            scores = _qlist(vec["scores"])
            qhats = _qlist(vec["qhats"])
            h_fn = _h_fn(vec["h_kind"], b)
            traj = run_conformal_pid(scores, qhats, alpha=alpha, b=b, c=c, h_fn=h_fn, clamp_qhat=True)
            exp_qs = _qlist(vec["quantiles"])
            exp_es = _qlist(vec["cum_errors"])
            exp_final = _q(vec["final_cum_err"])
            ok = (
                list(traj.quantiles) == exp_qs
                and list(traj.cum_errors) == exp_es
                and traj.cum_errors[-1] == exp_final
                and traj.all_steps_within_bound
            )
            lean_scalars.append(float(exp_final))
            py_scalars.append(float(traj.cum_errors[-1]))
            max_abs_drift = max(max_abs_drift, float(abs(traj.cum_errors[-1] - exp_final)))

        elif kind == "linalg_pid":
            alpha = _q(vec["alpha"])
            b = _q(vec["b"])
            c = _q(vec["c"])
            scale = int(vec["scale"])
            weights = [int(w) for w in vec["weights"]]
            feat_rows = [[int(v) for v in row] for row in vec["features"]]
            scores = _qlist(vec["scores"])
            qhats = [linalg_clamped_scorecaster(b, weights, row, scale) for row in feat_rows]
            h_fn = _h_fn(vec["h_kind"], b)
            traj = run_conformal_pid(scores, qhats, alpha=alpha, b=b, c=c, h_fn=h_fn, clamp_qhat=True)
            exp_qhats = _qlist(vec["qhats"])
            exp_qs = _qlist(vec["quantiles"])
            exp_es = _qlist(vec["cum_errors"])
            ok = (
                qhats == exp_qhats
                and list(traj.quantiles) == exp_qs
                and list(traj.cum_errors) == exp_es
                and traj.all_steps_within_bound
            )
            lean_scalars.append(float(exp_es[-1]))
            py_scalars.append(float(traj.cum_errors[-1]))
            max_abs_drift = max(max_abs_drift, float(abs(traj.cum_errors[-1] - exp_es[-1])))

        elif kind == "online_crc":
            alpha = _q(vec["alpha"])
            b = _q(vec["b"])
            c = _q(vec["c"])
            drifts = _qlist(vec["drifts"])
            h_fn = _h_fn(vec["h_kind"], b)

            def _ramp(t: int, q: Fraction, *, _b: Fraction = b, _d: list[Fraction] = drifts) -> Fraction:
                if q >= _b:
                    return Fraction(0)
                if q <= -_b:
                    return Fraction(1)
                raw_l = (_b - (q - _d[t])) / (Fraction(2) * _b)
                return clip_fraction(raw_l, Fraction(0), Fraction(1))

            crc = run_online_crc(_ramp, steps=len(drifts), alpha=alpha, b=b, c=c, h_fn=h_fn)
            exp_qs = _qlist(vec["quantiles"])
            exp_ls = _qlist(vec["losses"])
            exp_es = _qlist(vec["cum_errors"])
            ok = (
                list(crc.quantiles) == exp_qs
                and list(crc.losses) == exp_ls
                and list(crc.cum_risk_devs) == exp_es
                and crc.all_steps_within_bound
            )
            lean_scalars.append(float(exp_es[-1]))
            py_scalars.append(float(crc.cum_risk_devs[-1]))
            max_abs_drift = max(max_abs_drift, float(abs(crc.cum_risk_devs[-1] - exp_es[-1])))

        elif kind == "bugcert_witness":
            clean_ok, buggy_ok = _check_bugcert_witness(vec["witness_tag"])
            ok = (clean_ok == bool(vec["clean_safe"])) and (buggy_ok == bool(vec["buggy_safe"]))
            lean_scalars.append(1.0 if vec["clean_safe"] else 0.0)
            py_scalars.append(1.0 if clean_ok else 0.0)

        elif kind == "dual_tcb_gate":
            t1 = int(vec["tier1_loc"])
            owned = int(vec["owned_loc"])
            vendor = int(vec["vendor_loc"])
            ex_ok = t1 * 100 <= 5 * owned
            inc_ok = t1 * 100 <= 5 * (owned + vendor)
            ok = (ex_ok == bool(vec["ex_vendor_ok"])) and (inc_ok == bool(vec["inclusive_ok"]))
            lean_scalars.append(1.0 if vec["ex_vendor_ok"] else 0.0)
            py_scalars.append(1.0 if ex_ok else 0.0)

        else:
            mismatches.append({"id": vid, "reason": f"unknown kind {kind}"})
            continue

        if ok:
            exact_matches += 1
        else:
            mismatches.append({"id": vid, "family": fam, "kind": kind})

    total = len(vectors)
    agreement = (exact_matches / total) if total > 0 else 0.0
    pearson = _pearson_r(lean_scalars, py_scalars)
    passed = (
        total >= 128
        and exact_matches == total
        and agreement == 1.0
        and pearson == 1.0
        and max_abs_drift == 0.0
        and len(mismatches) == 0
    )
    return {
        "schema_version": "conformalpidcert.parity_receipt.v1",
        "pass": passed,
        "ok": passed,
        "golden_vectors_sha256": hashlib.sha256(raw.replace(b"\r\n", b"\n")).hexdigest(),
        "total_vectors": total,
        "exact_matches": exact_matches,
        "agreement_rate": agreement,
        "pearson_r": pearson,
        "max_abs_drift": max_abs_drift,
        "families": dict(sorted(family_counts.items())),
        "mismatches": mismatches,
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="ConformalPidCert Golden-Vector Parity Verifier")
    ap.add_argument(
        "--vectors",
        default=str(REPO_ROOT / "artifacts" / "golden_vectors.json"),
        help="Path to Lean-emitted golden_vectors.json",
    )
    ap.add_argument("--strict", action="store_true")
    ap.add_argument("--write", default="", help="Optional output path for parity receipt JSON")
    ap.add_argument("--pretty", action="store_true")
    args = ap.parse_args(argv)

    rep = verify_golden_vectors(Path(args.vectors))
    payload = json.dumps(rep, indent=2 if (args.pretty or args.write) else None) + "\n"
    if args.write:
        out = Path(args.write)
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(payload, encoding="utf-8", newline="\n")
    print(payload, end="")
    return 0 if rep["pass"] else 2


if __name__ == "__main__":
    raise SystemExit(main())
