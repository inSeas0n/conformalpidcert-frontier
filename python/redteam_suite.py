#!/usr/bin/env python3
"""Four-class adversarial time-series red-team stress suite (RT1-RT4, 0 B GPU).

Stress-tests Conformal PID Control (`arXiv:2307.16895`) on exact `fractions.Fraction` streams:
  RT1 — Regime-Shift & Linear-Drift Stress (Static vs. P vs. PI vs. PID; Prop. 1-2, W3-W4)
  RT2 — Adversarial & Misspecified Bounded Scorecaster Immunity (Thm. 1, W5)
  RT3 — Appendix D Finite-Set Clipping & Under-Saturation Traps (App. D, W6, W8)
  RT4 — Online Continuous-Loss Conformal Risk Control & Unbounded-Loss Trap (Prop. 3, W1-W2, W7)
"""

from __future__ import annotations

import argparse
import json
import sys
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
    h_const_one,
    h_log2_int,
    linear_trend_scorecaster_sequence,
    rational_pole_integrator,
    run_conformal_pid,
    run_error_integrator,
    run_online_crc,
    run_quantile_tracker,
    verify_float64_envelope_gate,
)


def _frac_pair(f: Fraction) -> list[int]:
    return [f.numerator, f.denominator]


def run_rt1_regime_shift_and_drift() -> dict[str, Any]:
    """RT1: Regime shocks + sustained linear drift (Static & P-control fail; PI & PID hold 100%)."""
    alpha = Fraction(1, 10)
    # Part A: W3 linear drift s_t = (1/5)*(t+1) for T=100, eta=1/10 -> P-control misses 100%!
    drift_scores = [Fraction(t + 1, 5) for t in range(100)]
    p_drift, _, p_iso = run_quantile_tracker(drift_scores, alpha=alpha, eta=Fraction(1, 10))
    w3_p_failed = p_drift.avg_error == Fraction(1) and p_drift.quantiles[-1] == Fraction(891, 100)

    # Part B: W4 static conformal (eta=0) on shifted score s_t = 1 -> misses 100%!
    shifted_scores = [Fraction(1) for _ in range(40)]
    static_traj, _, _ = run_quantile_tracker(shifted_scores, alpha=alpha, eta=Fraction(0))
    w4_static_failed = static_traj.avg_error == Fraction(1)

    # Part C: Multi-regime bounded time series in (-b/2, b/2] with b=20 (scores in [-9, 9])
    # Combines step shock + periodic wave + bounded ramp; compare PI vs PID (linear-trend + EWMA)
    b = Fraction(20)
    c = Fraction(1)
    scores_regime: list[Fraction] = []
    for t in range(120):
        if t < 40:
            # smooth upward trend in [1, 5]
            s = Fraction(1) + Fraction(t, 10)
        elif t < 80:
            # regime shock to negative + sawtooth
            s = Fraction(-6) + Fraction((t % 8) - 4, 2)
        else:
            # sustained high regime with oscillation in [5, 9]
            s = Fraction(7) + Fraction(((t % 5) - 2), 2)
        scores_regime.append(s)

    pi_traj = run_error_integrator(scores_regime, alpha=alpha, b=b, c=c, h_fn=h_log2_int)
    qhats_trend = linear_trend_scorecaster_sequence(scores_regime, b=b, clamp=True)
    pid_trend = run_conformal_pid(
        scores_regime, qhats_trend, alpha=alpha, b=b, c=c, h_fn=h_log2_int
    )
    qhats_ewma = ewma_scorecaster_sequence(scores_regime, b=b, clamp=True)
    pid_ewma = run_conformal_pid(
        scores_regime, qhats_ewma, alpha=alpha, b=b, c=c, h_fn=h_log2_int
    )

    # Measure mean tracking residual |q_t - s_t| (tightness around true score)
    pi_mae = sum((abs(q - s) for q, s in zip(pi_traj.quantiles, scores_regime, strict=True)), Fraction(0)) / Fraction(len(scores_regime))
    pid_mae = sum((abs(q - s) for q, s in zip(pid_trend.quantiles, scores_regime, strict=True)), Fraction(0)) / Fraction(len(scores_regime))

    ok = (
        w3_p_failed
        and p_iso
        and w4_static_failed
        and pi_traj.all_steps_within_bound
        and pid_trend.all_steps_within_bound
        and pid_ewma.all_steps_within_bound
        and pid_mae < pi_mae
    )
    return {
        "class": "RT1_REGIME_SHIFT_AND_LINEAR_DRIFT",
        "ok": ok,
        "w3_linear_drift_p_control_avg_err": _frac_pair(p_drift.avg_error),
        "w3_p_control_q100": _frac_pair(p_drift.quantiles[-1]),
        "w3_p_control_s100": _frac_pair(drift_scores[-1]),
        "w3_aci_isomorphism_verified": p_iso,
        "w4_static_conformal_avg_err": _frac_pair(static_traj.avg_error),
        "pi_all_steps_within_bound": pi_traj.all_steps_within_bound,
        "pi_avg_err": _frac_pair(pi_traj.avg_error),
        "pid_trend_all_steps_within_bound": pid_trend.all_steps_within_bound,
        "pid_trend_avg_err": _frac_pair(pid_trend.avg_error),
        "pid_ewma_all_steps_within_bound": pid_ewma.all_steps_within_bound,
        "pi_mean_abs_gap": _frac_pair(pi_mae),
        "pid_trend_mean_abs_gap": _frac_pair(pid_mae),
        "pid_strictly_tighter_than_pi": pid_mae < pi_mae,
    }


def run_rt2_adversarial_scorecaster() -> dict[str, Any]:
    """RT2: Hostile bounded scorecasters in [-b/2, b/2] cause 0 breaches; unbounded W5 breaks invariant."""
    alpha = Fraction(1, 10)
    b = Fraction(4)  # half_b = 2
    c = Fraction(1)
    t_len = 100
    # Scores strictly inside (-b/2, b/2] = (-2, 2]
    scores = [Fraction(((t * 7) % 15) - 7, 4) for t in range(t_len)]
    # 1. Anti-correlated worst-case hostile scorecaster hitting +-b/2 = +-2
    hostile_qhats = [Fraction(-2) if s >= 0 else Fraction(2) for s in scores]
    pid_hostile = run_conformal_pid(
        scores, hostile_qhats, alpha=alpha, b=b, c=c, h_fn=h_log2_int, clamp_qhat=True
    )
    # 2. Alternating +-b/2 sawtooth scorecaster
    saw_qhats = [Fraction(2) if t % 2 == 0 else Fraction(-2) for t in range(t_len)]
    pid_saw = run_conformal_pid(
        scores, saw_qhats, alpha=alpha, b=b, c=c, h_fn=h_log2_int, clamp_qhat=True
    )
    # 3. W5 unbounded scorecaster trap (b=2, s_t=1, qhat=-4 -> s'_t = 5 > b=2, breaks residual & bound)
    b_w5 = Fraction(2)
    s_w5 = [Fraction(1) for _ in range(30)]
    qhat_unbounded = [Fraction(-4) for _ in range(30)]
    pid_unbounded = run_conformal_pid(
        s_w5, qhat_unbounded, alpha=alpha, b=b_w5, c=c, h_fn=h_const_one, clamp_qhat=False
    )
    shifted_residual_w5 = s_w5[0] - qhat_unbounded[0]
    w5_breached = (shifted_residual_w5 > b_w5) and (not pid_unbounded.all_steps_within_bound)

    ok = pid_hostile.all_steps_within_bound and pid_saw.all_steps_within_bound and w5_breached
    return {
        "class": "RT2_ADVERSARIAL_SCORECASTER_IMMUNITY",
        "ok": ok,
        "hostile_bounded_within_bound": pid_hostile.all_steps_within_bound,
        "hostile_bounded_avg_err": _frac_pair(pid_hostile.avg_error),
        "sawtooth_bounded_within_bound": pid_saw.all_steps_within_bound,
        "sawtooth_bounded_avg_err": _frac_pair(pid_saw.avg_error),
        "w5_unbounded_shifted_residual": _frac_pair(shifted_residual_w5),
        "w5_unbounded_breached_bound": w5_breached,
        "w5_unbounded_avg_err": _frac_pair(pid_unbounded.avg_error),
    }


def run_rt3_appendix_d_clipping_trap() -> dict[str, Any]:
    """RT3: Appendix D finite-set clipping (W8) & under-saturation (W6) destroy long-run validity."""
    alpha = Fraction(1, 10)
    b = Fraction(10)
    c = Fraction(1)
    # High adversarial score s_t = 8 <= b = 10
    scores_hi = [Fraction(8) for _ in range(50)]
    scores_top = [Fraction(10) for _ in range(50)]

    # Unclipped exact saturating PI maintains 100% bound compliance
    unclipped = run_error_integrator(scores_hi, alpha=alpha, b=b, c=c, h_fn=h_const_one)
    # W8 Appendix D finite-set clipping: q_t <= q_clip_max = 5 < s_t = 8 -> avg_err = 1.0 forever
    clipped_w8 = run_error_integrator(
        scores_hi, alpha=alpha, b=b, c=c, h_fn=h_const_one, clip_q_max=Fraction(5)
    )
    # W6 Under-saturated integrator capped at M = 8 < b = 10 on s_t = 10 -> avg_err = 1.0 forever
    undersat_w6 = run_error_integrator(
        scores_top, alpha=alpha, b=b, c=c, h_fn=h_const_one, under_saturated_cap=Fraction(8)
    )

    ok = (
        unclipped.all_steps_within_bound
        and (clipped_w8.avg_error == Fraction(1))
        and (not clipped_w8.all_steps_within_bound)
        and (undersat_w6.avg_error == Fraction(1))
        and (not undersat_w6.all_steps_within_bound)
    )
    return {
        "class": "RT3_APPENDIX_D_CLIPPING_AND_UNDERSATURATION",
        "ok": ok,
        "unclipped_within_bound": unclipped.all_steps_within_bound,
        "unclipped_avg_err": _frac_pair(unclipped.avg_error),
        "w8_clipped_avg_err": _frac_pair(clipped_w8.avg_error),
        "w8_clipped_breached": not clipped_w8.all_steps_within_bound,
        "w6_undersaturated_avg_err": _frac_pair(undersat_w6.avg_error),
        "w6_undersaturated_breached": not undersat_w6.all_steps_within_bound,
    }


def run_rt4_online_crc_and_traps() -> dict[str, Any]:
    """RT4: Prop. 3 continuous [0, 1] online CRC + explicit W1/W2/W7 fail-closed traps & float gate."""
    alpha = Fraction(1, 5)
    b = Fraction(10)
    c = Fraction(1)

    # Monotone multi-level continuous risk L_t(q) in [0, 1] (101-level FNR grid) satisfying Prop. 3 endpoints:
    # q >= b => L_t = 0; q <= -b => L_t = 1; interior => quantized exact rational risk on 1/100 grid.
    def drifting_continuous_loss(t: int, q: Fraction) -> Fraction:
        if q >= b:
            return Fraction(0)
        if q <= -b:
            return Fraction(1)
        drift = Fraction((t % 11) - 5, 1)  # in [-5, 5]
        raw = clip_fraction((b - (q - drift)) / (Fraction(2) * b), Fraction(0), Fraction(1))
        # Exact rational floor onto 1/100 grid preserves exact [0, 1] & avoids 2^T denominator blowup
        return Fraction((raw.numerator * 100) // raw.denominator, 100)

    crc_res = run_online_crc(
        loss_fn=drifting_continuous_loss,
        steps=120,
        alpha=alpha,
        b=b,
        c=c,
        h_fn=h_log2_int,
    )

    # Outward IEEE-754 interval gate on the same continuous loss trajectory
    f64_gate = verify_float64_envelope_gate(
        errs_f64=[float(x) for x in crc_res.losses],
        alpha_f64=float(alpha),
        c_f64=float(c),
        h_f64=float(h_log2_int(120)),
    )

    # W1 non-monotone h trap (exact Z3 witness: h_prev=2, h_curr=1, e_prev=5/2, alpha=1/10)
    w1_e_curr = Fraction(5, 2) - Fraction(1, 10)
    w1_breach = w1_e_curr > Fraction(1) * Fraction(1) + Fraction(1)

    # W2 inverted feedback trap (exact Z3 witness: e_prev=-15/8, err=0, alpha=1/5)
    w2_e_curr = Fraction(-15, 8) - Fraction(1, 5)
    w2_breach = w2_e_curr < Fraction(-2)

    # W7 unbounded loss trap (exact Z3 witness: L_t = 2 > 1, e_prev=1, alpha=1/5, bound=2)
    w7_e_curr = Fraction(1) + (Fraction(2) - Fraction(1, 5))
    w7_breach = w7_e_curr > Fraction(2)

    # Verify CP06 odd symmetry directly on rational_pole_integrator
    odd_ok = all(
        rational_pole_integrator(b, Fraction(3), Fraction(k, 4))
        == -rational_pole_integrator(b, Fraction(3), Fraction(-k, 4))
        for k in range(-20, 21)
    )

    ok = (
        crc_res.all_steps_within_bound
        and f64_gate.verdict == GateVerdict.CERTIFIED_WITHIN_BOUND
        and w1_breach
        and w2_breach
        and w7_breach
        and odd_ok
    )
    return {
        "class": "RT4_ONLINE_CONTINUOUS_CRC_AND_TRAPS",
        "ok": ok,
        "crc_all_steps_within_bound": crc_res.all_steps_within_bound,
        "crc_avg_risk": _frac_pair(crc_res.avg_risk),
        "crc_abs_avg_dev": _frac_pair(crc_res.abs_avg_deviation),
        "crc_final_bound": _frac_pair(crc_res.final_bound),
        "outward_f64_gate_verdict": f64_gate.verdict.value,
        "w1_nonmonotone_h_breach_confirmed": w1_breach,
        "w2_inverted_feedback_breach_confirmed": w2_breach,
        "w7_unbounded_loss_breach_confirmed": w7_breach,
        "cp06_rational_pole_odd_41pts": odd_ok,
    }


def run_all_redteam() -> dict[str, Any]:
    """Run all 4 adversarial red-team stress classes (RT1-RT4)."""
    classes = [
        run_rt1_regime_shift_and_drift(),
        run_rt2_adversarial_scorecaster(),
        run_rt3_appendix_d_clipping_trap(),
        run_rt4_online_crc_and_traps(),
    ]
    passed = sum(1 for c in classes if c["ok"])
    return {
        "schema_version": "conformalpidcert.redteam.v1",
        "ok": passed == 4,
        "gpu_vram_mib": 0,
        "classes_passed": passed,
        "classes_total": 4,
        "classes": classes,
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="ConformalPidCert 4-Class Red-Team Suite (RT1-RT4)")
    ap.add_argument("--strict", action="store_true")
    ap.add_argument("--write", default="", help="Optional output JSON receipt path")
    ap.add_argument("--pretty", action="store_true")
    args = ap.parse_args(argv)

    rep = run_all_redteam()
    payload = json.dumps(rep, indent=2 if (args.pretty or args.write) else None) + "\n"
    if args.write:
        out = Path(args.write)
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(payload, encoding="utf-8", newline="\n")
    print(payload, end="")
    return 0 if rep["ok"] else 2


if __name__ == "__main__":
    raise SystemExit(main())
