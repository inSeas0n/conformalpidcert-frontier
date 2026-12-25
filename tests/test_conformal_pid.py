#!/usr/bin/env python3
"""Unit and exact-property tests for `python/conformal_pid_engine.py` (`arXiv:2307.16895`)."""

from __future__ import annotations

import math
from fractions import Fraction

import pytest
from conformal_pid_engine import (
    GateVerdict,
    aci_step,
    clip_fraction,
    ewma_scorecaster_sequence,
    h_const,
    h_const_one,
    h_log2_int,
    h_sqrt_int,
    linalg_clamped_scorecaster,
    linear_trend_scorecaster_sequence,
    quantile_tracker_step,
    rational_pole_integrator,
    run_conformal_pid,
    run_error_integrator,
    run_online_crc,
    run_quantile_tracker,
    tan_integrator_interval,
    verify_float64_envelope_gate,
)


def test_prop1_quantile_tracker_and_aci_exact_isomorphism() -> None:
    alpha = Fraction(1, 10)
    eta = Fraction(1, 5)
    b = Fraction(5)
    scores = [Fraction(((t * 13) % 19) - 9, 2) for t in range(80)]
    traj, alphas_aci, iso_ok = run_quantile_tracker(scores, alpha=alpha, eta=eta, b_bound=b)
    assert iso_ok is True
    assert traj.all_steps_within_bound is True
    assert len(alphas_aci) == len(scores)
    for q_t, a_t in zip(traj.quantiles, alphas_aci, strict=True):
        assert q_t == Fraction(1) - a_t
    # Prop. 1 exact bound: |E_T|/T <= (b + eta) / (eta * T)
    expected_bound = (b + eta) / (eta * Fraction(len(scores)))
    assert traj.abs_avg_deviation <= expected_bound


def test_aci_step_algebraic_identity_exhaustive() -> None:
    for eta_num in (1, 3, 7):
        eta = Fraction(eta_num, 20)
        alpha = Fraction(1, 10)
        for a0_num in (-3, 0, 1, 5, 11):
            a0 = Fraction(a0_num, 10)
            q0 = Fraction(1) - a0
            for err in (Fraction(0), Fraction(1)):
                q1 = quantile_tracker_step(q0, eta, alpha, err)
                a1 = aci_step(a0, eta, alpha, err)
                assert q1 == Fraction(1) - a1


def test_cp06_rational_pole_saturation_odd_and_bounded() -> None:
    b = Fraction(10)
    cap = Fraction(3, 2)
    assert rational_pole_integrator(b, cap, Fraction(0)) == Fraction(0)
    assert rational_pole_integrator(b, cap, cap) == b
    assert rational_pole_integrator(b, cap, -cap) == -b
    assert rational_pole_integrator(b, cap, cap + Fraction(5)) == b
    assert rational_pole_integrator(b, cap, -cap - Fraction(5)) == -b

    prev = -b
    for k in range(-30, 31):
        x = Fraction(k, 8)
        rx = rational_pole_integrator(b, cap, x)
        r_neg = rational_pole_integrator(b, cap, -x)
        assert r_neg == -rx
        assert -b <= rx <= b
        assert rx >= prev
        prev = rx


def test_prop2_error_integrator_all_admissible_envelopes() -> None:
    alpha = Fraction(1, 10)
    b = Fraction(6)
    c = Fraction(1)
    scores = [Fraction(((t * 17) % 23) - 11, 2) for t in range(100)]
    for h_fn in (h_const_one, h_const(b), h_log2_int, h_sqrt_int):
        traj = run_error_integrator(scores, alpha=alpha, b=b, c=c, h_fn=h_fn)
        assert traj.all_steps_within_bound is True
        assert traj.abs_avg_deviation <= traj.final_bound


def test_thm1_pid_arbitrary_bounded_scorecaster_immunity() -> None:
    alpha = Fraction(1, 10)
    b = Fraction(6)  # half_b = 3
    c = Fraction(1)
    scores = [Fraction(((t * 11) % 11) - 5, 2) for t in range(90)]
    for qhats in (
        ewma_scorecaster_sequence(scores, b=b, clamp=True),
        linear_trend_scorecaster_sequence(scores, b=b, clamp=True),
        [Fraction(-3) if t % 2 == 0 else Fraction(3) for t in range(90)],
        [linalg_clamped_scorecaster(b, [3, -2, 1], [t % 7, -(t % 5), 2], 4) for t in range(90)],
    ):
        traj = run_conformal_pid(scores, qhats, alpha=alpha, b=b, c=c, h_fn=h_log2_int)
        assert traj.all_steps_within_bound is True
        assert traj.abs_avg_deviation <= traj.final_bound


def test_prop3_online_crc_continuous_loss_bounds() -> None:
    alpha = Fraction(1, 4)
    b = Fraction(8)
    c = Fraction(1)

    def continuous_loss(t: int, q: Fraction) -> Fraction:
        if q >= b:
            return Fraction(0)
        if q <= -b:
            return Fraction(1)
        shift = Fraction((t % 9) - 4, 2)
        raw = clip_fraction((b - (q - shift)) / (Fraction(2) * b), Fraction(0), Fraction(1))
        return Fraction((raw.numerator * 100) // raw.denominator, 100)

    res = run_online_crc(continuous_loss, steps=100, alpha=alpha, b=b, c=c, h_fn=h_sqrt_int)
    assert res.all_steps_within_bound is True
    assert all(Fraction(0) <= loss <= Fraction(1) for loss in res.losses)
    assert res.abs_avg_deviation <= res.final_bound


def test_outward_ieee754_interval_gate_and_tan_integrator() -> None:
    # Well within bound -> CERTIFIED_WITHIN_BOUND
    ok_gate = verify_float64_envelope_gate([0.0, 1.0, 0.0, 0.0, 0.0], alpha_f64=0.2, c_f64=1.0, h_f64=2.0)
    assert ok_gate.verdict == GateVerdict.CERTIFIED_WITHIN_BOUND

    # Explicit breach -> CERTIFIED_BREACH
    breach_gate = verify_float64_envelope_gate([1.0] * 10, alpha_f64=0.1, c_f64=1.0, h_f64=2.0)
    assert breach_gate.verdict == GateVerdict.CERTIFIED_BREACH

    # Exact boundary straddle -> fail-closed UNRESOLVED_NUMERICAL
    # 20 steps of 0.1 accumulation with c*h + 1 = 2.0 exact boundary triggers outward interval straddle!
    boundary_gate = verify_float64_envelope_gate([0.0] * 20, alpha_f64=0.1, c_f64=1.0, h_f64=1.0)
    assert boundary_gate.verdict == GateVerdict.UNRESOLVED_NUMERICAL

    # Tan integrator outward saturation certificate
    lo, hi, cert = tan_integrator_interval(k_i=5.0, c_sat=0.5, t=50, x=20.0, b_bound=5.0)
    assert cert is True and math.isinf(lo) and lo > 0.0 and hi > 0.0

    lo_mid, hi_mid, cert_mid = tan_integrator_interval(k_i=5.0, c_sat=1.0, t=50, x=1.0, b_bound=5.0)
    assert lo_mid <= hi_mid and math.isfinite(lo_mid) and math.isfinite(hi_mid)
    assert cert_mid is False


def test_invalid_inputs_fail_closed() -> None:
    with pytest.raises(ValueError):
        rational_pole_integrator(Fraction(1), Fraction(0), Fraction(1))
    with pytest.raises(ValueError):
        run_quantile_tracker([Fraction(0)], alpha=Fraction(0), eta=Fraction(1, 10))
    with pytest.raises(ValueError):
        clip_fraction(Fraction(0), Fraction(2), Fraction(1))
