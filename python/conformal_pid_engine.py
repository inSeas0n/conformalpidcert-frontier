#!/usr/bin/env python3
"""Stdlib-only exact-rational & outward IEEE-754 interval Conformal PID Control engine.

Grounded verbatim in Anastasios N. Angelopoulos, Emmanuel J. Candes & Ryan J. Tibshirani
(NeurIPS 2023, arXiv:2307.16895), "Conformal PID Control for Time Series Prediction".

Zero third-party runtime dependencies: all exact controllers run on `fractions.Fraction`
with zero floating-point rounding drift, paired with a fail-closed outward IEEE-754 interval
gate (`math.nextafter`) for empirical floating-point trajectories and `tan` integrator checks.
"""

from __future__ import annotations

import math
from collections.abc import Callable, Sequence
from dataclasses import dataclass
from enum import StrEnum
from fractions import Fraction


class GateVerdict(StrEnum):
    """Three-way fail-closed outward IEEE-754 verification verdict."""

    CERTIFIED_WITHIN_BOUND = "CERTIFIED_WITHIN_BOUND"
    CERTIFIED_BREACH = "CERTIFIED_BREACH"
    UNRESOLVED_NUMERICAL = "UNRESOLVED_NUMERICAL"


@dataclass(frozen=True)
class TrajectoryResult:
    """Exact rational trajectory receipt for P, PI, or PID conformal control."""

    quantiles: tuple[Fraction, ...]
    errors: tuple[Fraction, ...]
    cum_errors: tuple[Fraction, ...]  # length T+1: E_0 = 0, ..., E_T
    envelopes: tuple[Fraction, ...]  # length T+1: c*h(t) + 1
    avg_error: Fraction
    abs_avg_deviation: Fraction
    final_bound: Fraction
    all_steps_within_bound: bool
    avg_set_radius: Fraction


@dataclass(frozen=True)
class CrcTrajectoryResult:
    """Exact rational trajectory receipt for Prop. 3 online Conformal Risk Control."""

    quantiles: tuple[Fraction, ...]
    losses: tuple[Fraction, ...]
    cum_risk_devs: tuple[Fraction, ...]  # length T+1: E_0 = 0, ..., E_T
    envelopes: tuple[Fraction, ...]
    avg_risk: Fraction
    abs_avg_deviation: Fraction
    final_bound: Fraction
    all_steps_within_bound: bool


@dataclass(frozen=True)
class OutwardGateReceipt:
    """Outward IEEE-754 interval receipt for floating-point trajectory certification."""

    verdict: GateVerdict
    abs_err_lo: float
    abs_err_hi: float
    bound_lo: float
    bound_hi: float


# ---------------------------------------------------------------------------
# 1. Exact Rational Primitives & Admissible Growth Envelopes h(t)
# ---------------------------------------------------------------------------


def err_indicator(score: Fraction, quantile: Fraction) -> Fraction:
    """Exact miscoverage indicator err_t = 1{s_t > q_t} in {0, 1}."""
    return Fraction(0) if score <= quantile else Fraction(1)


def clip_fraction(x: Fraction, lo: Fraction, hi: Fraction) -> Fraction:
    """Exact rational clamping onto [lo, hi]."""
    if lo > hi:
        raise ValueError(f"Invalid clip interval: lo={lo} > hi={hi}")
    if x < lo:
        return lo
    if x > hi:
        return hi
    return x


def h_const(b: Fraction) -> Callable[[int], Fraction]:
    """Constant admissible growth envelope h(t) = b (Prop. 1 quantile tracker)."""
    if b < 0:
        raise ValueError("b must be nonnegative")
    return lambda _t: b


def h_log2_int(t: int) -> Fraction:
    """Exact integer-log admissible growth envelope h(t) = floor(log2(t + 1)) + 1."""
    if t < 0:
        raise ValueError("t must be nonnegative")
    return Fraction((t + 1).bit_length())


def h_sqrt_int(t: int) -> Fraction:
    """Exact integer-sqrt admissible growth envelope h(t) = floor(sqrt(t)) + 1."""
    if t < 0:
        raise ValueError("t must be nonnegative")
    return Fraction(math.isqrt(t) + 1)


def h_const_one(_t: int) -> Fraction:
    """Unit constant admissible envelope h(t) = 1."""
    return Fraction(1)


# ---------------------------------------------------------------------------
# 2. Pillar 1: Quantile Tracker (Prop. 1) & Gibbs-Candes ACI (Sec. 2.1)
# ---------------------------------------------------------------------------


def quantile_tracker_step(
    q_t: Fraction, eta: Fraction, alpha: Fraction, err_t: Fraction
) -> Fraction:
    """Single P-control update q_{t+1} = q_t + eta * (err_t - alpha)."""
    return q_t + eta * (err_t - alpha)


def aci_step(
    alpha_t: Fraction, eta: Fraction, alpha: Fraction, err_t: Fraction
) -> Fraction:
    """Single Gibbs-Candes ACI update alpha_{t+1} = alpha_t - eta * (err_t - alpha)."""
    return alpha_t - eta * (err_t - alpha)


def run_quantile_tracker(
    scores: Sequence[Fraction],
    alpha: Fraction,
    eta: Fraction,
    b_bound: Fraction | None = None,
    q0: Fraction = Fraction(0),
) -> tuple[TrajectoryResult, tuple[Fraction, ...], bool]:
    """Run exact P-control Quantile Tracker and check Sec. 2.1 ACI isomorphism q_t == 1 - alpha_t."""
    if not (Fraction(0) < alpha < Fraction(1)):
        raise ValueError("alpha must lie strictly in (0, 1)")
    if eta < 0:
        raise ValueError("eta must be nonnegative")
    t_len = len(scores)
    if t_len == 0:
        raise ValueError("scores must be non-empty")

    b_eff = b_bound if b_bound is not None else max((abs(s) for s in scores), default=Fraction(1))
    if b_eff <= 0:
        b_eff = Fraction(1)

    q_cur = q0
    a_cur = Fraction(1) - q0
    e_cur = Fraction(0)
    env_const = ((b_eff + eta) / eta) if eta > 0 else Fraction(10**9)

    qs: list[Fraction] = []
    alphas_aci: list[Fraction] = []
    errs: list[Fraction] = []
    cum_es: list[Fraction] = [Fraction(0)]
    envs: list[Fraction] = [env_const]
    iso_holds = True

    for s_t in scores:
        if q_cur != Fraction(1) - a_cur:
            iso_holds = False
        qs.append(q_cur)
        alphas_aci.append(a_cur)
        err_t = err_indicator(s_t, q_cur)
        errs.append(err_t)
        e_cur = e_cur + (err_t - alpha)
        cum_es.append(e_cur)
        envs.append(env_const)
        q_cur = quantile_tracker_step(q_cur, eta, alpha, err_t)
        a_cur = aci_step(a_cur, eta, alpha, err_t)

    if q_cur != Fraction(1) - a_cur:
        iso_holds = False

    avg_err = sum(errs, Fraction(0)) / Fraction(t_len)
    abs_dev = abs(e_cur) / Fraction(t_len)
    final_bound = env_const / Fraction(t_len)
    all_ok = all(abs(cum_es[k]) <= envs[k] for k in range(t_len + 1))
    avg_rad = sum((abs(q) for q in qs), Fraction(0)) / Fraction(t_len)
    traj = TrajectoryResult(
        quantiles=tuple(qs),
        errors=tuple(errs),
        cum_errors=tuple(cum_es),
        envelopes=tuple(envs),
        avg_error=avg_err,
        abs_avg_deviation=abs_dev,
        final_bound=final_bound,
        all_steps_within_bound=all_ok,
        avg_set_radius=avg_rad,
    )
    return traj, tuple(alphas_aci), iso_holds


# ---------------------------------------------------------------------------
# 3. Pillar 2: Exact Zero-Float Rational-Pole Saturating Integrator (Prop. 2, CP06)
# ---------------------------------------------------------------------------


def rational_pole_integrator(b: Fraction, cap: Fraction, x: Fraction) -> Fraction:
    """Exact zero-float rational-pole saturating integrator (CP06, Sec. 2.2):
        r(x) = b                   if x >= cap
        r(x) = -b                  if x <= -cap
        r(x) = b*x / (2*cap - |x|) otherwise
    Matches Lean `ConformalPidCert.Spec.rationalPoleIntegrator` bit-for-bit.
    """
    if cap <= 0:
        raise ValueError(f"Saturation cap must be strictly positive, got {cap}")
    if x >= cap:
        return b
    if x <= -cap:
        return -b
    return (b * x) / (Fraction(2) * cap - abs(x))


def run_error_integrator(
    scores: Sequence[Fraction],
    alpha: Fraction,
    b: Fraction,
    c: Fraction,
    h_fn: Callable[[int], Fraction] = h_log2_int,
    q0: Fraction = Fraction(0),
    under_saturated_cap: Fraction | None = None,
    clip_q_max: Fraction | None = None,
) -> TrajectoryResult:
    """Run exact PI / error-integration controller matching Lean `integratorTrajectory`."""
    if not (Fraction(0) < alpha < Fraction(1)):
        raise ValueError("alpha must lie strictly in (0, 1)")
    if b <= 0 or c <= 0:
        raise ValueError("b and c must be strictly positive")
    t_len = len(scores)
    if t_len == 0:
        raise ValueError("scores must be non-empty")

    q_cur = q0
    e_cur = Fraction(0)
    qs: list[Fraction] = []
    errs: list[Fraction] = []
    cum_es: list[Fraction] = [Fraction(0)]
    envs: list[Fraction] = [c * h_fn(0) + Fraction(1)]

    for idx, s_t in enumerate(scores):
        qs.append(q_cur)
        err_t = err_indicator(s_t, q_cur)
        errs.append(err_t)
        e_cur = e_cur + (err_t - alpha)
        cum_es.append(e_cur)
        h_next = h_fn(idx + 1)
        envs.append(c * h_next + Fraction(1))
        cap_next = c * h_next
        r_val = rational_pole_integrator(b, cap_next, e_cur)
        if under_saturated_cap is not None:
            r_val = clip_fraction(r_val, -under_saturated_cap, under_saturated_cap)
        if clip_q_max is not None and r_val > clip_q_max:
            r_val = clip_q_max
        q_cur = r_val

    avg_err = sum(errs, Fraction(0)) / Fraction(t_len)
    abs_dev = abs(e_cur) / Fraction(t_len)
    final_bound = envs[-1] / Fraction(t_len)
    all_ok = all(abs(cum_es[k]) <= envs[k] for k in range(t_len + 1))
    avg_rad = sum((abs(q) for q in qs), Fraction(0)) / Fraction(t_len)
    return TrajectoryResult(
        quantiles=tuple(qs),
        errors=tuple(errs),
        cum_errors=tuple(cum_es),
        envelopes=tuple(envs),
        avg_error=avg_err,
        abs_avg_deviation=abs_dev,
        final_bound=final_bound,
        all_steps_within_bound=all_ok,
        avg_set_radius=avg_rad,
    )


# ---------------------------------------------------------------------------
# 4. Pillar 3: Full Conformal PID Control (Thm. 1, Eq. 11) & Bounded Scorecasters
# ---------------------------------------------------------------------------


def linalg_clamped_scorecaster(
    b: Fraction, weights: Sequence[int], features: Sequence[int], scale: int
) -> Fraction:
    """Exact rational linear-filter scorecaster matching Lean `linAlgClampedScorecaster`."""
    if scale <= 0:
        raise ValueError("scale must be strictly positive")
    if len(weights) != len(features):
        raise ValueError("weights and features must have equal length")
    dot = sum(w * x for w, x in zip(weights, features, strict=True))
    half_b = b / Fraction(2)
    return clip_fraction(Fraction(dot, scale), -half_b, half_b)


def ewma_scorecaster_sequence(
    scores: Sequence[Fraction],
    b: Fraction,
    lam: Fraction = Fraction(3, 10),
    clamp: bool = True,
) -> list[Fraction]:
    """Causal EWMA scorecaster forecasting s_t from s_0..s_{t-1}, clamped onto [-b/2, b/2]."""
    half_b = b / Fraction(2)
    out: list[Fraction] = []
    ewma = Fraction(0)
    for idx, s_t in enumerate(scores):
        pred = Fraction(0) if idx == 0 else ewma
        if clamp:
            pred = clip_fraction(pred, -half_b, half_b)
        out.append(pred)
        ewma = s_t if idx == 0 else lam * s_t + (Fraction(1) - lam) * ewma
    return out


def linear_trend_scorecaster_sequence(
    scores: Sequence[Fraction], b: Fraction, clamp: bool = True
) -> list[Fraction]:
    """Causal 2-step linear trend predictor 2*s_{t-1} - s_{t-2}, clamped onto [-b/2, b/2]."""
    half_b = b / Fraction(2)
    out: list[Fraction] = []
    for idx in range(len(scores)):
        if idx == 0:
            pred = Fraction(0)
        elif idx == 1:
            pred = scores[0]
        else:
            pred = Fraction(2) * scores[idx - 1] - scores[idx - 2]
        if clamp:
            pred = clip_fraction(pred, -half_b, half_b)
        out.append(pred)
    return out


def conformal_pid_step(
    qhat_next: Fraction,
    e_next: Fraction,
    b: Fraction,
    cap_next: Fraction,
    clamp_qhat: bool = True,
    clip_q_max: Fraction | None = None,
) -> Fraction:
    """Single full Conformal PID step q_{t+1} = qhat_{t+1} + r_{t+1}(E_{t+1}) (Eq. 11)."""
    qh = clip_fraction(qhat_next, -b / Fraction(2), b / Fraction(2)) if clamp_qhat else qhat_next
    q_next = qh + rational_pole_integrator(b, cap_next, e_next)
    if clip_q_max is not None and q_next > clip_q_max:
        q_next = clip_q_max
    return q_next


def run_conformal_pid(
    scores: Sequence[Fraction],
    qhats: Sequence[Fraction],
    alpha: Fraction,
    b: Fraction,
    c: Fraction,
    h_fn: Callable[[int], Fraction] = h_log2_int,
    clamp_qhat: bool = True,
    clip_q_max: Fraction | None = None,
) -> TrajectoryResult:
    """Run full Conformal PID Control matching Lean `pidTrajectory` bit-for-bit."""
    if not (Fraction(0) < alpha < Fraction(1)):
        raise ValueError("alpha must lie strictly in (0, 1)")
    if b <= 0 or c <= 0:
        raise ValueError("b and c must be strictly positive")
    t_len = len(scores)
    if t_len == 0 or len(qhats) != t_len:
        raise ValueError("scores and qhats must be non-empty and of equal length")

    half_b = b / Fraction(2)
    q0_hat = clip_fraction(qhats[0], -half_b, half_b) if clamp_qhat else qhats[0]
    q_cur = min(q0_hat, clip_q_max) if clip_q_max is not None else q0_hat
    e_cur = Fraction(0)

    qs: list[Fraction] = []
    errs: list[Fraction] = []
    cum_es: list[Fraction] = [Fraction(0)]
    envs: list[Fraction] = [c * h_fn(0) + Fraction(1)]

    for idx, s_t in enumerate(scores):
        qs.append(q_cur)
        err_t = err_indicator(s_t, q_cur)
        errs.append(err_t)
        e_cur = e_cur + (err_t - alpha)
        cum_es.append(e_cur)
        h_next = h_fn(idx + 1)
        envs.append(c * h_next + Fraction(1))
        if idx + 1 < t_len:
            q_cur = conformal_pid_step(
                qhat_next=qhats[idx + 1],
                e_next=e_cur,
                b=b,
                cap_next=c * h_next,
                clamp_qhat=clamp_qhat,
                clip_q_max=clip_q_max,
            )

    avg_err = sum(errs, Fraction(0)) / Fraction(t_len)
    abs_dev = abs(e_cur) / Fraction(t_len)
    final_bound = envs[-1] / Fraction(t_len)
    all_ok = all(abs(cum_es[k]) <= envs[k] for k in range(t_len + 1))
    avg_rad = sum((abs(q) for q in qs), Fraction(0)) / Fraction(t_len)
    return TrajectoryResult(
        quantiles=tuple(qs),
        errors=tuple(errs),
        cum_errors=tuple(cum_es),
        envelopes=tuple(envs),
        avg_error=avg_err,
        abs_avg_deviation=abs_dev,
        final_bound=final_bound,
        all_steps_within_bound=all_ok,
        avg_set_radius=avg_rad,
    )


# ---------------------------------------------------------------------------
# 5. Pillar 4: Online Continuous-Loss Conformal Risk Control (Prop. 3)
# ---------------------------------------------------------------------------


def online_conformal_risk_step(
    e_prev: Fraction,
    loss_t: Fraction,
    alpha: Fraction,
    b: Fraction,
    cap_next: Fraction,
) -> tuple[Fraction, Fraction]:
    """Single Prop. 3 online CRC step returning (q_{t+1}, E_{t+1})."""
    e_next = e_prev + (loss_t - alpha)
    q_next = rational_pole_integrator(b, cap_next, e_next)
    return q_next, e_next


def run_online_crc(
    loss_fn: Callable[[int, Fraction], Fraction],
    steps: int,
    alpha: Fraction,
    b: Fraction,
    c: Fraction,
    h_fn: Callable[[int], Fraction] = h_log2_int,
    q0: Fraction = Fraction(0),
) -> CrcTrajectoryResult:
    """Run exact Prop. 3 online continuous-loss Conformal Risk Control matching Lean `crcTrajectory`."""
    if not (Fraction(0) < alpha < Fraction(1)):
        raise ValueError("alpha must lie strictly in (0, 1)")
    if b <= 0 or c <= 0 or steps <= 0:
        raise ValueError("b, c, and steps must be strictly positive")

    q_cur = q0
    e_cur = Fraction(0)
    qs: list[Fraction] = []
    losses: list[Fraction] = []
    cum_devs: list[Fraction] = [Fraction(0)]
    envs: list[Fraction] = [c * h_fn(0) + Fraction(1)]

    for t in range(steps):
        qs.append(q_cur)
        l_t = loss_fn(t, q_cur)
        losses.append(l_t)
        h_next = h_fn(t + 1)
        envs.append(c * h_next + Fraction(1))
        q_cur, e_cur = online_conformal_risk_step(
            e_prev=e_cur,
            loss_t=l_t,
            alpha=alpha,
            b=b,
            cap_next=c * h_next,
        )
        cum_devs.append(e_cur)

    avg_risk = sum(losses, Fraction(0)) / Fraction(steps)
    abs_dev = abs(e_cur) / Fraction(steps)
    final_bound = envs[-1] / Fraction(steps)
    all_ok = all(abs(cum_devs[k]) <= envs[k] for k in range(steps + 1))
    return CrcTrajectoryResult(
        quantiles=tuple(qs),
        losses=tuple(losses),
        cum_risk_devs=tuple(cum_devs),
        envelopes=tuple(envs),
        avg_risk=avg_risk,
        abs_avg_deviation=abs_dev,
        final_bound=final_bound,
        all_steps_within_bound=all_ok,
    )


# ---------------------------------------------------------------------------
# 6. Outward IEEE-754 Interval Gate (Directed Rounding via math.nextafter)
# ---------------------------------------------------------------------------


def _down(x: float) -> float:
    return math.nextafter(x, -math.inf) if math.isfinite(x) else x


def _up(x: float) -> float:
    return math.nextafter(x, math.inf) if math.isfinite(x) else x


def interval_add(a: tuple[float, float], b: tuple[float, float]) -> tuple[float, float]:
    """Outward-rounded IEEE-754 interval addition."""
    return (_down(a[0] + b[0]), _up(a[1] + b[1]))


def interval_mul(a: tuple[float, float], b: tuple[float, float]) -> tuple[float, float]:
    """Outward-rounded IEEE-754 interval multiplication."""
    prods = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return (_down(min(prods)), _up(max(prods)))


def tan_integrator_interval(
    k_i: float, c_sat: float, t: int, x: float, b_bound: float
) -> tuple[float, float, bool]:
    """Outward-rounded IEEE-754 bracket for the paper's tan integrator:
        r_t(x) = K_I * tan(x * log(t) / (t * C_sat))  (sign(x)*inf outside [-pi/2, pi/2]).
    Returns (lo, hi, saturation_certified) where saturation_certified is True iff the
    entire outward bracket is strictly certified >= b_bound (for x > 0) or <= -b_bound (for x < 0).
    Uses `half_pi_hi = _up(pi/2)` to certify asymptote saturation and `half_pi_lo = _down(pi/2)`
    as the fail-closed straddle guard.
    """
    if k_i <= 0.0 or c_sat <= 0.0 or t < 2:
        raise ValueError("Require k_i > 0, c_sat > 0, t >= 2 for tan integrator")
    log_t_lo, log_t_hi = _down(math.log(t)), _up(math.log(t))
    denom_lo, denom_hi = interval_mul((float(t), float(t)), (c_sat, c_sat))
    if denom_lo <= 0.0:
        return (-math.inf, math.inf, False)
    num_lo, num_hi = interval_mul((x, x), (log_t_lo, log_t_hi))
    arg_lo = _down(num_lo / denom_hi) if num_lo >= 0 else _down(num_lo / denom_lo)
    arg_hi = _up(num_hi / denom_lo) if num_hi >= 0 else _up(num_hi / denom_hi)
    half_pi_lo = _down(math.pi / 2.0)
    half_pi_hi = _up(math.pi / 2.0)

    if arg_lo >= half_pi_hi:
        return (math.inf, math.inf, True)
    if arg_hi <= -half_pi_hi:
        return (-math.inf, -math.inf, True)
    if arg_hi >= half_pi_lo or arg_lo <= -half_pi_lo:
        # Straddles asymptote -> fail-closed unbounded interval
        return (-math.inf, math.inf, False)

    t_lo = _down(math.tan(arg_lo))
    t_hi = _up(math.tan(arg_hi))
    out_lo, out_hi = interval_mul((k_i, k_i), (t_lo, t_hi))
    cert = (out_lo >= b_bound) if x >= 0.0 else (out_hi <= -b_bound)
    return (out_lo, out_hi, cert)


def verify_float64_envelope_gate(
    errs_f64: Sequence[float], alpha_f64: float, c_f64: float, h_f64: float
) -> OutwardGateReceipt:
    """Fail-closed outward IEEE-754 interval verifier for `|sum(err_i - alpha)| <= c*h(T) + 1`.

    Accumulates `sum(err_i - alpha)` with directed outward rounding at every step so floating-point
    rounding drift can never produce a false-positive `CERTIFIED_WITHIN_BOUND` mirage.
    """
    acc = (0.0, 0.0)
    alpha_iv = (alpha_f64, alpha_f64)
    for err in errs_f64:
        step_lo = _down(err - alpha_iv[1])
        step_hi = _up(err - alpha_iv[0])
        acc = interval_add(acc, (step_lo, step_hi))

    if acc[0] >= 0.0:
        abs_lo, abs_hi = acc[0], acc[1]
    elif acc[1] <= 0.0:
        abs_lo, abs_hi = -acc[1], -acc[0]
    else:
        abs_lo, abs_hi = 0.0, max(-acc[0], acc[1])

    ch_iv = interval_mul((c_f64, c_f64), (h_f64, h_f64))
    bound_lo, bound_hi = interval_add(ch_iv, (1.0, 1.0))

    if abs_hi <= bound_lo:
        verdict = GateVerdict.CERTIFIED_WITHIN_BOUND
    elif abs_lo > bound_hi:
        verdict = GateVerdict.CERTIFIED_BREACH
    else:
        verdict = GateVerdict.UNRESOLVED_NUMERICAL

    return OutwardGateReceipt(
        verdict=verdict,
        abs_err_lo=abs_lo,
        abs_err_hi=abs_hi,
        bound_lo=bound_lo,
        bound_hi=bound_hi,
    )
