/-
  ConformalPidCert.Spec.QuantileAci — Pillar 1 Tier-2 Model Specification
  Models Proposition 1 Quantile Tracking (`eq:quantile-tracker`) and Section 2.1 exact
  Gibbs–Candes Adaptive Conformal Inference (ACI) algebraic isomorphism (`CP03`, `CP04`).
-/
import ConformalPidCert.Core
import ConformalPidCert.Spec.SecuritySpec
import ConformalPidCert.Spec.SaturatingIntegrator

namespace ConformalPidCert.Spec

open ConstellationCore
open ConstellationCore.RatQ
open ConformalPidCert.Core

/-- Single Quantile Tracker step `q_{t+1} = q_t + η·(err_t - α)` (`eq:quantile-tracker`). -/
def qtStep (q eta alpha err : RatQ) : RatQ :=
  RatQ.add q (RatQ.mul eta (RatQ.sub err alpha))

/-- Single Gibbs–Candes ACI step `α_{t+1} = α_t - η·(err_t - α)` (`Sec. 2.1`). -/
def aciStep (alphaT eta alpha err : RatQ) : RatQ :=
  RatQ.sub alphaT (RatQ.mul eta (RatQ.sub err alpha))

/-- Linear P-control integrator `r_t(x) = η·x` (`eq:quantile-tracker-integ`). -/
def qtLinearIntegrator (eta : RatQ) (_ : Nat) (x : RatQ) : RatQ :=
  RatQ.mul eta x

/-- Quantile Tracker state trajectory `(q_t, E_t)` starting from `q_0` (`eq:quantile-tracker`). -/
def qtTrajectory (q0 eta alpha : RatQ) (s : Nat → RatQ) : Nat → RatQ × RatQ
  | 0 => (q0, RatQ.zero)
  | t + 1 =>
    let st := qtTrajectory q0 eta alpha s t
    let errt := errVal (s t) st.1
    (qtStep st.1 eta alpha errt, RatQ.add st.2 (RatQ.sub errt alpha))

/-- Quantile sequence `q_t` driven by an arbitrary error sequence `errs`. -/
def qtFromErrs (q0 eta alpha : RatQ) (errs : Nat → RatQ) : Nat → RatQ
  | 0 => q0
  | t + 1 => qtStep (qtFromErrs q0 eta alpha errs t) eta alpha (errs t)

/-- ACI sequence `α_t` driven by an arbitrary error sequence `errs`. -/
def aciFromErrs (a0 eta alpha : RatQ) (errs : Nat → RatQ) : Nat → RatQ
  | 0 => a0
  | t + 1 => aciStep (aciFromErrs a0 eta alpha errs t) eta alpha (errs t)

/-- Pinball / quantile loss `ρ_τ(z)` (`eq:quantile-opt`). -/
def pinballLoss (tau z : RatQ) : RatQ :=
  if RatQ.bltRat RatQ.zero z then RatQ.mul tau z
  else RatQ.mul (RatQ.sub RatQ.one tau) (RatQ.neg z)

/-- Subgradient `∇ρ_{1-α}(s - q) = err - α` (`eq:quantile-tracker`). -/
def pinballSubgrad (alpha s q : RatQ) : RatQ :=
  RatQ.sub (errVal s q) alpha

end ConformalPidCert.Spec
