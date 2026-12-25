/-
  ConformalPidCert.Spec.OnlineRiskControl — Pillar 4 Tier-2 Model Specification
  Models Proposition 3 (`prop:integrator-rc`, `eq:integrator-error-rc`) online continuous-loss
  `L_t ∈ [0, 1]` Conformal Risk Control with endpoint saturation (`CP07`).
-/
import ConformalPidCert.Core
import ConformalPidCert.Spec.SecuritySpec
import ConformalPidCert.Spec.SaturatingIntegrator

namespace ConformalPidCert.Spec

open ConstellationCore
open ConstellationCore.RatQ
open ConformalPidCert.Core

/-- Online Conformal Risk Control trajectory `(q_t, E_t)` for continuous loss `L_t ∈ [0, 1]` (`Prop. 3`). -/
def crcTrajectory (r : Nat → RatQ → RatQ) (L : Nat → RatQ → RatQ) (alpha q0 : RatQ) :
    Nat → RatQ × RatQ
  | 0 => (q0, RatQ.zero)
  | t + 1 =>
    let st := crcTrajectory r L alpha q0 t
    let lt := L t st.1
    let eNext := RatQ.add st.2 (RatQ.sub lt alpha)
    (r (t + 1) eNext, eNext)

/-- Cumulative risk deviation `E_t = ∑_{i=0}^{t-1} (L_i(q_i) - α)` (`eq:integrator-error-rc`). -/
def crcCumErr (r : Nat → RatQ → RatQ) (L : Nat → RatQ → RatQ) (alpha q0 : RatQ) (t : Nat) : RatQ :=
  (crcTrajectory r L alpha q0 t).2

/-- Quantile projection `q_t` of online Conformal Risk Control. -/
def crcQuantile (r : Nat → RatQ → RatQ) (L : Nat → RatQ → RatQ) (alpha q0 : RatQ) (t : Nat) : RatQ :=
  (crcTrajectory r L alpha q0 t).1

/-- Binary miscoverage embedded as a `[0, 1]` loss `L_t(q) = 1{s_t > q}`. -/
def binaryMiscoverageLoss (s : Nat → RatQ) (t : Nat) (q : RatQ) : RatQ :=
  errVal (s t) q

end ConformalPidCert.Spec
