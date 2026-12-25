/-
  ConformalPidCert.Spec.ConformalPid — Pillar 3 Tier-2 Model Specification
  Models Theorem 1 full Conformal PID Control (`thm:main`, `Eq. 11`) with arbitrary bounded
  scorecasters `qhat_t ∈ [-b/2, b/2]`, `Eq. 3 -> Eq. 5 / Eq. 11` reparameterization, and
  `ConstellationCore.LinAlg`-backed clamped linear-filter scorecasters (`CP05`).
-/
import ConformalPidCert.Core
import ConformalPidCert.Spec.SecuritySpec
import ConformalPidCert.Spec.SaturatingIntegrator

namespace ConformalPidCert.Spec

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg
open ConformalPidCert.Core

/-- Full Conformal PID update `q_{t+1} = qhat_{t+1} + r_{t+1}(E_{t+1})` (`Eq. 11`). -/
def pidTrajectory (r : Nat → RatQ → RatQ) (s qhat : Nat → RatQ) (alpha : RatQ) :
    Nat → RatQ × RatQ
  | 0 => (qhat 0, RatQ.zero)
  | t + 1 =>
    let st := pidTrajectory r s qhat alpha t
    let errt := errVal (s t) st.1
    let eNext := RatQ.add st.2 (RatQ.sub errt alpha)
    (RatQ.add (qhat (t + 1)) (r (t + 1) eNext), eNext)

/-- Cumulative error projection of full Conformal PID (`Eq. 11`). -/
def pidCumErr (r : Nat → RatQ → RatQ) (s qhat : Nat → RatQ) (alpha : RatQ) (t : Nat) : RatQ :=
  (pidTrajectory r s qhat alpha t).2

/-- Quantile projection of full Conformal PID (`Eq. 11`). -/
def pidQuantile (r : Nat → RatQ → RatQ) (s qhat : Nat → RatQ) (alpha : RatQ) (t : Nat) : RatQ :=
  (pidTrajectory r s qhat alpha t).1

/-- Shifted score sequence `s'_t = s_t - qhat_t` (`Proof of Thm. 1`). -/
def shiftedScore (s qhat : Nat → RatQ) (t : Nat) : RatQ :=
  RatQ.sub (s t) (qhat t)

/-- `Eq. 3 -> Eq. 5 / Eq. 11` PID reparameterization `qhat_{t+1} = η·g_t + g'_t`. -/
def pidReparamQhat (eta gPrev gPrime : RatQ) : RatQ :=
  RatQ.add (RatQ.mul eta gPrev) gPrime

/-- Exact `Eq. 3` P+I+D update `q_{t+1} = η·g_t + r_t(E_t) + g'_t`. -/
def pidEq3Update (eta gPrev rVal gPrime : RatQ) : RatQ :=
  RatQ.add (RatQ.add (RatQ.mul eta gPrev) rVal) gPrime

/-- Bounded linear-filter scorecaster consuming `ConstellationCore.LinAlg.dotInt` clamped to `[-b/2, b/2]`. -/
def linAlgClampedScorecaster {n : Nat} (b : RatQ) (w x : Fin n → Int)
    (scale : Nat) (hs : 0 < scale) : RatQ :=
  pidClip (linAlgScaledDot w x scale hs) (RatQ.neg (halfRat b)) (halfRat b)

/-- Bounded rational-combination scorecaster consuming `ConstellationCore.LinAlg.sumFinRatQ`. -/
def linAlgSumScorecaster {n : Nat} (b : RatQ) (terms : Fin n → RatQ) : RatQ :=
  pidClip (ConstellationCore.LinAlg.sumFinRatQ terms) (RatQ.neg (halfRat b)) (halfRat b)

end ConformalPidCert.Spec
