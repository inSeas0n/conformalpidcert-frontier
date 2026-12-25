/-
  ConformalPidCert.Spec.SecuritySpec — Tier-1 Normative Declarative Specification
  Imports ONLY vendored `Vendor.ConstellationCoreSingle` (zero Tier-2 project imports).
  Pure `Prop` declarations with zero `ite` branches inside `Prop` and zero orphaned specs.
  Grounded verbatim in Angelopoulos, Candes & Tibshirani (NeurIPS 2023, arXiv:2307.16895).
-/
import Vendor.ConstellationCoreSingle

namespace ConformalPidCert.Spec

open ConstellationCore

/-- Closed bounded score/scorecaster interval `x ∈ [-b, b]`. -/
def BoundedClosedSpec (b x : RatQ) : Prop :=
  RatQ.le (RatQ.neg b) x ∧ RatQ.le x b

/-- Half-open bounded score interval `x ∈ (-b, b]` (exact CP02 lower-saturation domain). -/
def BoundedHalfOpenSpec (b x : RatQ) : Prop :=
  RatQ.lt (RatQ.neg b) x ∧ RatQ.le x b

/-- Admissible monotone nonnegative growth envelope `h : Nat → RatQ` (`Sec. 2.2`). -/
def AdmissibleGrowthSpec (h : Nat → RatQ) : Prop :=
  (∀ t : Nat, RatQ.le RatQ.zero (h t)) ∧
  (∀ t : Nat, RatQ.le (h t) (h (t + 1)))

/-- Constructive sublinearity `h(T) / T → 0` (`Sec. 2.2`, `eq:long-run-coverage`):
    for every `eps > 0`, there exists `N ≥ 1` such that `h(T) ≤ eps · T` for all `T ≥ N`. -/
def SublinearGrowthSpec (h : Nat → RatQ) : Prop :=
  ∀ eps : RatQ, RatQ.lt RatQ.zero eps →
    ∃ N : Nat, 1 ≤ N ∧ ∀ T : Nat, N ≤ T → RatQ.le (h T) (RatQ.mul eps (RatQ.ofInt (T : Int)))

/-- Nonlinear saturation condition `eq:saturation` (`Sec. 2.2`):
    `x ≥ c·h(t) ⇒ r_t(x) ≥ b` and `x ≤ -c·h(t) ⇒ r_t(x) ≤ -b`. -/
def SaturationSpec (r : Nat → RatQ → RatQ) (b c : RatQ) (h : Nat → RatQ) : Prop :=
  (∀ (t : Nat) (x : RatQ), RatQ.le (RatQ.mul c (h t)) x → RatQ.le b (r t x)) ∧
  (∀ (t : Nat) (x : RatQ), RatQ.le x (RatQ.neg (RatQ.mul c (h t))) → RatQ.le (r t x) (RatQ.neg b))

/-- Two-sided cumulative error bound `|E_T| ≤ c·h(T) + 1` (`Prop. 2`, `Thm. 1`, `Prop. 3`). -/
def CumulativeErrorBoundSpec (e : Nat → RatQ) (c : RatQ) (h : Nat → RatQ) : Prop :=
  ∀ t : Nat, RatQ.le (RatQ.abs (e t)) (RatQ.add (RatQ.mul c (h t)) RatQ.one)

/-- Long-run average error rate `|E_T / T| ≤ (c·h(T) + 1) / T` for all `T ≥ 1` (`eq:integrator-error`). -/
def AvgErrorRateSpec (e : Nat → RatQ) (c : RatQ) (h : Nat → RatQ) : Prop :=
  ∀ (T : Nat) (hT : RatQ.lt RatQ.zero (RatQ.ofInt (T : Int))),
    RatQ.le
      (RatQ.abs (RatQ.divPos (e T) (RatQ.ofInt (T : Int)) hT))
      (RatQ.divPos (RatQ.add (RatQ.mul c (h T)) RatQ.one) (RatQ.ofInt (T : Int)) hT)

/-- Exact Gibbs–Candes ACI algebraic isomorphism `q_t = 1 - alpha_t` (`Sec. 2.1`, `CP04`). -/
def AciIsomorphismSpec (qSeq aSeq : Nat → RatQ) : Prop :=
  ∀ t : Nat, RatQ.eqv (qSeq t) (RatQ.sub RatQ.one (aSeq t))

/-- Scorecaster shift invariance (`Thm. 1`, `Eq. 11`, `CP05`):
    shifted residual `s - qhat ∈ [-b, b]` and exact event equivalence `s ≤ q ↔ s - qhat ≤ q - qhat`. -/
def ScorecasterShiftEquivSpec (b s qhat q : RatQ) : Prop :=
  BoundedClosedSpec b (RatQ.sub s qhat) ∧
  (RatQ.le s q ↔ RatQ.le (RatQ.sub s qhat) (RatQ.sub q qhat))

/-- Continuous `[0, 1]` online Conformal Risk Control loss with endpoint saturation (`Prop. 3`, `CP07`). -/
def OnlineRiskEndpointSpec (L : Nat → RatQ → RatQ) (b : RatQ) : Prop :=
  (∀ t q, RatQ.le RatQ.zero (L t q) ∧ RatQ.le (L t q) RatQ.one) ∧
  (∀ t q, RatQ.le b q → RatQ.eqv (L t q) RatQ.zero) ∧
  (∀ t q, RatQ.le q (RatQ.neg b) → RatQ.eqv (L t q) RatQ.one)

/-- Anti-Goodhart Dual-TCB dominance (`CP10`): ex-vendor Tier-1 ≤ 5% strictly implies inclusive ≤ 5%. -/
def AntiGoodhartDualTcbSpec (tier1 owned vendor : Nat) : Prop :=
  tier1 * 100 ≤ 5 * owned → tier1 * 100 ≤ 5 * (owned + vendor)

end ConformalPidCert.Spec
