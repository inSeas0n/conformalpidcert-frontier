/-
  ConformalPidCert.Spec.SaturatingIntegrator — Pillar 2 Tier-2 Model Specification
  Models Proposition 2 (`eq:integrator`, `eq:saturation`, `eq:integrator-error`) and the
  exact zero-float rational-pole saturating integrator (`CP01`, `CP02`, `CP06`).
-/
import ConformalPidCert.Core
import ConformalPidCert.Spec.SecuritySpec

namespace ConformalPidCert.Spec

open ConstellationCore
open ConstellationCore.RatQ
open ConformalPidCert.Core

/-- Constant admissible growth envelope `h(t) = b` (used by Prop. 1 quantile tracker). -/
def hConst (b : RatQ) (_ : Nat) : RatQ := b

/-- Integer-log admissible growth envelope `h(t) = floor(log2(t + 1)) + 1`. -/
def hLog2Int (t : Nat) : RatQ :=
  RatQ.ofInt ((Nat.log2 (t + 1) + 1 : Nat) : Int)

/-- Constructive zero-axiom integer square root step (`floor(sqrt(n))`). -/
def isqrtAux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n =>
    let r := isqrtAux fuel n
    if (r + 1) * (r + 1) ≤ n then r + 1 else r

/-- Constructive exact `floor(sqrt(n))` with zero `Classical.choice` or `Quot.sound`. -/
def isqrtNat (n : Nat) : Nat := isqrtAux n n

/-- Integer-sqrt admissible growth envelope `h(t) = floor(sqrt(t)) + 1`. -/
def hSqrtInt (t : Nat) : RatQ :=
  RatQ.ofInt ((isqrtNat t + 1 : Nat) : Int)

/-- Strict lower-saturation variant enabling closed-interval `s_t ∈ [-b, b]` trajectories. -/
def StrictSaturationSpec (r : Nat → RatQ → RatQ) (b c : RatQ) (h : Nat → RatQ) : Prop :=
  (∀ (t : Nat) (x : RatQ), RatQ.lt (RatQ.mul c (h t)) x → RatQ.le b (r t x)) ∧
  (∀ (t : Nat) (x : RatQ), RatQ.lt x (RatQ.neg (RatQ.mul c (h t))) → RatQ.lt (r t x) (RatQ.neg b))

/-- Exact error-integration trajectory `(q_t, E_t)` for `q_{t+1} = r_{t+1}(E_{t+1})` (`eq:integrator`). -/
def integratorTrajectory (r : Nat → RatQ → RatQ) (s : Nat → RatQ) (alpha q0 : RatQ) :
    Nat → RatQ × RatQ
  | 0 => (q0, RatQ.zero)
  | t + 1 =>
    let st := integratorTrajectory r s alpha q0 t
    let errt := errVal (s t) st.1
    let eNext := RatQ.add st.2 (RatQ.sub errt alpha)
    (r (t + 1) eNext, eNext)

/-- Cumulative error projection `E_t = ∑_{i=0}^{t-1} (err_i - α)` of `integratorTrajectory`. -/
def integratorCumErr (r : Nat → RatQ → RatQ) (s : Nat → RatQ) (alpha q0 : RatQ) (t : Nat) : RatQ :=
  (integratorTrajectory r s alpha q0 t).2

/-- Quantile projection `q_t` of `integratorTrajectory`. -/
def integratorQuantile (r : Nat → RatQ → RatQ) (s : Nat → RatQ) (alpha q0 : RatQ) (t : Nat) : RatQ :=
  (integratorTrajectory r s alpha q0 t).1

/-- Denominator `2·cap - |x|` of the zero-float rational-pole saturating integrator (`CP06`). -/
def rationalPoleDenom (cap x : RatQ) : RatQ :=
  RatQ.sub (RatQ.add cap cap) (RatQ.abs x)

/-- Constructive positivity of `2·cap - |x|` whenever `cap > 0` and `-cap < x < cap`. -/
theorem rationalPoleDenom_pos {cap x : RatQ}
    (hcap : RatQ.lt RatQ.zero cap)
    (hhi : ¬ RatQ.le cap x)
    (hlo : ¬ RatQ.le x (RatQ.neg cap)) :
    RatQ.lt RatQ.zero (rationalPoleDenom cap x) := by
  have hxlt : RatQ.lt x cap := by
    cases rat_le_or_lt cap x with
    | inl h => exact False.elim (hhi h)
    | inr h => exact h
  have hnegxlt : RatQ.lt (RatQ.neg cap) x := by
    cases rat_le_or_lt x (RatQ.neg cap) with
    | inl h => exact False.elim (hlo h)
    | inr h => exact h
  have habslt : RatQ.lt (RatQ.abs x) cap := rat_abs_lt_of_bounds hnegxlt hxlt
  have h1 : RatQ.lt cap (RatQ.add cap cap) := RatQ.lt_add_of_pos_right cap cap hcap
  have h2 : RatQ.lt (RatQ.abs x) (RatQ.add cap cap) := rat_lt_trans habslt h1
  have h3 := rat_add_lt_add_right (RatQ.neg (RatQ.abs x)) h2
  exact rat_lt_of_eqv_left (RatQ.eqv_symm (rat_add_neg_self (RatQ.abs x))) h3

/-- Exact zero-float rational-pole saturating integrator (`CP06`, `Sec. 2.2`):
    `r(x) = b` if `x ≥ cap`, `-b` if `x ≤ -cap`, else `b·x / (2·cap - |x|)`. -/
def rationalPoleIntegrator (b cap x : RatQ) (hcap : RatQ.lt RatQ.zero cap) : RatQ :=
  if hhi : RatQ.le cap x then b
  else if hlo : RatQ.le x (RatQ.neg cap) then RatQ.neg b
  else RatQ.divPos (RatQ.mul b x) (rationalPoleDenom cap x) (rationalPoleDenom_pos hcap hhi hlo)

/-- Time-indexed rational-pole integrator `r_t(x)` with cap `c·h(t)`. -/
def rationalPoleFn (b c : RatQ) (h : Nat → RatQ)
    (hcap : ∀ t, RatQ.lt RatQ.zero (RatQ.mul c (h t))) (t : Nat) (x : RatQ) : RatQ :=
  rationalPoleIntegrator b (RatQ.mul c (h t)) x (hcap t)

end ConformalPidCert.Spec
