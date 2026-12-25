/-
  ConformalPidCert.Proofs.QuantileAci — Pillar 1 Proofs
  Certifies Proposition 1 Quantile Tracking (`prop:quantile-tracker`, `CP03`:
  `|E_T|/T ≤ (b + η)/(η·T)` via exact unraveling + Pillar 2 saturation) and Section 2.1
  Gibbs–Candes ACI exact algebraic isomorphism (`CP04`: `q_t = 1 - α_t`).
  Pure-Init Lean 4.37.0: axioms strictly <= {propext}, 0 Mathlib, 0 sorry, 0 native_decide.
-/
import ConformalPidCert.Spec.QuantileAci
import ConformalPidCert.Proofs.SaturatingIntegrator

namespace ConformalPidCert.Proofs

open ConstellationCore
open ConstellationCore.RatQ
open ConformalPidCert.Core
open ConformalPidCert.Spec

/-! ### 1. Exact Unraveling & `CP03`: Linear Saturation of `r_t(x) = η·x` -/

/-- Unraveling Lemma (`eq:quantile-tracker-integ`): `q_t ≈ q_0 + η · E_t`. -/
theorem qt_unravel_eqv (q0 eta alpha : RatQ) (s : Nat → RatQ) :
    ∀ t : Nat,
      RatQ.eqv (qtTrajectory q0 eta alpha s t).1
               (RatQ.add q0 (RatQ.mul eta (qtTrajectory q0 eta alpha s t).2))
  | 0 => by
    unfold qtTrajectory
    dsimp only
    exact RatQ.eqv_symm
      (RatQ.eqv_trans (rat_add_congr (RatQ.eqv_refl q0) (rat_mul_zero eta)) (rat_add_zero q0))
  | t + 1 => by
    unfold qtTrajectory qtStep
    dsimp only
    have ih := qt_unravel_eqv q0 eta alpha s t
    let qt := (qtTrajectory q0 eta alpha s t).1
    let et := (qtTrajectory q0 eta alpha s t).2
    let gt := RatQ.sub (errVal (s t) qt) alpha
    have h1 := rat_add_congr ih (RatQ.eqv_refl (RatQ.mul eta gt))
    have h2 := rat_add_assoc q0 (RatQ.mul eta et) (RatQ.mul eta gt)
    have h3 := rat_add_congr (RatQ.eqv_refl q0) (RatQ.eqv_symm (rat_mul_add eta et gt))
    exact RatQ.eqv_trans h1 (RatQ.eqv_trans h2 h3)

/-- Starting at `q_0 = 0`, Quantile Tracking produces the exact same trajectory as
    linear error integration `r_t(x) = η·x`. -/
theorem qt_zero_init_equiv_integrator (eta alpha : RatQ) (s : Nat → RatQ) :
    ∀ t : Nat,
      RatQ.eqv (qtTrajectory RatQ.zero eta alpha s t).1
               (integratorTrajectory (qtLinearIntegrator eta) s alpha RatQ.zero t).1 ∧
      (qtTrajectory RatQ.zero eta alpha s t).2 =
      (integratorTrajectory (qtLinearIntegrator eta) s alpha RatQ.zero t).2
  | 0 => ⟨RatQ.eqv_refl RatQ.zero, rfl⟩
  | t + 1 => by
    have ⟨ihq, ihe⟩ := qt_zero_init_equiv_integrator eta alpha s t
    have herr : errVal (s t) (qtTrajectory RatQ.zero eta alpha s t).1 =
                errVal (s t) (integratorTrajectory (qtLinearIntegrator eta) s alpha RatQ.zero t).1 :=
      errVal_eqv_congr (RatQ.eqv_refl (s t)) ihq
    have heNext : (qtTrajectory RatQ.zero eta alpha s (t + 1)).2 =
                  (integratorTrajectory (qtLinearIntegrator eta) s alpha RatQ.zero (t + 1)).2 := by
      unfold qtTrajectory integratorTrajectory
      dsimp only
      rw [ihe, herr]
    have hqNext : RatQ.eqv (qtTrajectory RatQ.zero eta alpha s (t + 1)).1
                           (integratorTrajectory (qtLinearIntegrator eta) s alpha RatQ.zero (t + 1)).1 := by
      have hunr := qt_unravel_eqv RatQ.zero eta alpha s (t + 1)
      have h0 := rat_zero_add (RatQ.mul eta (qtTrajectory RatQ.zero eta alpha s (t + 1)).2)
      have h1 := RatQ.eqv_trans hunr h0
      rw [heNext] at h1
      exact h1
    exact ⟨hqNext, heNext⟩

/-- `CP03` (Linear P-Control Strict Saturation): `r_t(x) = η·x` satisfies `StrictSaturationSpec`
    with `c = 1/η` and constant `h(t) = b`. -/
theorem cp03_qt_linear_strict_saturation (eta b : RatQ) (heta : RatQ.lt RatQ.zero eta) :
    StrictSaturationSpec (qtLinearIntegrator eta) b (RatQ.divPos RatQ.one eta heta) (hConst b) := by
  have hcancel : RatQ.eqv (RatQ.mul eta (RatQ.mul (RatQ.divPos RatQ.one eta heta) b)) b := by
    have h1 := RatQ.eqv_symm (rat_mul_assoc eta (RatQ.divPos RatQ.one eta heta) b)
    have h2 := rat_mul_congr
      (RatQ.eqv_trans (RatQ.mul_comm_eqv eta _) (rat_mul_divPos_cancel RatQ.one eta heta))
      (RatQ.eqv_refl b)
    exact RatQ.eqv_trans h1 (RatQ.eqv_trans h2 (rat_one_mul b))
  constructor
  · intro _ x hgt
    unfold qtLinearIntegrator hConst at *
    have hmul := rat_mul_lt_mul_of_pos_left hgt heta
    exact rat_le_of_lt (rat_lt_of_eqv_left (RatQ.eqv_symm hcancel) hmul)
  · intro _ x hlt
    unfold qtLinearIntegrator hConst at *
    have hmul := rat_mul_lt_mul_of_pos_left hlt heta
    have hnegCancel : RatQ.eqv (RatQ.mul eta (RatQ.neg (RatQ.mul (RatQ.divPos RatQ.one eta heta) b)))
                               (RatQ.neg b) :=
      RatQ.eqv_trans (rat_mul_neg eta _) (rat_neg_congr hcancel)
    exact rat_lt_of_eqv_right hmul hnegCancel

/-- `CP03` (Non-strict `SaturationSpec` for `r_t(x) = η·x`). -/
theorem cp03_qt_linear_saturation (eta b : RatQ) (heta : RatQ.lt RatQ.zero eta) :
    SaturationSpec (qtLinearIntegrator eta) b (RatQ.divPos RatQ.one eta heta) (hConst b) := by
  have hcancel : RatQ.eqv (RatQ.mul eta (RatQ.mul (RatQ.divPos RatQ.one eta heta) b)) b := by
    have h1 := RatQ.eqv_symm (rat_mul_assoc eta (RatQ.divPos RatQ.one eta heta) b)
    have h2 := rat_mul_congr
      (RatQ.eqv_trans (RatQ.mul_comm_eqv eta _) (rat_mul_divPos_cancel RatQ.one eta heta))
      (RatQ.eqv_refl b)
    exact RatQ.eqv_trans h1 (RatQ.eqv_trans h2 (rat_one_mul b))
  constructor
  · intro _ x hge
    unfold qtLinearIntegrator hConst at *
    have hmul := RatQ.mul_le_mul_of_nonneg_left hge (rat_le_of_lt heta)
    exact rat_le_of_eqv_left (RatQ.eqv_symm hcancel) hmul
  · intro _ x hle
    unfold qtLinearIntegrator hConst at *
    have hmul := RatQ.mul_le_mul_of_nonneg_left hle (rat_le_of_lt heta)
    have hnegCancel : RatQ.eqv (RatQ.mul eta (RatQ.neg (RatQ.mul (RatQ.divPos RatQ.one eta heta) b)))
                               (RatQ.neg b) :=
      RatQ.eqv_trans (rat_mul_neg eta _) (rat_neg_congr hcancel)
    exact rat_le_of_eqv_right hmul hnegCancel

/-! ### 2. **Proposition 1** (`prop:quantile-tracker`): `|E_T / T| ≤ (b + η) / (η · T)` -/

theorem prop1_rhs_algebraic_eqv (b eta : RatQ) (heta : RatQ.lt RatQ.zero eta) :
    RatQ.eqv
      (RatQ.add (RatQ.mul (RatQ.divPos RatQ.one eta heta) b) RatQ.one)
      (RatQ.divPos (RatQ.add b eta) eta heta) := by
  let invEta := RatQ.divPos RatQ.one eta heta
  have hmul : RatQ.eqv (RatQ.mul (RatQ.add (RatQ.mul invEta b) RatQ.one) eta) (RatQ.add b eta) := by
    have h1 := rat_add_mul (RatQ.mul invEta b) RatQ.one eta
    have hleft : RatQ.eqv (RatQ.mul (RatQ.mul invEta b) eta) b := by
      have ha := rat_mul_assoc invEta b eta
      have hb := rat_mul_congr (RatQ.eqv_refl invEta) (RatQ.mul_comm_eqv b eta)
      have hc := RatQ.eqv_symm (rat_mul_assoc invEta eta b)
      have hd := rat_mul_congr (rat_mul_divPos_cancel RatQ.one eta heta) (RatQ.eqv_refl b)
      exact RatQ.eqv_trans ha (RatQ.eqv_trans hb (RatQ.eqv_trans hc (RatQ.eqv_trans hd (rat_one_mul b))))
    exact RatQ.eqv_trans h1 (rat_add_congr hleft (rat_one_mul eta))
  apply RatQ.le_antisymm_eqv
  · rw [rat_le_divPos_iff]
    exact RatQ.le_of_eqv hmul
  · rw [rat_divPos_le_iff]
    exact RatQ.le_of_eqv (RatQ.eqv_symm hmul)

/-- **Proposition 1 (Cumulative Form)**: `|E_T| ≤ (b + η) / η` for all `s_t ∈ [-b, b]`. -/
theorem prop1_quantile_tracker_cum_bound
    (s : Nat → RatQ) (alpha b eta : RatQ)
    (hAlphaPos : RatQ.lt RatQ.zero alpha)
    (hAlphaLt1 : RatQ.lt alpha RatQ.one)
    (hb : RatQ.le RatQ.zero b)
    (heta : RatQ.lt RatQ.zero eta)
    (hs : ∀ t, BoundedClosedSpec b (s t)) :
    ∀ T : Nat,
      RatQ.le (RatQ.abs (qtTrajectory RatQ.zero eta alpha s T).2)
              (RatQ.divPos (RatQ.add b eta) eta heta) := by
  intro T
  have hcPos : RatQ.le RatQ.zero (RatQ.divPos RatQ.one eta heta) :=
    rat_divPos_nonneg (by decide) heta
  have hbound := prop2_strict_integrator_cum_bound
    (qtLinearIntegrator eta) s (hConst b) alpha b
    (RatQ.divPos RatQ.one eta heta) RatQ.zero
    hAlphaPos hAlphaLt1 hcPos (hConst_admissible hb)
    (cp03_qt_linear_strict_saturation eta b heta) hs T
  have heq := (qt_zero_init_equiv_integrator eta alpha s T).2
  unfold integratorCumErr at hbound
  rw [heq]
  exact rat_le_of_eqv_right hbound (prop1_rhs_algebraic_eqv b eta heta)

/-- **Proposition 1 (Exact Long-Run Coverage Rate, `prop:quantile-tracker`)**:
    `|(1/T) ∑_{t=1}^T (err_t - α)| ≤ (b + η) / (η · T)` for all `T ≥ 1`, `η > 0`, `s_t ∈ [-b, b]`. -/
theorem prop1_quantile_tracker_avg_bound
    (s : Nat → RatQ) (alpha b eta : RatQ)
    (hAlphaPos : RatQ.lt RatQ.zero alpha)
    (hAlphaLt1 : RatQ.lt alpha RatQ.one)
    (hb : RatQ.le RatQ.zero b)
    (heta : RatQ.lt RatQ.zero eta)
    (hs : ∀ t, BoundedClosedSpec b (s t)) :
    ∀ (T : Nat) (hT : RatQ.lt RatQ.zero (RatQ.ofInt (T : Int))),
      RatQ.le
        (RatQ.abs (RatQ.divPos (qtTrajectory RatQ.zero eta alpha s T).2 (RatQ.ofInt (T : Int)) hT))
        (RatQ.divPos (RatQ.add b eta) (RatQ.mul eta (RatQ.ofInt (T : Int))) (rat_mul_pos heta hT)) := by
  intro T hT
  have hcum := prop1_quantile_tracker_cum_bound s alpha b eta hAlphaPos hAlphaLt1 hb heta hs T
  have hdiv := rat_divPos_le_divPos hT hcum
  have h1 := rat_le_of_eqv_left (rat_divPos_abs _ _ hT) hdiv
  -- Show (b + eta)/eta / T ≈ (b + eta) / (eta * T)
  let qT := RatQ.ofInt (T : Int)
  let lhsDiv := RatQ.divPos (RatQ.divPos (RatQ.add b eta) eta heta) qT hT
  have hT_eqv : RatQ.eqv
      lhsDiv
      (RatQ.divPos (RatQ.add b eta) (RatQ.mul eta qT) (rat_mul_pos heta hT)) := by
    have hmul : RatQ.eqv (RatQ.mul lhsDiv (RatQ.mul eta qT)) (RatQ.add b eta) := by
      have ha := rat_mul_congr (RatQ.eqv_refl lhsDiv) (RatQ.mul_comm_eqv eta qT)
      have hb1 := RatQ.eqv_symm (rat_mul_assoc lhsDiv qT eta)
      have hc1 := rat_mul_congr (rat_mul_divPos_cancel (RatQ.divPos (RatQ.add b eta) eta heta) qT hT) (RatQ.eqv_refl eta)
      have hd1 := rat_mul_divPos_cancel (RatQ.add b eta) eta heta
      exact RatQ.eqv_trans ha (RatQ.eqv_trans hb1 (RatQ.eqv_trans hc1 hd1))
    apply RatQ.le_antisymm_eqv
    · rw [rat_le_divPos_iff]
      exact RatQ.le_of_eqv hmul
    · rw [rat_divPos_le_iff]
      exact RatQ.le_of_eqv (RatQ.eqv_symm hmul)
  exact rat_le_of_eqv_right h1 hT_eqv

/-! ### 3. `CP04` (`Sec. 2.1`): Exact Gibbs–Candes ACI Algebraic Isomorphism -/

/-- Single-step exact algebraic isomorphism: `q_t = 1 - α_t ⇒ q_{t+1} = 1 - α_{t+1}`. -/
theorem cp04_aci_step_isomorphism (q a eta alpha err : RatQ)
    (h : RatQ.eqv q (RatQ.sub RatQ.one a)) :
    RatQ.eqv (qtStep q eta alpha err) (RatQ.sub RatQ.one (aciStep a eta alpha err)) := by
  unfold qtStep aciStep
  let d := RatQ.mul eta (RatQ.sub err alpha)
  have h1 := rat_add_congr h (RatQ.eqv_refl d)
  have hnegSub : RatQ.eqv (RatQ.neg (RatQ.sub a d)) (RatQ.add (RatQ.neg a) d) := by
    have hn := rat_neg_add a (RatQ.neg d)
    rw [rat_neg_neg] at hn
    exact hn
  have h2 := RatQ.eqv_trans (rat_add_assoc RatQ.one (RatQ.neg a) d)
    (rat_add_congr (RatQ.eqv_refl RatQ.one) (RatQ.eqv_symm hnegSub))
  exact RatQ.eqv_trans h1 h2

/-- Multi-step trajectory induction (`Sec. 2.1`): `q_t = 1 - α_t` for every `t : Nat`. -/
theorem cp04_aci_trajectory_isomorphism (q0 a0 eta alpha : RatQ) (errs : Nat → RatQ)
    (h0 : RatQ.eqv q0 (RatQ.sub RatQ.one a0)) :
    AciIsomorphismSpec (qtFromErrs q0 eta alpha errs) (aciFromErrs a0 eta alpha errs) := by
  intro t
  induction t with
  | zero => exact h0
  | succ k ih => exact cp04_aci_step_isomorphism _ _ eta alpha (errs k) ih

/-- Coverage event equivalence under ACI reparameterization: `β_t ≤ 1 - α_t ↔ β_t ≤ q_t`. -/
theorem cp04_aci_coverage_equiv (beta q a : RatQ) (h : RatQ.eqv q (RatQ.sub RatQ.one a)) :
    RatQ.le beta (RatQ.sub RatQ.one a) ↔ RatQ.le beta q :=
  ⟨fun hle => rat_le_of_eqv_right hle (RatQ.eqv_symm h),
   fun hle => rat_le_of_eqv_right hle h⟩

/-- Pinball subgradient dichotomy (`eq:quantile-tracker`): `-α` when covered, `1 - α` when miscovered. -/
theorem pinball_subgrad_dichotomy (alpha s q : RatQ) :
    (RatQ.le s q → RatQ.eqv (pinballSubgrad alpha s q) (RatQ.neg alpha)) ∧
    (RatQ.lt q s → RatQ.eqv (pinballSubgrad alpha s q) (RatQ.sub RatQ.one alpha)) := by
  constructor
  · intro hle
    unfold pinballSubgrad
    rw [errVal_eq_zero_of_le hle]
    exact rat_zero_add (RatQ.neg alpha)
  · intro hlt
    unfold pinballSubgrad
    rw [errVal_eq_one_of_lt hlt]
    exact RatQ.eqv_refl _

/-- Pinball / quantile loss `ρ_τ(z)` is nonnegative for all `τ ∈ [0, 1]` and `z`. -/
theorem pinball_loss_nonneg (tau z : RatQ)
    (ht0 : RatQ.le RatQ.zero tau) (ht1 : RatQ.le tau RatQ.one) :
    RatQ.le RatQ.zero (pinballLoss tau z) := by
  unfold pinballLoss
  cases h : RatQ.bltRat RatQ.zero z with
  | true =>
    simp
    exact RatQ.mul_nonneg ht0 (rat_le_of_lt ((rat_blt_true_iff RatQ.zero z).mp h))
  | false =>
    simp
    have h1mt : RatQ.le RatQ.zero (RatQ.sub RatQ.one tau) :=
      rat_le_of_eqv_left (RatQ.eqv_symm (rat_add_neg_self tau)) (rat_add_le_add_right (RatQ.neg tau) ht1)
    have hnz : RatQ.le RatQ.zero (RatQ.neg z) :=
      rat_le_of_eqv_left (RatQ.eqv_symm rat_neg_zero)
        (rat_neg_le_neg ((rat_blt_false_iff RatQ.zero z).mp h))
    exact RatQ.mul_nonneg h1mt hnz

/-- Pinball loss at level `1 - α` matches exact signed slope `pinballSubgrad`:
    `ρ_{1-α}(s - q) = (errVal s q - α) · (s - q)` (`eq:quantile-opt` -> `eq:quantile-tracker`). -/
theorem pinball_loss_eq_subgrad_mul (alpha s q : RatQ) :
    RatQ.eqv (pinballLoss (RatQ.sub RatQ.one alpha) (RatQ.sub s q))
             (RatQ.mul (pinballSubgrad alpha s q) (RatQ.sub s q)) := by
  unfold pinballLoss pinballSubgrad
  cases h : RatQ.bltRat RatQ.zero (RatQ.sub s q) with
  | true =>
    simp
    have hpos : RatQ.lt RatQ.zero (RatQ.sub s q) := (rat_blt_true_iff _ _).mp h
    have hqlt : RatQ.lt q s := by
      have h1 := rat_add_lt_add_right q hpos
      exact rat_lt_of_eqv_left (RatQ.eqv_symm (rat_zero_add q))
        (rat_lt_of_eqv_right h1 (rat_add_sub_cancel s q))
    rw [errVal_eq_one_of_lt hqlt]
    exact RatQ.eqv_refl _
  | false =>
    simp
    have hnp : RatQ.le (RatQ.sub s q) RatQ.zero := (rat_blt_false_iff _ _).mp h
    have hsle : RatQ.le s q := by
      have h1 := rat_add_le_add_right q hnp
      exact rat_le_of_eqv_left (RatQ.eqv_symm (rat_add_sub_cancel s q))
        (rat_le_of_eqv_right h1 (rat_zero_add q))
    rw [errVal_eq_zero_of_le hsle]
    -- (1 - (1 - α)) * (-(s - q)) ≈ (0 - α) * (s - q)
    have h1m : RatQ.eqv (RatQ.sub RatQ.one (RatQ.sub RatQ.one alpha)) alpha := by
      have hn : RatQ.eqv (RatQ.neg (RatQ.sub RatQ.one alpha)) (RatQ.sub alpha RatQ.one) :=
        rat_neg_sub RatQ.one alpha
      have h2 := rat_add_congr (RatQ.eqv_refl RatQ.one) hn
      have h3 := RatQ.eqv_trans (RatQ.add_comm_eqv RatQ.one (RatQ.sub alpha RatQ.one))
        (rat_add_sub_cancel alpha RatQ.one)
      exact RatQ.eqv_trans h2 h3
    have h0m : RatQ.eqv (RatQ.sub RatQ.zero alpha) (RatQ.neg alpha) := rat_zero_add (RatQ.neg alpha)
    have hl := RatQ.eqv_trans
      (rat_mul_congr h1m (RatQ.eqv_refl (RatQ.neg (RatQ.sub s q))))
      (rat_mul_neg alpha (RatQ.sub s q))
    have hr := RatQ.eqv_trans
      (rat_mul_congr h0m (RatQ.eqv_refl (RatQ.sub s q)))
      (rat_neg_mul alpha (RatQ.sub s q))
    exact RatQ.eqv_trans hl (RatQ.eqv_symm hr)

end ConformalPidCert.Proofs
