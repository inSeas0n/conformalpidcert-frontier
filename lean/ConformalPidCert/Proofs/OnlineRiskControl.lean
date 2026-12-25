/-
  ConformalPidCert.Proofs.OnlineRiskControl — Pillar 4 Proofs
  Certifies Proposition 3 (`prop:integrator-rc`, `eq:integrator-error-rc`, `CP07`):
  online Conformal Risk Control for arbitrary continuous bounded losses `L_t ∈ [0, 1]`
  with endpoint saturation (`q_t ≥ b ⇒ L_t = 0`, `q_t ≤ -b ⇒ L_t = 1`), establishing
  `|∑_{t=1}^T (L_t - α)| ≤ c·h(T) + 1` and `|(1/T) ∑(L_t - α)| ≤ (c·h(T) + 1)/T`,
  plus generalization of binary miscoverage.
  Pure-Init Lean 4.37.0: axioms strictly <= {propext}, 0 Mathlib, 0 sorry, 0 native_decide.
-/
import ConformalPidCert.Spec.OnlineRiskControl
import ConformalPidCert.Proofs.SaturatingIntegrator

namespace ConformalPidCert.Proofs

open ConstellationCore
open ConstellationCore.RatQ
open ConformalPidCert.Core
open ConformalPidCert.Spec

/-! ### 1. `CP07`: Continuous `[0, 1]` Loss Inductive Steps (`Prop. 3`) -/

theorem cp07_crc_upper_step
    {alpha b c hPrev hCurr ePrev q lossVal : RatQ}
    (hAlphaPos : RatQ.lt RatQ.zero alpha)
    (hcPos : RatQ.le RatQ.zero c)
    (hMono : RatQ.le hPrev hCurr)
    (hLossHi : RatQ.le lossVal RatQ.one)
    (hEndUp : RatQ.le b q → RatQ.eqv lossVal RatQ.zero)
    (hePrev : RatQ.le ePrev (RatQ.add (RatQ.mul c hPrev) RatQ.one))
    (hSatUp : RatQ.lt (RatQ.mul c hPrev) ePrev → RatQ.le b q) :
    RatQ.le (RatQ.add ePrev (RatQ.sub lossVal alpha))
            (RatQ.add (RatQ.mul c hCurr) RatQ.one) := by
  have hchMono : RatQ.le (RatQ.mul c hPrev) (RatQ.mul c hCurr) :=
    RatQ.mul_le_mul_of_nonneg_left hMono hcPos
  have hnegAlpha : RatQ.le (RatQ.neg alpha) RatQ.zero :=
    rat_le_of_eqv_right (rat_neg_le_neg (rat_le_of_lt hAlphaPos)) rat_neg_zero
  cases rat_le_or_lt ePrev (RatQ.mul c hPrev) with
  | inl hle =>
    have hstep : RatQ.le (RatQ.sub lossVal alpha) RatQ.one :=
      rat_le_of_eqv_right (RatQ.add_le_add hLossHi hnegAlpha) (rat_add_zero RatQ.one)
    exact RatQ.le_trans (RatQ.add_le_add hle hstep) (rat_add_le_add_right RatQ.one hchMono)
  | inr hgt =>
    have hloss0 : RatQ.eqv lossVal RatQ.zero := hEndUp (hSatUp hgt)
    have hstepEq : RatQ.eqv (RatQ.sub lossVal alpha) (RatQ.neg alpha) :=
      RatQ.eqv_trans (rat_sub_congr hloss0 (RatQ.eqv_refl alpha)) (rat_zero_add (RatQ.neg alpha))
    have hstep0 : RatQ.le (RatQ.sub lossVal alpha) RatQ.zero :=
      rat_le_of_eqv_left hstepEq hnegAlpha
    have hdec : RatQ.le (RatQ.add ePrev (RatQ.sub lossVal alpha)) ePrev :=
      rat_le_of_eqv_right (rat_add_le_add_left ePrev hstep0) (rat_add_zero ePrev)
    exact RatQ.le_trans hdec (RatQ.le_trans hePrev (rat_add_le_add_right RatQ.one hchMono))

theorem cp07_crc_lower_step
    {alpha b c hPrev hCurr ePrev q lossVal : RatQ}
    (hAlphaLt1 : RatQ.lt alpha RatQ.one)
    (hcPos : RatQ.le RatQ.zero c)
    (hMono : RatQ.le hPrev hCurr)
    (hLossLo : RatQ.le RatQ.zero lossVal)
    (hEndLo : RatQ.le q (RatQ.neg b) → RatQ.eqv lossVal RatQ.one)
    (hePrev : RatQ.le (RatQ.neg (RatQ.add (RatQ.mul c hPrev) RatQ.one)) ePrev)
    (hSatLo : RatQ.lt ePrev (RatQ.neg (RatQ.mul c hPrev)) → RatQ.le q (RatQ.neg b)) :
    RatQ.le (RatQ.neg (RatQ.add (RatQ.mul c hCurr) RatQ.one))
            (RatQ.add ePrev (RatQ.sub lossVal alpha)) := by
  have hchMono : RatQ.le (RatQ.mul c hPrev) (RatQ.mul c hCurr) :=
    RatQ.mul_le_mul_of_nonneg_left hMono hcPos
  have hboundMono : RatQ.le (RatQ.neg (RatQ.add (RatQ.mul c hCurr) RatQ.one))
                            (RatQ.neg (RatQ.add (RatQ.mul c hPrev) RatQ.one)) :=
    rat_neg_le_neg (rat_add_le_add_right RatQ.one hchMono)
  cases rat_le_or_lt (RatQ.neg (RatQ.mul c hPrev)) ePrev with
  | inl hge =>
    have hneg1Le : RatQ.le (RatQ.neg RatQ.one) (RatQ.neg alpha) :=
      rat_neg_le_neg (rat_le_of_lt hAlphaLt1)
    have hstep : RatQ.le (RatQ.neg RatQ.one) (RatQ.sub lossVal alpha) :=
      rat_le_of_eqv_left (RatQ.eqv_symm (rat_zero_add (RatQ.neg RatQ.one)))
        (RatQ.add_le_add hLossLo hneg1Le)
    exact RatQ.le_trans hboundMono
      (rat_le_of_eqv_left (rat_neg_add (RatQ.mul c hPrev) RatQ.one) (RatQ.add_le_add hge hstep))
  | inr hlt =>
    have hloss1 : RatQ.eqv lossVal RatQ.one := hEndLo (hSatLo hlt)
    have hstepPos : RatQ.le RatQ.zero (RatQ.sub lossVal alpha) := by
      have h1 := rat_add_le_add_right (RatQ.neg alpha) (rat_le_of_lt hAlphaLt1)
      have h2 := rat_le_of_eqv_left (RatQ.eqv_symm (rat_add_neg_self alpha)) h1
      exact rat_le_of_eqv_right h2 (RatQ.eqv_symm (rat_sub_congr hloss1 (RatQ.eqv_refl alpha)))
    have hinc : RatQ.le ePrev (RatQ.add ePrev (RatQ.sub lossVal alpha)) :=
      rat_le_of_eqv_left (RatQ.eqv_symm (rat_add_zero ePrev)) (rat_add_le_add_left ePrev hstepPos)
    exact RatQ.le_trans hboundMono (RatQ.le_trans hePrev hinc)

/-! ### 2. **Proposition 3** (`prop:integrator-rc`, `eq:integrator-error-rc`) -/

/-- **Proposition 3 (Cumulative Risk Deviation Bound)**:
    For any continuous `[0, 1]` online loss `L_t` satisfying endpoint saturation,
    admissible `h`, and saturating `r_t`, `|∑_{t=1}^T (L_t - α)| ≤ c·h(T) + 1`. -/
theorem prop3_online_crc_cum_bound
    (r : Nat → RatQ → RatQ) (L : Nat → RatQ → RatQ) (h : Nat → RatQ)
    (alpha b c q0 : RatQ)
    (hAlphaPos : RatQ.lt RatQ.zero alpha)
    (hAlphaLt1 : RatQ.lt alpha RatQ.one)
    (hcPos : RatQ.le RatQ.zero c)
    (hAdm : AdmissibleGrowthSpec h)
    (hSat : SaturationSpec r b c h)
    (hL : OnlineRiskEndpointSpec L b) :
    CumulativeErrorBoundSpec (crcCumErr r L alpha q0) c h := by
  intro t
  induction t with
  | zero =>
    unfold crcCumErr crcTrajectory
    rw [rat_abs_zero]
    have hch0 : RatQ.le RatQ.zero (RatQ.mul c (h 0)) := RatQ.mul_nonneg hcPos (hAdm.1 0)
    exact rat_le_of_eqv_left (RatQ.eqv_symm (rat_add_zero RatQ.zero))
      (RatQ.add_le_add hch0 (by decide : RatQ.le RatQ.zero RatQ.one))
  | succ k ih =>
    have ⟨ihLo, ihHi⟩ := (rat_abs_le_iff _ _).mp ih
    rw [rat_abs_le_iff]
    unfold crcCumErr crcTrajectory
    dsimp only
    constructor
    · refine cp07_crc_lower_step hAlphaLt1 hcPos (hAdm.2 k) (hL.1 k _).1 (hL.2.2 k _) ihLo ?_
      intro hlt
      cases k with
      | zero =>
        exfalso
        have hch0 : RatQ.le RatQ.zero (RatQ.mul c (h 0)) := RatQ.mul_nonneg hcPos (hAdm.1 0)
        have hneg : RatQ.le (RatQ.neg (RatQ.mul c (h 0))) RatQ.zero :=
          rat_le_of_eqv_right (rat_neg_le_neg hch0) rat_neg_zero
        exact rat_not_lt_of_le hneg hlt
      | succ m =>
        exact hSat.2 (m + 1) (crcTrajectory r L alpha q0 (m + 1)).2 (rat_le_of_lt hlt)
    · refine cp07_crc_upper_step hAlphaPos hcPos (hAdm.2 k) (hL.1 k _).2 (hL.2.1 k _) ihHi ?_
      intro hgt
      cases k with
      | zero =>
        exfalso
        have hch0 : RatQ.le RatQ.zero (RatQ.mul c (h 0)) := RatQ.mul_nonneg hcPos (hAdm.1 0)
        exact rat_not_lt_of_le hch0 hgt
      | succ m =>
        exact hSat.1 (m + 1) (crcTrajectory r L alpha q0 (m + 1)).2 (rat_le_of_lt hgt)

/-- **Proposition 3 (Average Risk Deviation Rate `eq:integrator-error-rc`)**:
    `|(1/T) ∑_{t=1}^T (L_t - α)| ≤ (c·h(T) + 1) / T` for all `T ≥ 1`. -/
theorem prop3_online_crc_avg_rate
    (r : Nat → RatQ → RatQ) (L : Nat → RatQ → RatQ) (h : Nat → RatQ)
    (alpha b c q0 : RatQ)
    (hAlphaPos : RatQ.lt RatQ.zero alpha)
    (hAlphaLt1 : RatQ.lt alpha RatQ.one)
    (hcPos : RatQ.le RatQ.zero c)
    (hAdm : AdmissibleGrowthSpec h)
    (hSat : SaturationSpec r b c h)
    (hL : OnlineRiskEndpointSpec L b) :
    AvgErrorRateSpec (crcCumErr r L alpha q0) c h :=
  avg_rate_of_cum_bound
    (prop3_online_crc_cum_bound r L h alpha b c q0 hAlphaPos hAlphaLt1 hcPos hAdm hSat hL)

/-- Proposition 3 strictly generalizes Proposition 2 binary miscoverage on `s_t ∈ (-b, b]`. -/
theorem prop3_generalizes_binary_miscoverage (s : Nat → RatQ) (b : RatQ)
    (hs : ∀ t, BoundedHalfOpenSpec b (s t)) :
    OnlineRiskEndpointSpec (binaryMiscoverageLoss s) b := by
  refine ⟨fun t q => errVal_bounds (s t) q, ?_, ?_⟩
  · intro t q hbq
    unfold binaryMiscoverageLoss
    rw [errVal_eq_zero_of_le (RatQ.le_trans (hs t).2 hbq)]
    exact RatQ.eqv_refl RatQ.zero
  · intro t q hqb
    unfold binaryMiscoverageLoss
    rw [errVal_eq_one_of_lt (RatQ.lt_of_le_of_lt hqb (hs t).1)]
    exact RatQ.eqv_refl RatQ.one

end ConformalPidCert.Proofs
