/-
  ConformalPidCert.Proofs.ConformalPid — Pillar 3 Proofs
  Certifies Theorem 1 (`thm:main`, `Eq. 11`, `CP05`): arbitrary (even adversarial) bounded
  scorecaster `qhat_t ∈ [-b/2, b/2]` preserves exact residual boundedness and event equivalence,
  reducing full Conformal PID Control directly to Proposition 2, plus `Eq. 3 -> Eq. 5 / Eq. 11`
  reparameterization and `ConstellationCore.LinAlg`-backed bounded linear-filter scorecasters.
  Pure-Init Lean 4.37.0: axioms strictly <= {propext}, 0 Mathlib, 0 sorry, 0 native_decide.
-/
import ConformalPidCert.Spec.ConformalPid
import ConformalPidCert.Proofs.SaturatingIntegrator

namespace ConformalPidCert.Proofs

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg
open ConformalPidCert.Core
open ConformalPidCert.Spec

/-! ### 1. `CP05`: Scorecaster Shift Invariance & Residual Boundedness -/

/-- `CP05` (Scorecaster Shift Invariance, `Thm. 1`):
    For `s ∈ [-b/2, b/2]` and ANY `qhat ∈ [-b/2, b/2]`, `s - qhat ∈ [-b, b]` and
    `(s ≤ q ↔ s - qhat ≤ q - qhat)`. -/
theorem cp05_scorecaster_shift_invariance (b s qhat q : RatQ)
    (hs : BoundedClosedSpec (halfRat b) s)
    (hqh : BoundedClosedSpec (halfRat b) qhat) :
    ScorecasterShiftEquivSpec b s qhat q := by
  have h2half : RatQ.eqv (RatQ.add (halfRat b) (halfRat b)) b := rat_half_add_half b
  constructor
  · constructor
    · have hnegQhat : RatQ.le (RatQ.neg (halfRat b)) (RatQ.neg qhat) := rat_neg_le_neg hqh.2
      have hsum := RatQ.add_le_add hs.1 hnegQhat
      have hnegB : RatQ.eqv (RatQ.neg b) (RatQ.add (RatQ.neg (halfRat b)) (RatQ.neg (halfRat b))) :=
        RatQ.eqv_trans (rat_neg_congr (RatQ.eqv_symm h2half)) (rat_neg_add (halfRat b) (halfRat b))
      exact rat_le_of_eqv_left hnegB hsum
    · have hnegQhat : RatQ.le (RatQ.neg qhat) (halfRat b) := by
        have h1 := rat_neg_le_neg hqh.1
        rw [rat_neg_neg] at h1
        exact h1
      have hsum := RatQ.add_le_add hs.2 hnegQhat
      exact rat_le_of_eqv_right hsum h2half
  · exact rat_sub_le_sub_right_iff s q qhat

/-- Half-open scorecaster shift bound: `s ∈ (-b/2, b/2]` and `qhat ∈ [-b/2, b/2]` imply
    `s - qhat ∈ (-b, b]`. -/
theorem cp05_scorecaster_half_open (b s qhat : RatQ)
    (hs : BoundedHalfOpenSpec (halfRat b) s)
    (hqh : BoundedClosedSpec (halfRat b) qhat) :
    BoundedHalfOpenSpec b (RatQ.sub s qhat) := by
  have h2half : RatQ.eqv (RatQ.add (halfRat b) (halfRat b)) b := rat_half_add_half b
  constructor
  · have hnegQhat : RatQ.le (RatQ.neg (halfRat b)) (RatQ.neg qhat) := rat_neg_le_neg hqh.2
    have h1 := rat_add_lt_add_right (RatQ.neg (halfRat b)) hs.1
    have h2 := rat_add_le_add_left s hnegQhat
    have hlt := RatQ.lt_of_lt_of_le h1 h2
    have hnegB : RatQ.eqv (RatQ.neg b) (RatQ.add (RatQ.neg (halfRat b)) (RatQ.neg (halfRat b))) :=
      RatQ.eqv_trans (rat_neg_congr (RatQ.eqv_symm h2half)) (rat_neg_add (halfRat b) (halfRat b))
    exact rat_lt_of_eqv_left hnegB hlt
  · have hnegQhat : RatQ.le (RatQ.neg qhat) (halfRat b) := by
      have h1 := rat_neg_le_neg hqh.1
      rw [rat_neg_neg] at h1
      exact h1
    exact rat_le_of_eqv_right (RatQ.add_le_add hs.2 hnegQhat) h2half

/-! ### 2. Exact Reduction of Full Conformal PID (`Eq. 11`) to Error Integration (`Prop. 2`) -/

/-- Exact step-by-step reduction: `pidTrajectory` produces the IDENTICAL cumulative error
    sequence `E_t` as `integratorTrajectory` on shifted scores `s'_t = s_t - qhat_t`,
    with `q_t - qhat_t ≈ q'_t` at every step `t : Nat` (requiring NO congruence assumption on `r`). -/
theorem pid_reduces_to_shifted_integrator
    (r : Nat → RatQ → RatQ) (s qhat : Nat → RatQ) (alpha : RatQ) :
    ∀ t : Nat,
      RatQ.eqv (RatQ.sub (pidTrajectory r s qhat alpha t).1 (qhat t))
               (integratorTrajectory r (shiftedScore s qhat) alpha RatQ.zero t).1 ∧
      (pidTrajectory r s qhat alpha t).2 =
      (integratorTrajectory r (shiftedScore s qhat) alpha RatQ.zero t).2
  | 0 => ⟨rat_sub_self (qhat 0), rfl⟩
  | t + 1 => by
    have ⟨ihq, ihe⟩ := pid_reduces_to_shifted_integrator r s qhat alpha t
    have herrShift : errVal (s t) (pidTrajectory r s qhat alpha t).1 =
                     errVal (shiftedScore s qhat t)
                            (RatQ.sub (pidTrajectory r s qhat alpha t).1 (qhat t)) :=
      errVal_shift_eq (s t) (pidTrajectory r s qhat alpha t).1 (qhat t)
    have herrCongr : errVal (shiftedScore s qhat t)
                            (RatQ.sub (pidTrajectory r s qhat alpha t).1 (qhat t)) =
                     errVal (shiftedScore s qhat t)
                            (integratorTrajectory r (shiftedScore s qhat) alpha RatQ.zero t).1 :=
      errVal_eqv_congr (RatQ.eqv_refl _) ihq
    have herr : errVal (s t) (pidTrajectory r s qhat alpha t).1 =
                errVal (shiftedScore s qhat t)
                       (integratorTrajectory r (shiftedScore s qhat) alpha RatQ.zero t).1 :=
      Eq.trans herrShift herrCongr
    have heNext : (pidTrajectory r s qhat alpha (t + 1)).2 =
                  (integratorTrajectory r (shiftedScore s qhat) alpha RatQ.zero (t + 1)).2 := by
      unfold pidTrajectory integratorTrajectory
      dsimp only
      rw [ihe, herr]
    have hqNext : RatQ.eqv (RatQ.sub (pidTrajectory r s qhat alpha (t + 1)).1 (qhat (t + 1)))
                           (integratorTrajectory r (shiftedScore s qhat) alpha RatQ.zero (t + 1)).1 := by
      unfold pidTrajectory integratorTrajectory
      dsimp only
      rw [ihe, herr]
      let rv := r (t + 1) (RatQ.add (integratorTrajectory r (shiftedScore s qhat) alpha RatQ.zero t).2
                  (RatQ.sub (errVal (shiftedScore s qhat t)
                    (integratorTrajectory r (shiftedScore s qhat) alpha RatQ.zero t).1) alpha))
      have hcomm := rat_add_congr (RatQ.add_comm_eqv (qhat (t + 1)) rv) (RatQ.eqv_refl (RatQ.neg (qhat (t + 1))))
      exact RatQ.eqv_trans hcomm (rat_sub_add_cancel rv (qhat (t + 1)))
    exact ⟨hqNext, heNext⟩

/-- **Theorem 1 (Cumulative Form, `thm:main`, `Eq. 11`)**:
    For ANY score sequence `s_t ∈ (-b/2, b/2]`, ANY arbitrary (even adversarial) bounded
    scorecaster `qhat_t ∈ [-b/2, b/2]`, admissible `h`, and saturating `r_t`,
    `|E_T| ≤ c·h(T) + 1` holds deterministically for all `T : Nat`. -/
theorem thm1_conformal_pid_cum_bound
    (r : Nat → RatQ → RatQ) (s qhat h : Nat → RatQ)
    (alpha b c : RatQ)
    (hAlphaPos : RatQ.lt RatQ.zero alpha)
    (hAlphaLt1 : RatQ.lt alpha RatQ.one)
    (hcPos : RatQ.le RatQ.zero c)
    (hAdm : AdmissibleGrowthSpec h)
    (hSat : SaturationSpec r b c h)
    (hs : ∀ t, BoundedHalfOpenSpec (halfRat b) (s t))
    (hqh : ∀ t, BoundedClosedSpec (halfRat b) (qhat t)) :
    CumulativeErrorBoundSpec (pidCumErr r s qhat alpha) c h := by
  intro T
  have hs' : ∀ t, BoundedHalfOpenSpec b (shiftedScore s qhat t) :=
    fun t => cp05_scorecaster_half_open b (s t) (qhat t) (hs t) (hqh t)
  have hbound := prop2_integrator_cum_bound r (shiftedScore s qhat) h alpha b c RatQ.zero
    hAlphaPos hAlphaLt1 hcPos hAdm hSat hs' T
  have heq := (pid_reduces_to_shifted_integrator r s qhat alpha T).2
  unfold pidCumErr
  unfold integratorCumErr at hbound
  rw [heq]
  exact hbound

/-- **Theorem 1 (Long-Run Coverage Rate, `thm:main`, `Eq. 11`)**:
    `|(1/T) ∑_{t=1}^T (err_t - α)| ≤ (c·h(T) + 1) / T` for all `T ≥ 1`. -/
theorem thm1_conformal_pid_avg_rate
    (r : Nat → RatQ → RatQ) (s qhat h : Nat → RatQ)
    (alpha b c : RatQ)
    (hAlphaPos : RatQ.lt RatQ.zero alpha)
    (hAlphaLt1 : RatQ.lt alpha RatQ.one)
    (hcPos : RatQ.le RatQ.zero c)
    (hAdm : AdmissibleGrowthSpec h)
    (hSat : SaturationSpec r b c h)
    (hs : ∀ t, BoundedHalfOpenSpec (halfRat b) (s t))
    (hqh : ∀ t, BoundedClosedSpec (halfRat b) (qhat t)) :
    AvgErrorRateSpec (pidCumErr r s qhat alpha) c h :=
  avg_rate_of_cum_bound
    (thm1_conformal_pid_cum_bound r s qhat h alpha b c hAlphaPos hAlphaLt1 hcPos hAdm hSat hs hqh)

/-- `Eq. 3 -> Eq. 5 / Eq. 11` PID Reparameterization: `η·g_t + r_t(E_t) + g'_t ≈ (η·g_t + g'_t) + r_t(E_t)`. -/
theorem thm1_pid_eq3_eq5_reparam (eta gPrev rVal gPrime : RatQ) :
    RatQ.eqv (pidEq3Update eta gPrev rVal gPrime)
             (RatQ.add (pidReparamQhat eta gPrev gPrime) rVal) := by
  unfold pidEq3Update pidReparamQhat
  have h1 := rat_add_assoc (RatQ.mul eta gPrev) rVal gPrime
  have h2 := rat_add_congr (RatQ.eqv_refl (RatQ.mul eta gPrev)) (RatQ.add_comm_eqv rVal gPrime)
  have h3 := RatQ.eqv_symm (rat_add_assoc (RatQ.mul eta gPrev) gPrime rVal)
  exact RatQ.eqv_trans h1 (RatQ.eqv_trans h2 h3)

/-! ### 3. `ConstellationCore.LinAlg` Bounded Linear-Filter Scorecasters -/

theorem linAlgClampedScorecaster_bounded {n : Nat} (b : RatQ) (hb : RatQ.le RatQ.zero b)
    (w x : Fin n → Int) (scale : Nat) (hs : 0 < scale) :
    BoundedClosedSpec (halfRat b) (linAlgClampedScorecaster b w x scale hs) := by
  unfold linAlgClampedScorecaster BoundedClosedSpec
  have hnn : RatQ.le RatQ.zero (halfRat b) := rat_half_nonneg hb
  have hlo : RatQ.le (RatQ.neg (halfRat b)) (halfRat b) :=
    RatQ.le_trans (rat_le_of_eqv_right (rat_neg_le_neg hnn) rat_neg_zero) hnn
  exact rat_pidClip_in_bounds _ _ _ hlo

theorem linAlgSumScorecaster_bounded {n : Nat} (b : RatQ) (hb : RatQ.le RatQ.zero b)
    (terms : Fin n → RatQ) :
    BoundedClosedSpec (halfRat b) (linAlgSumScorecaster b terms) := by
  unfold linAlgSumScorecaster BoundedClosedSpec
  have hnn : RatQ.le RatQ.zero (halfRat b) := rat_half_nonneg hb
  have hlo : RatQ.le (RatQ.neg (halfRat b)) (halfRat b) :=
    RatQ.le_trans (rat_le_of_eqv_right (rat_neg_le_neg hnn) rat_neg_zero) hnn
  exact rat_pidClip_in_bounds _ _ _ hlo

/-- End-to-end **Theorem 1** instantiated with a `ConstellationCore.LinAlg` clamped linear-filter
    scorecaster and the exact zero-float rational-pole saturating integrator. -/
theorem thm1_pid_linalg_rational_pole_end_to_end
    {n : Nat} (weights features : Nat → Fin n → Int) (scale : Nat) (hscale : 0 < scale)
    (s h : Nat → RatQ) (alpha b c : RatQ)
    (hAlphaPos : RatQ.lt RatQ.zero alpha)
    (hAlphaLt1 : RatQ.lt alpha RatQ.one)
    (hb : RatQ.le RatQ.zero b)
    (hcPos : RatQ.le RatQ.zero c)
    (hAdm : AdmissibleGrowthSpec h)
    (hcap : ∀ t, RatQ.lt RatQ.zero (RatQ.mul c (h t)))
    (hs : ∀ t, BoundedHalfOpenSpec (halfRat b) (s t)) :
    let qhat : Nat → RatQ := fun t => linAlgClampedScorecaster b (weights t) (features t) scale hscale
    let r := rationalPoleFn b c h hcap
    CumulativeErrorBoundSpec (pidCumErr r s qhat alpha) c h ∧
    AvgErrorRateSpec (pidCumErr r s qhat alpha) c h := by
  dsimp only
  have hqh : ∀ t, BoundedClosedSpec (halfRat b)
      (linAlgClampedScorecaster b (weights t) (features t) scale hscale) :=
    fun t => linAlgClampedScorecaster_bounded b hb (weights t) (features t) scale hscale
  exact
    ⟨thm1_conformal_pid_cum_bound (rationalPoleFn b c h hcap) s _ h alpha b c
        hAlphaPos hAlphaLt1 hcPos hAdm (cp06_rational_pole_saturation b c h hcap) hs hqh,
     thm1_conformal_pid_avg_rate (rationalPoleFn b c h hcap) s _ h alpha b c
        hAlphaPos hAlphaLt1 hcPos hAdm (cp06_rational_pole_saturation b c h hcap) hs hqh⟩

end ConformalPidCert.Proofs
