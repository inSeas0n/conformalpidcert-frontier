/-
  ConformalPidCert.Proofs.CompositionalSafety — Pillar 5 Proofs
  Certifies `CP08` (Appendix D unclipped saturation prevents permanent miscoverage),
  `CP09` (compositional 5-pillar safety & `ConstellationCore.CertComb.checkAllZip` trace parity),
  `ConstellationCore.PairwiseWitness` 28-pair separation across `W1–W8`, and
  `CP10` (Anti-Goodhart Dual-TCB dominance + vendor-dilution gaming detection).
  Pure-Init Lean 4.37.0: axioms strictly <= {propext}, 0 Mathlib, 0 sorry, 0 native_decide.
-/
import ConformalPidCert.Spec.CompositionalSafety
import ConformalPidCert.Proofs.QuantileAci
import ConformalPidCert.Proofs.ConformalPid
import ConformalPidCert.Proofs.OnlineRiskControl

namespace ConformalPidCert.Proofs

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.CertComb
open ConstellationCore.PairwiseWitness
open ConformalPidCert.Core
open ConformalPidCert.Spec

/-! ### 1. `CP08`: Appendix D Unclipped Saturation Prevents Permanent Miscoverage -/

/-- `CP08` (`App. D`): Whenever saturation is unclipped (`q_t ≥ b`) on bounded scores
    `s_t ∈ [-b, b]`, miscoverage is strictly impossible (`err_t = 0`). -/
theorem cp08_unclipped_saturation_prevents_miscoverage (b s q : RatQ)
    (hs : BoundedClosedSpec b s) (hq : RatQ.le b q) :
    errVal s q = RatQ.zero ∧ ¬ (errVal s q = RatQ.one) := by
  have h0 : errVal s q = RatQ.zero := errVal_eq_zero_of_le (RatQ.le_trans hs.2 hq)
  refine ⟨h0, ?_⟩
  intro h1
  rw [h0] at h1
  have hnum : (0 : Int) = 1 := congrArg RatQ.num h1
  exact (by decide : (0 : Int) ≠ 1) hnum

/-! ### 2. `ConstellationCore.CertComb`: Trace-Pair Soundness (`checkAllZip`) -/

theorem checkPidTraceStep_sound (b : RatQ) (st : PidTraceStep)
    (h : checkPidTraceStep b st = true) :
    BoundedHalfOpenSpec (halfRat b) st.score ∧
    BoundedClosedSpec (halfRat b) st.qhat ∧
    RatQ.le (RatQ.abs st.cumErr) st.envelopeBound := by
  unfold checkPidTraceStep at h
  dsimp only at h
  have h1234 := bool_and_left h
  have h5 := bool_and_right h
  have h123 := bool_and_left h1234
  have h4 := bool_and_right h1234
  have h12 := bool_and_left h123
  have h3 := bool_and_right h123
  have h1 := bool_and_left h12
  have h2 := bool_and_right h12
  exact
    ⟨⟨(rat_blt_true_iff _ _).mp h1, (rat_ble_true_iff _ _).mp h2⟩,
     ⟨(rat_ble_true_iff _ _).mp h3, (rat_ble_true_iff _ _).mp h4⟩,
     (rat_ble_true_iff _ _).mp h5⟩

/-- Paired Lean-vs-Python PID trace parity soundness via `ConstellationCore.CertComb.checkAllZip_sound`. -/
theorem certcomb_pid_trace_pair_sound (b : RatQ) (leanSteps pySteps : List PidTraceStep)
    (h : checkPidTracePair b leanSteps pySteps = true) :
    leanSteps.length = pySteps.length ∧
    ∀ (i : Nat) (hl : i < leanSteps.length) (hp : i < pySteps.length),
      BoundedHalfOpenSpec (halfRat b) leanSteps[i].score ∧
      BoundedClosedSpec (halfRat b) leanSteps[i].qhat ∧
      RatQ.le (RatQ.abs leanSteps[i].cumErr) leanSteps[i].envelopeBound ∧
      RatQ.eqv leanSteps[i].quantile pySteps[i].quantile ∧
      RatQ.eqv leanSteps[i].cumErr pySteps[i].cumErr := by
  have ⟨hlen, hall⟩ := checkAllZip_sound _ leanSteps pySteps h
  refine ⟨hlen, fun i hl hp => ?_⟩
  have hi := hall i hl hp
  have hstep_q := bool_and_left hi
  have herrEq := bool_and_right hi
  have hstep := bool_and_left hstep_q
  have hqEq := bool_and_right hstep_q
  have ⟨hs, hqh, hbd⟩ := checkPidTraceStep_sound b leanSteps[i] hstep
  exact ⟨hs, hqh, hbd, (rat_beq_true_iff _ _).mp hqEq, (rat_beq_true_iff _ _).mp herrEq⟩

/-! ### 3. `ConstellationCore.PairwiseWitness`: 28-Pair Separation across `W1–W8` -/

theorem canonical_w1_to_w8_cert_ok :
    checkWitnessCert witnessFrameAligned witnessTagsDistinct
      canonicalW1ToW8Frames canonicalW1ToW8Tags = true := by
  decide

/-- All `C(8,2) = 28` ordered pairs `(i < j)` of failure witnesses `W1–W8` have strictly
    distinct codes, certified via `ConstellationCore.PairwiseWitness.witness_pairwise_lift`. -/
theorem pairwise_w1_to_w8_strictly_separated :
    ∀ (i j : Nat)
      (hi : i < canonicalW1ToW8Frames.length)
      (hj : j < canonicalW1ToW8Frames.length),
      i < j → canonicalW1ToW8Frames[i].code ≠ canonicalW1ToW8Frames[j].code := by
  refine witness_pairwise_lift
    witnessFrameAligned witnessTagsDistinct
    (fun f1 f2 => f1.code ≠ f2.code)
    canonicalW1ToW8Frames canonicalW1ToW8Tags
    canonical_w1_to_w8_cert_ok ?_
  intro f1 f2 s1 s2 h1 h2 hlt
  have heq1 := of_decide_eq_true h1
  have heq2 := of_decide_eq_true h2
  have hs : s1 < s2 := of_decide_eq_true hlt
  intro hcode
  rw [heq1.1, heq2.1] at hcode
  rw [hcode] at hs
  exact Nat.lt_irrefl s2 hs

/-! ### 4. `CP10`: Anti-Goodhart Dual-TCB Dominance & Vendor-Dilution Gaming Witness -/

/-- `CP10` (Anti-Goodhart Dual-TCB Dominance): ex-vendor Tier-1 `≤ 5%` strictly implies
    inclusive 5-strata Tier-1 `≤ 5%` for any vendored LOC `vendor ≥ 0`. -/
theorem cp10_anti_goodhart_dual_tcb_dominance (tier1 owned vendor : Nat) :
    AntiGoodhartDualTcbSpec tier1 owned vendor := by
  intro hEx
  exact Nat.le_trans hEx (Nat.mul_le_mul_left 5 (Nat.le_add_right owned vendor))

/-- Constructive Anti-Goodhart gaming witness (`ConstellationCore v1.6.0 = 5,525 LOC`):
    `tier1 = 10, owned = 100` fails ex-vendor (`10% > 5%`) even though inclusive is `0.18% ≤ 5%`. -/
theorem cp10_anti_goodhart_gaming_detected :
    dualTcbInclusiveOk 10 100 5525 = true ∧ dualTcbExVendorOk 10 100 = false := by
  decide

/-! ### 5. `CP09`: End-to-End Compositional 5-Pillar Safety Conjunction -/

/-- `CP09` (Compositional 5-Pillar Safety): If all 8 guard propositions `g1..g8` hold and
    each guard precludes its corresponding failure class `f_i`, then all 8 failure classes
    are simultaneously eliminated. -/
theorem cp09_compositional_8class_safety
    {g1 g2 g3 g4 g5 g6 g7 g8 f1 f2 f3 f4 f5 f6 f7 f8 : Prop}
    (h1 : g1 → ¬ f1) (h2 : g2 → ¬ f2) (h3 : g3 → ¬ f3) (h4 : g4 → ¬ f4)
    (h5 : g5 → ¬ f5) (h6 : g6 → ¬ f6) (h7 : g7 → ¬ f7) (h8 : g8 → ¬ f8)
    (hg : g1 ∧ g2 ∧ g3 ∧ g4 ∧ g5 ∧ g6 ∧ g7 ∧ g8) :
    ¬ (f1 ∨ f2 ∨ f3 ∨ f4 ∨ f5 ∨ f6 ∨ f7 ∨ f8) := by
  rcases hg with ⟨hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8⟩
  intro hf
  rcases hf with hf1 | hf2 | hf3 | hf4 | hf5 | hf6 | hf7 | hf8
  · exact h1 hg1 hf1
  · exact h2 hg2 hf2
  · exact h3 hg3 hf3
  · exact h4 hg4 hf4
  · exact h5 hg5 hf5
  · exact h6 hg6 hf6
  · exact h7 hg7 hf7
  · exact h8 hg8 hf8

/-- `CP09` (Instantiated Domain Safety): Applies `cp09_compositional_8class_safety`
    directly to the 8 domain invariants (CP01–CP08), simultaneously precluding upper/lower
    Prop. 2 envelope breaches, Prop. 1 P-control breach, ACI isomorphism drift, Thm. 1
    shifted-residual breach, CP06 saturation failure, Prop. 3 CRC breach, and App. D clipping
    miscoverage. -/
theorem cp09_instantiated_domain_safety
    (r : Nat → RatQ → RatQ) (s sHalf qhat h : Nat → RatQ) (L : Nat → RatQ → RatQ)
    (alpha b c eta q0 a0 : RatQ) (errs : Nat → RatQ)
    (sClip qClip : RatQ) (T : Nat)
    (hAlphaPos : RatQ.lt RatQ.zero alpha) (hAlphaLt1 : RatQ.lt alpha RatQ.one)
    (hb : RatQ.le RatQ.zero b) (hcPos : RatQ.le RatQ.zero c)
    (heta : RatQ.lt RatQ.zero eta) (hAdm : AdmissibleGrowthSpec h)
    (hcap : ∀ t, RatQ.lt RatQ.zero (RatQ.mul c (h t)))
    (hSat : SaturationSpec r b c h)
    (hsClosed : ∀ t, BoundedClosedSpec b (s t))
    (hsHalf : ∀ t, BoundedHalfOpenSpec (halfRat b) (sHalf t))
    (hqh : ∀ t, BoundedClosedSpec (halfRat b) (qhat t))
    (hAci0 : RatQ.eqv q0 (RatQ.sub RatQ.one a0))
    (hL : OnlineRiskEndpointSpec L b)
    (hClipS : BoundedClosedSpec b sClip) (hClipQ : RatQ.le b qClip) :
    ¬ (RatQ.lt (RatQ.add (RatQ.mul c (h T)) RatQ.one) (integratorCumErr r (shiftedScore sHalf qhat) alpha RatQ.zero T) ∨
       RatQ.lt (integratorCumErr r (shiftedScore sHalf qhat) alpha RatQ.zero T) (RatQ.neg (RatQ.add (RatQ.mul c (h T)) RatQ.one)) ∨
       RatQ.lt (RatQ.divPos (RatQ.add b eta) eta heta) (RatQ.abs (qtTrajectory RatQ.zero eta alpha s T).2) ∨
       ¬ RatQ.eqv (qtFromErrs q0 eta alpha errs T) (RatQ.sub RatQ.one (aciFromErrs a0 eta alpha errs T)) ∨
       RatQ.lt (RatQ.add (RatQ.mul c (h T)) RatQ.one) (RatQ.abs (pidCumErr r sHalf qhat alpha T)) ∨
       ¬ SaturationSpec (rationalPoleFn b c h hcap) b c h ∨
       RatQ.lt (RatQ.add (RatQ.mul c (h T)) RatQ.one) (RatQ.abs (crcCumErr r L alpha q0 T)) ∨
       errVal sClip qClip = RatQ.one) := by
  have hsShifted : ∀ t, BoundedHalfOpenSpec b (shiftedScore sHalf qhat t) :=
    fun t => cp05_scorecaster_half_open b (sHalf t) (qhat t) (hsHalf t) (hqh t)
  have hP2 := prop2_integrator_cum_bound r (shiftedScore sHalf qhat) h alpha b c RatQ.zero
    hAlphaPos hAlphaLt1 hcPos hAdm hSat hsShifted T
  have hP2Pair := (rat_abs_le_iff _ _).mp hP2
  have hP1 := prop1_quantile_tracker_cum_bound s alpha b eta hAlphaPos hAlphaLt1 hb heta hsClosed T
  have hAci := cp04_aci_trajectory_isomorphism q0 a0 eta alpha errs hAci0 T
  have hP3 := thm1_conformal_pid_cum_bound r sHalf qhat h alpha b c hAlphaPos hAlphaLt1 hcPos hAdm hSat hsHalf hqh T
  have hCP06 := cp06_rational_pole_saturation b c h hcap
  have hP4 := prop3_online_crc_cum_bound r L h alpha b c q0 hAlphaPos hAlphaLt1 hcPos hAdm hSat hL T
  have hCP08 := (cp08_unclipped_saturation_prevents_miscoverage b sClip qClip hClipS hClipQ).2
  exact cp09_compositional_8class_safety
    (fun h => rat_not_lt_of_le h)
    (fun h => rat_not_lt_of_le h)
    (fun h => rat_not_lt_of_le h)
    (fun h hneg => hneg h)
    (fun h => rat_not_lt_of_le h)
    (fun h hneg => hneg h)
    (fun h => rat_not_lt_of_le h)
    (fun h => h)
    ⟨hP2Pair.2, hP2Pair.1, hP1, hAci, hP3, hCP06, hP4, hCP08⟩

end ConformalPidCert.Proofs
