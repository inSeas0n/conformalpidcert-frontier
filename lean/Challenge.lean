/-
  Challenge — Palomar Mirror of Headline P1–P5 Theorems, BugCert Disproofs (W1–W8) & Capstone
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorryAx, 0 native_decide, 0 Classical.choice, 0 Quot.sound).
  Every headline theorem across Pillars P1–P5 and BugInjection is restated as an anonymous
  `example` and pinned with `#guard_msgs (whitespace := lax) in #print axioms` confirming
  axioms strictly <= {propext}.
-/
import ConformalPidCert

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg
open ConstellationCore.CertComb
open ConstellationCore.WireJson
open ConstellationCore.PairwiseWitness
open ConstellationCore.BugCert
open ConformalPidCert
open ConformalPidCert.Core
open ConformalPidCert.Spec
open ConformalPidCert.Proofs
open ConformalPidCert.BugInjection

/-! ### P1: Quantile Tracking (Prop. 1, CP03) & Gibbs–Candes ACI Isomorphism (Sec. 2.1, CP04) -/

example (q0 eta alpha : RatQ) (s : Nat → RatQ) (t : Nat) :
    RatQ.eqv (qtTrajectory q0 eta alpha s t).1
             (RatQ.add q0 (RatQ.mul eta (qtTrajectory q0 eta alpha s t).2)) :=
  qt_unravel_eqv q0 eta alpha s t

example (eta b : RatQ) (heta : RatQ.lt RatQ.zero eta) :
    StrictSaturationSpec (qtLinearIntegrator eta) b (RatQ.divPos RatQ.one eta heta) (hConst b) :=
  cp03_qt_linear_strict_saturation eta b heta

example (eta b : RatQ) (heta : RatQ.lt RatQ.zero eta) :
    SaturationSpec (qtLinearIntegrator eta) b (RatQ.divPos RatQ.one eta heta) (hConst b) :=
  cp03_qt_linear_saturation eta b heta

example (s : Nat → RatQ) (alpha b eta : RatQ)
    (hAlphaPos : RatQ.lt RatQ.zero alpha) (hAlphaLt1 : RatQ.lt alpha RatQ.one)
    (hb : RatQ.le RatQ.zero b) (heta : RatQ.lt RatQ.zero eta)
    (hs : ∀ t, BoundedClosedSpec b (s t)) (T : Nat) :
    RatQ.le (RatQ.abs (qtTrajectory RatQ.zero eta alpha s T).2)
            (RatQ.divPos (RatQ.add b eta) eta heta) :=
  prop1_quantile_tracker_cum_bound s alpha b eta hAlphaPos hAlphaLt1 hb heta hs T

example (s : Nat → RatQ) (alpha b eta : RatQ)
    (hAlphaPos : RatQ.lt RatQ.zero alpha) (hAlphaLt1 : RatQ.lt alpha RatQ.one)
    (hb : RatQ.le RatQ.zero b) (heta : RatQ.lt RatQ.zero eta)
    (hs : ∀ t, BoundedClosedSpec b (s t))
    (T : Nat) (hT : RatQ.lt RatQ.zero (RatQ.ofInt (T : Int))) :
    RatQ.le
      (RatQ.abs (RatQ.divPos (qtTrajectory RatQ.zero eta alpha s T).2 (RatQ.ofInt (T : Int)) hT))
      (RatQ.divPos (RatQ.add b eta) (RatQ.mul eta (RatQ.ofInt (T : Int))) (rat_mul_pos heta hT)) :=
  prop1_quantile_tracker_avg_bound s alpha b eta hAlphaPos hAlphaLt1 hb heta hs T hT

example (q a eta alpha err : RatQ) (h : RatQ.eqv q (RatQ.sub RatQ.one a)) :
    RatQ.eqv (qtStep q eta alpha err) (RatQ.sub RatQ.one (aciStep a eta alpha err)) :=
  cp04_aci_step_isomorphism q a eta alpha err h

example (q0 a0 eta alpha : RatQ) (errs : Nat → RatQ) (h0 : RatQ.eqv q0 (RatQ.sub RatQ.one a0)) :
    AciIsomorphismSpec (qtFromErrs q0 eta alpha errs) (aciFromErrs a0 eta alpha errs) :=
  cp04_aci_trajectory_isomorphism q0 a0 eta alpha errs h0

example (beta q a : RatQ) (h : RatQ.eqv q (RatQ.sub RatQ.one a)) :
    RatQ.le beta (RatQ.sub RatQ.one a) ↔ RatQ.le beta q :=
  cp04_aci_coverage_equiv beta q a h

example (alpha s q : RatQ) :
    (RatQ.le s q → RatQ.eqv (pinballSubgrad alpha s q) (RatQ.neg alpha)) ∧
    (RatQ.lt q s → RatQ.eqv (pinballSubgrad alpha s q) (RatQ.sub RatQ.one alpha)) :=
  pinball_subgrad_dichotomy alpha s q

example (tau z : RatQ) (ht0 : RatQ.le RatQ.zero tau) (ht1 : RatQ.le tau RatQ.one) :
    RatQ.le RatQ.zero (pinballLoss tau z) :=
  pinball_loss_nonneg tau z ht0 ht1

example (alpha s q : RatQ) :
    RatQ.eqv (pinballLoss (RatQ.sub RatQ.one alpha) (RatQ.sub s q))
             (RatQ.mul (pinballSubgrad alpha s q) (RatQ.sub s q)) :=
  pinball_loss_eq_subgrad_mul alpha s q

/-! ### P2: Saturating Integrator (Prop. 2, CP01–CP02), Sublinearity (`o(1)`) & Zero-Float Rational-Pole (CP06) -/

example : AdmissibleGrowthSpec hLog2Int := hLog2Int_admissible

example : AdmissibleGrowthSpec hSqrtInt := hSqrtInt_admissible

example {b : RatQ} (hb : RatQ.le RatQ.zero b) : SublinearGrowthSpec (hConst b) :=
  hConst_sublinear hb

example : SublinearGrowthSpec hLog2Int := hLog2Int_sublinear

example : SublinearGrowthSpec hSqrtInt := hSqrtInt_sublinear

example {e h : Nat → RatQ} {c : RatQ}
    (hc : RatQ.lt RatQ.zero c) (hSub : SublinearGrowthSpec h)
    (hCum : CumulativeErrorBoundSpec e c h) :
    ∀ eps : RatQ, RatQ.lt RatQ.zero eps →
      ∃ N : Nat, 1 ≤ N ∧
        ∀ (T : Nat) (hT : RatQ.lt RatQ.zero (RatQ.ofInt (T : Int))),
          N ≤ T →
          RatQ.le (RatQ.abs (RatQ.divPos (e T) (RatQ.ofInt (T : Int)) hT)) eps :=
  long_run_coverage_vanishes hc hSub hCum

example {alpha b c hPrev hCurr ePrev s q : RatQ}
    (hAlphaPos : RatQ.lt RatQ.zero alpha) (hcPos : RatQ.le RatQ.zero c)
    (hMono : RatQ.le hPrev hCurr) (hsHi : RatQ.le s b)
    (hePrev : RatQ.le ePrev (RatQ.add (RatQ.mul c hPrev) RatQ.one))
    (hSatUp : RatQ.lt (RatQ.mul c hPrev) ePrev → RatQ.le b q) :
    RatQ.le (RatQ.add ePrev (RatQ.sub (errVal s q) alpha))
            (RatQ.add (RatQ.mul c hCurr) RatQ.one) :=
  cp01_integrator_upper_step hAlphaPos hcPos hMono hsHi hePrev hSatUp

example {alpha b c hPrev hCurr ePrev s q : RatQ}
    (hAlphaLt1 : RatQ.lt alpha RatQ.one) (hcPos : RatQ.le RatQ.zero c)
    (hMono : RatQ.le hPrev hCurr) (hsLo : RatQ.lt (RatQ.neg b) s)
    (hePrev : RatQ.le (RatQ.neg (RatQ.add (RatQ.mul c hPrev) RatQ.one)) ePrev)
    (hSatLo : RatQ.lt ePrev (RatQ.neg (RatQ.mul c hPrev)) → RatQ.le q (RatQ.neg b)) :
    RatQ.le (RatQ.neg (RatQ.add (RatQ.mul c hCurr) RatQ.one))
            (RatQ.add ePrev (RatQ.sub (errVal s q) alpha)) :=
  cp02_integrator_lower_step hAlphaLt1 hcPos hMono hsLo hePrev hSatLo

example (r : Nat → RatQ → RatQ) (s : Nat → RatQ) (h : Nat → RatQ)
    (alpha b c q0 : RatQ)
    (hAlphaPos : RatQ.lt RatQ.zero alpha) (hAlphaLt1 : RatQ.lt alpha RatQ.one)
    (hcPos : RatQ.le RatQ.zero c) (hAdm : AdmissibleGrowthSpec h)
    (hSat : SaturationSpec r b c h) (hs : ∀ t, BoundedHalfOpenSpec b (s t)) :
    CumulativeErrorBoundSpec (integratorCumErr r s alpha q0) c h :=
  prop2_integrator_cum_bound r s h alpha b c q0 hAlphaPos hAlphaLt1 hcPos hAdm hSat hs

example (r : Nat → RatQ → RatQ) (s : Nat → RatQ) (h : Nat → RatQ)
    (alpha b c q0 : RatQ)
    (hAlphaPos : RatQ.lt RatQ.zero alpha) (hAlphaLt1 : RatQ.lt alpha RatQ.one)
    (hcPos : RatQ.le RatQ.zero c) (hAdm : AdmissibleGrowthSpec h)
    (hSat : SaturationSpec r b c h) (hs : ∀ t, BoundedHalfOpenSpec b (s t)) :
    AvgErrorRateSpec (integratorCumErr r s alpha q0) c h :=
  prop2_integrator_avg_rate r s h alpha b c q0 hAlphaPos hAlphaLt1 hcPos hAdm hSat hs

example (b c : RatQ) (h : Nat → RatQ)
    (hcap : ∀ t, RatQ.lt RatQ.zero (RatQ.mul c (h t))) :
    SaturationSpec (rationalPoleFn b c h hcap) b c h :=
  cp06_rational_pole_saturation b c h hcap

example (b cap x : RatQ) (hcap : RatQ.lt RatQ.zero cap) :
    RatQ.eqv (rationalPoleIntegrator b cap (RatQ.neg x) hcap)
             (RatQ.neg (rationalPoleIntegrator b cap x hcap)) :=
  cp06_rational_pole_odd b cap x hcap

example (b cap : RatQ) (hcap : RatQ.lt RatQ.zero cap) :
    RatQ.eqv (rationalPoleIntegrator b cap RatQ.zero hcap) RatQ.zero :=
  cp06_rational_pole_zero b cap hcap

example (b cap x : RatQ) (hb : RatQ.le RatQ.zero b) (hcap : RatQ.lt RatQ.zero cap) :
    BoundedClosedSpec b (rationalPoleIntegrator b cap x hcap) :=
  cp06_rational_pole_bounded b cap x hb hcap

example (b cap x : RatQ) (hb : RatQ.le RatQ.zero b) (hcap : RatQ.lt RatQ.zero cap) :
    (RatQ.le RatQ.zero x → RatQ.le RatQ.zero (rationalPoleIntegrator b cap x hcap)) ∧
    (RatQ.le x RatQ.zero → RatQ.le (rationalPoleIntegrator b cap x hcap) RatQ.zero) :=
  cp06_rational_pole_sign b cap x hb hcap

example (s h : Nat → RatQ) (alpha b c q0 : RatQ)
    (hAlphaPos : RatQ.lt RatQ.zero alpha) (hAlphaLt1 : RatQ.lt alpha RatQ.one)
    (hcPos : RatQ.le RatQ.zero c) (hAdm : AdmissibleGrowthSpec h)
    (hcap : ∀ t, RatQ.lt RatQ.zero (RatQ.mul c (h t)))
    (hs : ∀ t, BoundedHalfOpenSpec b (s t)) :
    CumulativeErrorBoundSpec (integratorCumErr (rationalPoleFn b c h hcap) s alpha q0) c h ∧
    AvgErrorRateSpec (integratorCumErr (rationalPoleFn b c h hcap) s alpha q0) c h :=
  prop2_rational_pole_end_to_end s h alpha b c q0 hAlphaPos hAlphaLt1 hcPos hAdm hcap hs

/-! ### P3: Full Conformal PID (Thm. 1, Eq. 11, CP05) & `LinAlg` Bounded Scorecaster -/

example (b s qhat q : RatQ)
    (hs : BoundedClosedSpec (halfRat b) s) (hqh : BoundedClosedSpec (halfRat b) qhat) :
    ScorecasterShiftEquivSpec b s qhat q :=
  cp05_scorecaster_shift_invariance b s qhat q hs hqh

example (r : Nat → RatQ → RatQ) (s qhat h : Nat → RatQ) (alpha b c : RatQ)
    (hAlphaPos : RatQ.lt RatQ.zero alpha) (hAlphaLt1 : RatQ.lt alpha RatQ.one)
    (hcPos : RatQ.le RatQ.zero c) (hAdm : AdmissibleGrowthSpec h)
    (hSat : SaturationSpec r b c h)
    (hs : ∀ t, BoundedHalfOpenSpec (halfRat b) (s t))
    (hqh : ∀ t, BoundedClosedSpec (halfRat b) (qhat t)) :
    CumulativeErrorBoundSpec (pidCumErr r s qhat alpha) c h :=
  thm1_conformal_pid_cum_bound r s qhat h alpha b c hAlphaPos hAlphaLt1 hcPos hAdm hSat hs hqh

example (r : Nat → RatQ → RatQ) (s qhat h : Nat → RatQ) (alpha b c : RatQ)
    (hAlphaPos : RatQ.lt RatQ.zero alpha) (hAlphaLt1 : RatQ.lt alpha RatQ.one)
    (hcPos : RatQ.le RatQ.zero c) (hAdm : AdmissibleGrowthSpec h)
    (hSat : SaturationSpec r b c h)
    (hs : ∀ t, BoundedHalfOpenSpec (halfRat b) (s t))
    (hqh : ∀ t, BoundedClosedSpec (halfRat b) (qhat t)) :
    AvgErrorRateSpec (pidCumErr r s qhat alpha) c h :=
  thm1_conformal_pid_avg_rate r s qhat h alpha b c hAlphaPos hAlphaLt1 hcPos hAdm hSat hs hqh

example (eta gPrev rVal gPrime : RatQ) :
    RatQ.eqv (pidEq3Update eta gPrev rVal gPrime)
             (RatQ.add (pidReparamQhat eta gPrev gPrime) rVal) :=
  thm1_pid_eq3_eq5_reparam eta gPrev rVal gPrime

example {n : Nat} (b : RatQ) (hb : RatQ.le RatQ.zero b)
    (w x : Fin n → Int) (scale : Nat) (hs : 0 < scale) :
    BoundedClosedSpec (halfRat b) (linAlgClampedScorecaster b w x scale hs) :=
  linAlgClampedScorecaster_bounded b hb w x scale hs

example {n : Nat} (weights features : Nat → Fin n → Int) (scale : Nat) (hscale : 0 < scale)
    (s h : Nat → RatQ) (alpha b c : RatQ)
    (hAlphaPos : RatQ.lt RatQ.zero alpha) (hAlphaLt1 : RatQ.lt alpha RatQ.one)
    (hb : RatQ.le RatQ.zero b) (hcPos : RatQ.le RatQ.zero c)
    (hAdm : AdmissibleGrowthSpec h)
    (hcap : ∀ t, RatQ.lt RatQ.zero (RatQ.mul c (h t)))
    (hs : ∀ t, BoundedHalfOpenSpec (halfRat b) (s t)) :
    let qhat : Nat → RatQ := fun t => linAlgClampedScorecaster b (weights t) (features t) scale hscale
    let r := rationalPoleFn b c h hcap
    CumulativeErrorBoundSpec (pidCumErr r s qhat alpha) c h ∧
    AvgErrorRateSpec (pidCumErr r s qhat alpha) c h :=
  thm1_pid_linalg_rational_pole_end_to_end weights features scale hscale s h alpha b c
    hAlphaPos hAlphaLt1 hb hcPos hAdm hcap hs

/-! ### P4: Online Continuous-Loss Conformal Risk Control (Prop. 3, CP07) -/

example (r : Nat → RatQ → RatQ) (L : Nat → RatQ → RatQ) (h : Nat → RatQ)
    (alpha b c q0 : RatQ)
    (hAlphaPos : RatQ.lt RatQ.zero alpha) (hAlphaLt1 : RatQ.lt alpha RatQ.one)
    (hcPos : RatQ.le RatQ.zero c) (hAdm : AdmissibleGrowthSpec h)
    (hSat : SaturationSpec r b c h) (hL : OnlineRiskEndpointSpec L b) :
    CumulativeErrorBoundSpec (crcCumErr r L alpha q0) c h :=
  prop3_online_crc_cum_bound r L h alpha b c q0 hAlphaPos hAlphaLt1 hcPos hAdm hSat hL

example (r : Nat → RatQ → RatQ) (L : Nat → RatQ → RatQ) (h : Nat → RatQ)
    (alpha b c q0 : RatQ)
    (hAlphaPos : RatQ.lt RatQ.zero alpha) (hAlphaLt1 : RatQ.lt alpha RatQ.one)
    (hcPos : RatQ.le RatQ.zero c) (hAdm : AdmissibleGrowthSpec h)
    (hSat : SaturationSpec r b c h) (hL : OnlineRiskEndpointSpec L b) :
    AvgErrorRateSpec (crcCumErr r L alpha q0) c h :=
  prop3_online_crc_avg_rate r L h alpha b c q0 hAlphaPos hAlphaLt1 hcPos hAdm hSat hL

example (s : Nat → RatQ) (b : RatQ) (hs : ∀ t, BoundedHalfOpenSpec b (s t)) :
    OnlineRiskEndpointSpec (binaryMiscoverageLoss s) b :=
  prop3_generalizes_binary_miscoverage s b hs

/-! ### P5: Compositional Safety, `CertComb`, `PairwiseWitness`, Dual-TCB & `BugCert` W1–W8 -/

example (b s q : RatQ) (hs : BoundedClosedSpec b s) (hq : RatQ.le b q) :
    errVal s q = RatQ.zero ∧ ¬ (errVal s q = RatQ.one) :=
  cp08_unclipped_saturation_prevents_miscoverage b s q hs hq

example (b : RatQ) (leanSteps pySteps : List PidTraceStep)
    (h : checkPidTracePair b leanSteps pySteps = true) :
    leanSteps.length = pySteps.length ∧
    ∀ (i : Nat) (hl : i < leanSteps.length) (hp : i < pySteps.length),
      BoundedHalfOpenSpec (halfRat b) leanSteps[i].score ∧
      BoundedClosedSpec (halfRat b) leanSteps[i].qhat ∧
      RatQ.le (RatQ.abs leanSteps[i].cumErr) leanSteps[i].envelopeBound ∧
      RatQ.eqv leanSteps[i].quantile pySteps[i].quantile ∧
      RatQ.eqv leanSteps[i].cumErr pySteps[i].cumErr :=
  certcomb_pid_trace_pair_sound b leanSteps pySteps h

example :
    ∀ (i j : Nat)
      (hi : i < canonicalW1ToW8Frames.length)
      (hj : j < canonicalW1ToW8Frames.length),
      i < j → canonicalW1ToW8Frames[i].code ≠ canonicalW1ToW8Frames[j].code :=
  pairwise_w1_to_w8_strictly_separated

example (tier1 owned vendor : Nat) : AntiGoodhartDualTcbSpec tier1 owned vendor :=
  cp10_anti_goodhart_dual_tcb_dominance tier1 owned vendor

example : dualTcbInclusiveOk 10 100 5525 = true ∧ dualTcbExVendorOk 10 100 = false :=
  cp10_anti_goodhart_gaming_detected

example {g1 g2 g3 g4 g5 g6 g7 g8 f1 f2 f3 f4 f5 f6 f7 f8 : Prop}
    (h1 : g1 → ¬ f1) (h2 : g2 → ¬ f2) (h3 : g3 → ¬ f3) (h4 : g4 → ¬ f4)
    (h5 : g5 → ¬ f5) (h6 : g6 → ¬ f6) (h7 : g7 → ¬ f7) (h8 : g8 → ¬ f8)
    (hg : g1 ∧ g2 ∧ g3 ∧ g4 ∧ g5 ∧ g6 ∧ g7 ∧ g8) :
    ¬ (f1 ∨ f2 ∨ f3 ∨ f4 ∨ f5 ∨ f6 ∨ f7 ∨ f8) :=
  cp09_compositional_8class_safety h1 h2 h3 h4 h5 h6 h7 h8 hg

example (r : Nat → RatQ → RatQ) (s sHalf qhat h : Nat → RatQ) (L : Nat → RatQ → RatQ)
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
       errVal sClip qClip = RatQ.one) :=
  cp09_instantiated_domain_safety r s sHalf qhat h L alpha b c eta q0 a0 errs sClip qClip T
    hAlphaPos hAlphaLt1 hb hcPos heta hAdm hcap hSat hsClosed hsHalf hqh hAci0 hL hClipS hClipQ

example : (¬ ∀ x : W1Input, buggyW1Safe x = true) ∧ cleanW1Safe ≠ buggyW1Safe :=
  bug_w1_nonmonotone_h_disproof

example : (¬ ∀ x : W2Input, buggyW2Safe x = true) ∧ cleanW2Safe ≠ buggyW2Safe :=
  bug_w2_inverted_feedback_disproof

example : (¬ ∀ x : W3Input, buggyW3Safe x = true) ∧ cleanW3Safe ≠ buggyW3Safe :=
  bug_w3_linear_drift_p_failure_disproof

example : (¬ ∀ x : W4Input, buggyW4Safe x = true) ∧ cleanW4Safe ≠ buggyW4Safe :=
  bug_w4_static_conformal_eta0_disproof

example : (¬ ∀ x : W5Input, buggyW5Safe x = true) ∧ cleanW5Safe ≠ buggyW5Safe :=
  bug_w5_unbounded_scorecaster_disproof

example : (¬ ∀ x : W6Input, buggyW6Safe x = true) ∧ cleanW6Safe ≠ buggyW6Safe :=
  bug_w6_undersaturated_integrator_disproof

example : (¬ ∀ x : W7Input, buggyW7Safe x = true) ∧ cleanW7Safe ≠ buggyW7Safe :=
  bug_w7_unbounded_loss_crc_disproof

example : (¬ ∀ x : W8Input, buggyW8Safe x = true) ∧ cleanW8Safe ≠ buggyW8Safe :=
  bug_w8_app_d_clipping_trap_disproof

example :
    (¬ ∀ x, buggyW1Safe x = true) ∧
    (¬ ∀ x, buggyW2Safe x = true) ∧
    (¬ ∀ x, buggyW3Safe x = true) ∧
    (¬ ∀ x, buggyW4Safe x = true) ∧
    (¬ ∀ x, buggyW5Safe x = true) ∧
    (¬ ∀ x, buggyW6Safe x = true) ∧
    (¬ ∀ x, buggyW7Safe x = true) ∧
    (¬ ∀ x, buggyW8Safe x = true) ∧
    ∀ s, s ∈ w1ToW8Slots → ∀ c, c ∈ s.clauses → c = ClauseResult.pass :=
  all_8_bugcert_disproofs_pack

example (cs : List Char) : noRawCrLfChars (escapeJsonChars cs) = true :=
  conformalpidcert_wire_json_lf_hygiene cs

example :
    (∀ (s : Nat → RatQ) (alpha b eta : RatQ),
      RatQ.lt RatQ.zero alpha → RatQ.lt alpha RatQ.one → RatQ.le RatQ.zero b →
      ∀ (heta : RatQ.lt RatQ.zero eta), (∀ t, BoundedClosedSpec b (s t)) →
      ∀ (T : Nat) (hT : RatQ.lt RatQ.zero (RatQ.ofInt (T : Int))),
        RatQ.le
          (RatQ.abs (RatQ.divPos (qtTrajectory RatQ.zero eta alpha s T).2 (RatQ.ofInt (T : Int)) hT))
          (RatQ.divPos (RatQ.add b eta) (RatQ.mul eta (RatQ.ofInt (T : Int))) (rat_mul_pos heta hT))) ∧
    (∀ (q0 a0 eta alpha : RatQ) (errs : Nat → RatQ),
      RatQ.eqv q0 (RatQ.sub RatQ.one a0) →
      AciIsomorphismSpec (qtFromErrs q0 eta alpha errs) (aciFromErrs a0 eta alpha errs)) ∧
    (∀ (r : Nat → RatQ → RatQ) (s h : Nat → RatQ) (alpha b c q0 : RatQ),
      RatQ.lt RatQ.zero alpha → RatQ.lt alpha RatQ.one → RatQ.le RatQ.zero c →
      AdmissibleGrowthSpec h → SaturationSpec r b c h → (∀ t, BoundedHalfOpenSpec b (s t)) →
      AvgErrorRateSpec (integratorCumErr r s alpha q0) c h) ∧
    (AdmissibleGrowthSpec hLog2Int ∧ SublinearGrowthSpec hLog2Int) ∧
    (AdmissibleGrowthSpec hSqrtInt ∧ SublinearGrowthSpec hSqrtInt) ∧
    (∀ (b c : RatQ) (h : Nat → RatQ) (hcap : ∀ t, RatQ.lt RatQ.zero (RatQ.mul c (h t))),
      SaturationSpec (rationalPoleFn b c h hcap) b c h) ∧
    (∀ (r : Nat → RatQ → RatQ) (s qhat h : Nat → RatQ) (alpha b c : RatQ),
      RatQ.lt RatQ.zero alpha → RatQ.lt alpha RatQ.one → RatQ.le RatQ.zero c →
      AdmissibleGrowthSpec h → SaturationSpec r b c h →
      (∀ t, BoundedHalfOpenSpec (halfRat b) (s t)) →
      (∀ t, BoundedClosedSpec (halfRat b) (qhat t)) →
      AvgErrorRateSpec (pidCumErr r s qhat alpha) c h) ∧
    (∀ (r : Nat → RatQ → RatQ) (L : Nat → RatQ → RatQ) (h : Nat → RatQ) (alpha b c q0 : RatQ),
      RatQ.lt RatQ.zero alpha → RatQ.lt alpha RatQ.one → RatQ.le RatQ.zero c →
      AdmissibleGrowthSpec h → SaturationSpec r b c h → OnlineRiskEndpointSpec L b →
      AvgErrorRateSpec (crcCumErr r L alpha q0) c h) ∧
    (∀ (b s q : RatQ), BoundedClosedSpec b s → RatQ.le b q → errVal s q = RatQ.zero ∧ ¬ (errVal s q = RatQ.one)) ∧
    (∀ (i j : Nat) (hi : i < canonicalW1ToW8Frames.length) (hj : j < canonicalW1ToW8Frames.length),
      i < j → canonicalW1ToW8Frames[i].code ≠ canonicalW1ToW8Frames[j].code) ∧
    (∀ tier1 owned vendor : Nat, AntiGoodhartDualTcbSpec tier1 owned vendor) ∧
    (dualTcbInclusiveOk 10 100 5525 = true ∧ dualTcbExVendorOk 10 100 = false) ∧
    (allSlotsPass w1ToW8Slots = true ∧ w1ToW8Slots.length = 8) ∧
    (∀ cs : List Char, noRawCrLfChars (escapeJsonChars cs) = true) :=
  conformalpidcert_frontier_complete_pack

/-! ### Exact `#guard_msgs` Axiom Pins (54 Headline Theorems; Strictly <= {propext}) -/

/-- info: 'ConformalPidCert.Proofs.qt_unravel_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.qt_unravel_eqv

/-- info: 'ConformalPidCert.Proofs.cp03_qt_linear_strict_saturation' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.cp03_qt_linear_strict_saturation

/-- info: 'ConformalPidCert.Proofs.cp03_qt_linear_saturation' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.cp03_qt_linear_saturation

/-- info: 'ConformalPidCert.Proofs.prop1_quantile_tracker_cum_bound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.prop1_quantile_tracker_cum_bound

/-- info: 'ConformalPidCert.Proofs.prop1_quantile_tracker_avg_bound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.prop1_quantile_tracker_avg_bound

/-- info: 'ConformalPidCert.Proofs.cp04_aci_step_isomorphism' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.cp04_aci_step_isomorphism

/-- info: 'ConformalPidCert.Proofs.cp04_aci_trajectory_isomorphism' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.cp04_aci_trajectory_isomorphism

/-- info: 'ConformalPidCert.Proofs.cp04_aci_coverage_equiv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.cp04_aci_coverage_equiv

/-- info: 'ConformalPidCert.Proofs.pinball_subgrad_dichotomy' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.pinball_subgrad_dichotomy

/-- info: 'ConformalPidCert.Proofs.pinball_loss_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.pinball_loss_nonneg

/-- info: 'ConformalPidCert.Proofs.pinball_loss_eq_subgrad_mul' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.pinball_loss_eq_subgrad_mul

/-- info: 'ConformalPidCert.Proofs.hLog2Int_admissible' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.hLog2Int_admissible

/-- info: 'ConformalPidCert.Proofs.hSqrtInt_admissible' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.hSqrtInt_admissible

/-- info: 'ConformalPidCert.Proofs.hConst_sublinear' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.hConst_sublinear

/-- info: 'ConformalPidCert.Proofs.hLog2Int_sublinear' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.hLog2Int_sublinear

/-- info: 'ConformalPidCert.Proofs.hSqrtInt_sublinear' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.hSqrtInt_sublinear

/-- info: 'ConformalPidCert.Proofs.long_run_coverage_vanishes' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.long_run_coverage_vanishes

/-- info: 'ConformalPidCert.Proofs.cp01_integrator_upper_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.cp01_integrator_upper_step

/-- info: 'ConformalPidCert.Proofs.cp02_integrator_lower_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.cp02_integrator_lower_step

/-- info: 'ConformalPidCert.Proofs.prop2_integrator_cum_bound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.prop2_integrator_cum_bound

/-- info: 'ConformalPidCert.Proofs.prop2_integrator_avg_rate' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.prop2_integrator_avg_rate

/-- info: 'ConformalPidCert.Proofs.cp06_rational_pole_saturation' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.cp06_rational_pole_saturation

/-- info: 'ConformalPidCert.Proofs.cp06_rational_pole_odd' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.cp06_rational_pole_odd

/-- info: 'ConformalPidCert.Proofs.cp06_rational_pole_zero' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.cp06_rational_pole_zero

/-- info: 'ConformalPidCert.Proofs.cp06_rational_pole_bounded' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.cp06_rational_pole_bounded

/-- info: 'ConformalPidCert.Proofs.cp06_rational_pole_sign' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.cp06_rational_pole_sign

/-- info: 'ConformalPidCert.Proofs.prop2_rational_pole_end_to_end' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.prop2_rational_pole_end_to_end

/-- info: 'ConformalPidCert.Proofs.cp05_scorecaster_shift_invariance' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.cp05_scorecaster_shift_invariance

/-- info: 'ConformalPidCert.Proofs.thm1_conformal_pid_cum_bound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.thm1_conformal_pid_cum_bound

/-- info: 'ConformalPidCert.Proofs.thm1_conformal_pid_avg_rate' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.thm1_conformal_pid_avg_rate

/-- info: 'ConformalPidCert.Proofs.thm1_pid_eq3_eq5_reparam' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.thm1_pid_eq3_eq5_reparam

/-- info: 'ConformalPidCert.Proofs.linAlgClampedScorecaster_bounded' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.linAlgClampedScorecaster_bounded

/-- info: 'ConformalPidCert.Proofs.thm1_pid_linalg_rational_pole_end_to_end' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.thm1_pid_linalg_rational_pole_end_to_end

/-- info: 'ConformalPidCert.Proofs.prop3_online_crc_cum_bound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.prop3_online_crc_cum_bound

/-- info: 'ConformalPidCert.Proofs.prop3_online_crc_avg_rate' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.prop3_online_crc_avg_rate

/-- info: 'ConformalPidCert.Proofs.prop3_generalizes_binary_miscoverage' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.prop3_generalizes_binary_miscoverage

/-- info: 'ConformalPidCert.Proofs.cp08_unclipped_saturation_prevents_miscoverage' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.cp08_unclipped_saturation_prevents_miscoverage

/-- info: 'ConformalPidCert.Proofs.certcomb_pid_trace_pair_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.certcomb_pid_trace_pair_sound

/-- info: 'ConformalPidCert.Proofs.pairwise_w1_to_w8_strictly_separated' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.pairwise_w1_to_w8_strictly_separated

/-- info: 'ConformalPidCert.Proofs.cp10_anti_goodhart_dual_tcb_dominance' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.cp10_anti_goodhart_dual_tcb_dominance

/-- info: 'ConformalPidCert.Proofs.cp10_anti_goodhart_gaming_detected' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.cp10_anti_goodhart_gaming_detected

/-- info: 'ConformalPidCert.Proofs.cp09_compositional_8class_safety' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.cp09_compositional_8class_safety

/-- info: 'ConformalPidCert.Proofs.cp09_instantiated_domain_safety' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.cp09_instantiated_domain_safety

/-- info: 'ConformalPidCert.BugInjection.bug_w1_nonmonotone_h_disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.BugInjection.bug_w1_nonmonotone_h_disproof

/-- info: 'ConformalPidCert.BugInjection.bug_w2_inverted_feedback_disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.BugInjection.bug_w2_inverted_feedback_disproof

/-- info: 'ConformalPidCert.BugInjection.bug_w3_linear_drift_p_failure_disproof' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.BugInjection.bug_w3_linear_drift_p_failure_disproof

/-- info: 'ConformalPidCert.BugInjection.bug_w4_static_conformal_eta0_disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.BugInjection.bug_w4_static_conformal_eta0_disproof

/-- info: 'ConformalPidCert.BugInjection.bug_w5_unbounded_scorecaster_disproof' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.BugInjection.bug_w5_unbounded_scorecaster_disproof

/-- info: 'ConformalPidCert.BugInjection.bug_w6_undersaturated_integrator_disproof' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.BugInjection.bug_w6_undersaturated_integrator_disproof

/-- info: 'ConformalPidCert.BugInjection.bug_w7_unbounded_loss_crc_disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.BugInjection.bug_w7_unbounded_loss_crc_disproof

/-- info: 'ConformalPidCert.BugInjection.bug_w8_app_d_clipping_trap_disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.BugInjection.bug_w8_app_d_clipping_trap_disproof

/-- info: 'ConformalPidCert.BugInjection.all_8_bugcert_disproofs_pack' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.BugInjection.all_8_bugcert_disproofs_pack

/-- info: 'ConformalPidCert.conformalpidcert_wire_json_lf_hygiene' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.conformalpidcert_wire_json_lf_hygiene

/-- info: 'ConformalPidCert.conformalpidcert_frontier_complete_pack' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.conformalpidcert_frontier_complete_pack
