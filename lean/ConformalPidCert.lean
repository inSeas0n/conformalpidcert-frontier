/-
  ConformalPidCert — Root Module & Unified 5-Pillar + BugCert Capstone (`arXiv:2307.16895`)
  Re-exports all 5 Pillars (P1-P5), `BugInjection.PidFailureDisproofs`, and `WireJson` LF hygiene.
  Consumes 6/12 pillars of vendored `ConstellationCore v1.6.0` (`RatQ`, `LinAlg`, `CertComb`,
  `WireJson`, `PairwiseWitness`, `BugCert`).
-/
import Vendor.ConstellationCoreSingle
import ConformalPidCert.Core
import ConformalPidCert.Spec.SecuritySpec
import ConformalPidCert.Spec.SaturatingIntegrator
import ConformalPidCert.Spec.QuantileAci
import ConformalPidCert.Spec.ConformalPid
import ConformalPidCert.Spec.OnlineRiskControl
import ConformalPidCert.Spec.CompositionalSafety
import ConformalPidCert.Proofs.SaturatingIntegrator
import ConformalPidCert.Proofs.QuantileAci
import ConformalPidCert.Proofs.ConformalPid
import ConformalPidCert.Proofs.OnlineRiskControl
import ConformalPidCert.Proofs.CompositionalSafety
import ConformalPidCert.BugInjection.PidFailureDisproofs

namespace ConformalPidCert

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.WireJson
open ConstellationCore.BugCert
open ConformalPidCert.Core
open ConformalPidCert.Spec
open ConformalPidCert.Proofs
open ConformalPidCert.BugInjection

/-- WireJson LF-hygiene certificate: escaped golden-vector JSON strings never contain raw CR/LF. -/
theorem conformalpidcert_wire_json_lf_hygiene (cs : List Char) :
    noRawCrLfChars (escapeJsonChars cs) = true :=
  escapeJsonChars_noRawCrLf cs

/-- Unified 5-Pillar + 8-Disproof Frontier Capstone (`arXiv:2307.16895`):
    genuinely conjoins P1 (Prop. 1 + ACI), P2 (Prop. 2 + CP06 + constructive sublinearity & o(1)),
    P3 (Thm. 1 + LinAlg scorecaster), P4 (Prop. 3 online CRC), and P5 (CP08 + CertComb +
    PairwiseWitness + CP10 + 8/8 BugCert + WireJson LF hygiene). -/
theorem conformalpidcert_frontier_complete_pack :
    -- P1: Prop. 1 Quantile Tracker + Sec. 2.1 ACI Isomorphism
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
    -- P2: Prop. 2 Saturating Integrator + Constructive Sublinearity / o(1) + CP06
    (∀ (r : Nat → RatQ → RatQ) (s h : Nat → RatQ) (alpha b c q0 : RatQ),
      RatQ.lt RatQ.zero alpha → RatQ.lt alpha RatQ.one → RatQ.le RatQ.zero c →
      AdmissibleGrowthSpec h → SaturationSpec r b c h → (∀ t, BoundedHalfOpenSpec b (s t)) →
      AvgErrorRateSpec (integratorCumErr r s alpha q0) c h) ∧
    (AdmissibleGrowthSpec hLog2Int ∧ SublinearGrowthSpec hLog2Int) ∧
    (AdmissibleGrowthSpec hSqrtInt ∧ SublinearGrowthSpec hSqrtInt) ∧
    (∀ (b c : RatQ) (h : Nat → RatQ) (hcap : ∀ t, RatQ.lt RatQ.zero (RatQ.mul c (h t))),
      SaturationSpec (rationalPoleFn b c h hcap) b c h) ∧
    -- P3: Thm. 1 Full Conformal PID (Eq. 11) with Arbitrary Bounded Scorecasters
    (∀ (r : Nat → RatQ → RatQ) (s qhat h : Nat → RatQ) (alpha b c : RatQ),
      RatQ.lt RatQ.zero alpha → RatQ.lt alpha RatQ.one → RatQ.le RatQ.zero c →
      AdmissibleGrowthSpec h → SaturationSpec r b c h →
      (∀ t, BoundedHalfOpenSpec (halfRat b) (s t)) →
      (∀ t, BoundedClosedSpec (halfRat b) (qhat t)) →
      AvgErrorRateSpec (pidCumErr r s qhat alpha) c h) ∧
    -- P4: Prop. 3 Online Continuous-Loss Conformal Risk Control
    (∀ (r : Nat → RatQ → RatQ) (L : Nat → RatQ → RatQ) (h : Nat → RatQ) (alpha b c q0 : RatQ),
      RatQ.lt RatQ.zero alpha → RatQ.lt alpha RatQ.one → RatQ.le RatQ.zero c →
      AdmissibleGrowthSpec h → SaturationSpec r b c h → OnlineRiskEndpointSpec L b →
      AvgErrorRateSpec (crcCumErr r L alpha q0) c h) ∧
    -- P5: CP08 + PairwiseWitness + CP10 + 8/8 BugCert + WireJson LF Hygiene
    (∀ (b s q : RatQ), BoundedClosedSpec b s → RatQ.le b q → errVal s q = RatQ.zero ∧ ¬ (errVal s q = RatQ.one)) ∧
    (∀ (i j : Nat) (hi : i < canonicalW1ToW8Frames.length) (hj : j < canonicalW1ToW8Frames.length),
      i < j → canonicalW1ToW8Frames[i].code ≠ canonicalW1ToW8Frames[j].code) ∧
    (∀ tier1 owned vendor : Nat, AntiGoodhartDualTcbSpec tier1 owned vendor) ∧
    (dualTcbInclusiveOk 10 100 5525 = true ∧ dualTcbExVendorOk 10 100 = false) ∧
    (allSlotsPass w1ToW8Slots = true ∧ w1ToW8Slots.length = 8) ∧
    (∀ cs : List Char, noRawCrLfChars (escapeJsonChars cs) = true) :=
  ⟨fun s alpha b eta hAP hAL hb heta hs => prop1_quantile_tracker_avg_bound s alpha b eta hAP hAL hb heta hs,
   cp04_aci_trajectory_isomorphism,
   fun r s h alpha b c q0 hAP hAL hc hAdm hSat hs =>
     prop2_integrator_avg_rate r s h alpha b c q0 hAP hAL hc hAdm hSat hs,
   ⟨hLog2Int_admissible, hLog2Int_sublinear⟩,
   ⟨hSqrtInt_admissible, hSqrtInt_sublinear⟩,
   cp06_rational_pole_saturation,
   fun r s qhat h alpha b c hAP hAL hc hAdm hSat hs hqh =>
     thm1_conformal_pid_avg_rate r s qhat h alpha b c hAP hAL hc hAdm hSat hs hqh,
   fun r L h alpha b c q0 hAP hAL hc hAdm hSat hL =>
     prop3_online_crc_avg_rate r L h alpha b c q0 hAP hAL hc hAdm hSat hL,
   cp08_unclipped_saturation_prevents_miscoverage,
   pairwise_w1_to_w8_strictly_separated,
   cp10_anti_goodhart_dual_tcb_dominance,
   cp10_anti_goodhart_gaming_detected,
   all_8_bugcert_slots_pass,
   conformalpidcert_wire_json_lf_hygiene⟩

end ConformalPidCert
