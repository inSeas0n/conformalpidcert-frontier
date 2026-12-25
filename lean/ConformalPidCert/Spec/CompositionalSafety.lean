/-
  ConformalPidCert.Spec.CompositionalSafety — Pillar 5 Tier-2 Model Specification
  Models Appendix D unclipped saturation (`CP08`), compositional 5-pillar trajectory checking
  via `ConstellationCore.CertComb`, pairwise witness separation via `ConstellationCore.PairwiseWitness`,
  and Anti-Goodhart Dual-TCB governance (`CP09`, `CP10`).
-/
import ConformalPidCert.Core
import ConformalPidCert.Spec.SecuritySpec
import ConformalPidCert.Spec.QuantileAci
import ConformalPidCert.Spec.SaturatingIntegrator
import ConformalPidCert.Spec.ConformalPid
import ConformalPidCert.Spec.OnlineRiskControl

namespace ConformalPidCert.Spec

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.CertComb
open ConstellationCore.PairwiseWitness
open ConformalPidCert.Core

/-- Recorded step of a finite Conformal PID / Risk-Control execution trace. -/
structure PidTraceStep where
  stepIdx : Nat
  score : RatQ
  qhat : RatQ
  quantile : RatQ
  cumErr : RatQ
  envelopeBound : RatQ

/-- Decidable single-step certificate check: score in `(-b/2, b/2]`, scorecast in `[-b/2, b/2]`,
    and `|E_t| ≤ bound` (aligned with `thm1_conformal_pid_cum_bound`). -/
def checkPidTraceStep (b : RatQ) (st : PidTraceStep) : Bool :=
  let hb := halfRat b
  RatQ.bltRat (RatQ.neg hb) st.score &&
  RatQ.bleRat st.score hb &&
  RatQ.bleRat (RatQ.neg hb) st.qhat &&
  RatQ.bleRat st.qhat hb &&
  RatQ.bleRat (RatQ.abs st.cumErr) st.envelopeBound

/-- Decidable paired step-by-step trace parity check consuming `ConstellationCore.CertComb.checkAllZip`. -/
def checkPidTracePair (b : RatQ) (leanSteps pySteps : List PidTraceStep) : Bool :=
  checkAllZip
    (fun l p =>
      checkPidTraceStep b l &&
      RatQ.beqRat l.quantile p.quantile &&
      RatQ.beqRat l.cumErr p.cumErr)
    leanSteps pySteps

/-- Witness frame for pairwise failure-mode separation (`W1–W8`) consuming `PairwiseWitness`. -/
structure FailureWitnessFrame where
  code : Nat
  pillarId : Nat
  witnessTag : Nat
deriving DecidableEq, Repr

/-- Shifted-witness validator checking exact code/tag alignment for `PairwiseWitness.checkWitnessCert`. -/
def witnessFrameAligned (f : FailureWitnessFrame) (shiftedTag : Nat) : Bool :=
  decide (f.code = shiftedTag ∧ f.witnessTag = shiftedTag ∧ 1 ≤ f.pillarId ∧ f.pillarId ≤ 5)

/-- Pairwise strict-separation predicate on shifted witness tags (`i < j ⇒ tag_i < tag_j`). -/
def witnessTagsDistinct (t1 t2 : Nat) : Bool :=
  decide (t1 < t2)

/-- Canonical 8-witness frame catalog covering `W1–W8`. -/
def canonicalW1ToW8Frames : List FailureWitnessFrame :=
  [ ⟨1, 2, 1⟩, ⟨2, 2, 2⟩, ⟨3, 1, 3⟩, ⟨4, 1, 4⟩,
    ⟨5, 3, 5⟩, ⟨6, 2, 6⟩, ⟨7, 4, 7⟩, ⟨8, 5, 8⟩ ]

/-- Shifted tags corresponding 1:1 to `canonicalW1ToW8Frames`. -/
def canonicalW1ToW8Tags : List Nat :=
  [1, 2, 3, 4, 5, 6, 7, 8]

/-- Decidable Anti-Goodhart Dual-TCB check (project-owned ex-vendor denominator). -/
def dualTcbExVendorOk (tier1 owned : Nat) : Bool :=
  decide (tier1 * 100 ≤ 5 * owned)

/-- Decidable inclusive 5-strata TCB check (vulnerable to vendor dilution without Anti-Goodhart). -/
def dualTcbInclusiveOk (tier1 owned vendor : Nat) : Bool :=
  decide (tier1 * 100 ≤ 5 * (owned + vendor))

end ConformalPidCert.Spec
