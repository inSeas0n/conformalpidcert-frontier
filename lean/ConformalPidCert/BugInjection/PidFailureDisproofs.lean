/-
  ConformalPidCert.BugInjection.PidFailureDisproofs — Constructive `BugCert` Disproofs (W1–W8)
  Consumes `ConstellationCore.BugCert` (`disproof_forall_bool`, `clean_ne_buggy_of_bool_witness`,
  `nonvacuous_of_witness_pair`, `ClauseResult`, `allClausesPass`, `SlotSummary`, `allSlotsPass`)
  to constructively refute all 8 adversarial / dropped-assumption failure modes `W1–W8`
  matching `z3_check_c92_conformal_pid.py` verbatim, with zero `sorry` and axioms <= {propext}.
-/
import ConformalPidCert.Core
import ConformalPidCert.Spec.SecuritySpec
import ConformalPidCert.Spec.QuantileAci
import ConformalPidCert.Spec.SaturatingIntegrator
import ConformalPidCert.Spec.ConformalPid
import ConformalPidCert.Spec.OnlineRiskControl
import ConformalPidCert.Spec.CompositionalSafety

namespace ConformalPidCert.BugInjection

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.BugCert
open ConformalPidCert.Core
open ConformalPidCert.Spec

/-! ### Shared Small Rational Literals (Verbatim from `z3_check_c92_conformal_pid.py`) -/

private def q1_10 : RatQ := mkRat 1 10 (by decide)
private def q1_5 : RatQ := mkRat 1 5 (by decide)
private def q5_2 : RatQ := mkRat 5 2 (by decide)
private def qNeg15_8 : RatQ := mkRat (-15) 8 (by decide)

/-! ### W1: Non-Monotone `h` (`h_prev = 2 > h_curr = 1`) Breaks Prop. 2 Upper Bound -/

/-- Input triple `(hPrev, hCurr, ePrev)` for Prop. 2 upper-bound check with `α=1/10, c=1, err=0`. -/
structure W1Input where
  hPrev : RatQ
  hCurr : RatQ
  ePrev : RatQ

/-- Clean gate enforces `hPrev ≤ hCurr` before accepting the Prop. 2 upper bound. -/
def cleanW1Safe (inp : W1Input) : Bool :=
  if RatQ.bleRat inp.hPrev inp.hCurr then
    RatQ.bleRat (RatQ.add inp.ePrev (RatQ.neg q1_10)) (RatQ.add inp.hCurr RatQ.one)
  else
    true -- rejected at precondition gate (non-monotone `h` refused)

/-- Buggy mutant drops `hPrev ≤ hCurr` monotonicity and claims `E_t ≤ c·hCurr + 1` anyway. -/
def buggyW1Safe (inp : W1Input) : Bool :=
  RatQ.bleRat (RatQ.add inp.ePrev (RatQ.neg q1_10)) (RatQ.add inp.hCurr RatQ.one)

/-- Concrete `W1` witness: `hPrev = 2, hCurr = 1, ePrev = 5/2 ⇒ eCurr = 12/5 > 2`. -/
def witnessW1 : W1Input := ⟨RatQ.ofInt 2, RatQ.one, q5_2⟩

theorem bug_w1_nonmonotone_h_disproof :
    (¬ ∀ x : W1Input, buggyW1Safe x = true) ∧ cleanW1Safe ≠ buggyW1Safe :=
  ⟨disproof_forall_bool buggyW1Safe witnessW1 (by decide),
   clean_ne_buggy_of_bool_witness cleanW1Safe buggyW1Safe witnessW1 (by decide) (by decide)⟩

/-! ### W2: Inverted Feedback Sign (`ePrev = -15/8`, `err = 0`) Breaks Prop. 2 Lower Bound -/

structure W2Input where
  ePrev : RatQ
  alpha : RatQ

/-- Clean lower saturation forces `err = 1` when `ePrev < -1`, keeping `eCurr ≥ -2`. -/
def cleanW2Safe (inp : W2Input) : Bool :=
  RatQ.bleRat (RatQ.ofInt (-2)) (RatQ.add inp.ePrev (RatQ.sub RatQ.one inp.alpha))

/-- Buggy inverted-feedback mutant sets `err = 0`, driving `eCurr = -83/40 < -2`. -/
def buggyW2Safe (inp : W2Input) : Bool :=
  RatQ.bleRat (RatQ.ofInt (-2)) (RatQ.add inp.ePrev (RatQ.sub RatQ.zero inp.alpha))

def witnessW2 : W2Input := ⟨qNeg15_8, q1_5⟩

theorem bug_w2_inverted_feedback_disproof :
    (¬ ∀ x : W2Input, buggyW2Safe x = true) ∧ cleanW2Safe ≠ buggyW2Safe :=
  ⟨disproof_forall_bool buggyW2Safe witnessW2 (by decide),
   clean_ne_buggy_of_bool_witness cleanW2Safe buggyW2Safe witnessW2 (by decide) (by decide)⟩

/-! ### W3: Linear Drift `s_t = (1/5)·t` Breaks P-Only Quantile Tracker (`η = 1/10, α = 1/10`) -/

structure W3Input where
  eta : RatQ
  alpha : RatQ
  delta : RatQ
  tStep : Nat

/-- Clean saturating PI controller drives `q_t = rationalPoleIntegrator(b=s_T, cap=1, x=2) >= s_T`
    once cumulative miscoverage exceeds `cap`, genuinely covering `s_T`. -/
def cleanW3Safe (inp : W3Input) : Bool :=
  let sT := RatQ.mul inp.delta (RatQ.ofInt (inp.tStep : Int))
  let qSat := rationalPoleIntegrator sT RatQ.one (RatQ.ofInt 2) (by decide)
  RatQ.bleRat sT qSat

/-- Buggy linear P-only quantile tracker reaches only `q_T = η·(1-α)·(T-1) = 891/100 < s_100 = 20`. -/
def buggyW3Safe (inp : W3Input) : Bool :=
  let qT := RatQ.mul (RatQ.mul inp.eta (RatQ.sub RatQ.one inp.alpha))
                     (RatQ.ofInt ((inp.tStep - 1 : Nat) : Int))
  let sT := RatQ.mul inp.delta (RatQ.ofInt (inp.tStep : Int))
  RatQ.bleRat sT qT

def witnessW3 : W3Input := ⟨q1_10, q1_10, q1_5, 100⟩

theorem bug_w3_linear_drift_p_failure_disproof :
    (¬ ∀ x : W3Input, buggyW3Safe x = true) ∧ cleanW3Safe ≠ buggyW3Safe :=
  ⟨disproof_forall_bool buggyW3Safe witnessW3 (by decide),
   clean_ne_buggy_of_bool_witness cleanW3Safe buggyW3Safe witnessW3 (by decide) (by decide)⟩

/-! ### W4: Static Conformal (`η = 0`, `q_static = 0`) Fails Permanently on Shifted Score `s = 1` -/

structure W4Input where
  qStatic : RatQ
  sShifted : RatQ
  alpha : RatQ

/-- Clean adaptive quantile tracker (`η > 0`) advances `q_{t+1}` strictly above `q_t` after error. -/
def cleanW4Safe (inp : W4Input) : Bool :=
  RatQ.bltRat inp.qStatic (qtStep inp.qStatic q1_10 inp.alpha (errVal inp.sShifted inp.qStatic))

/-- Buggy static conformal (`η = 0`) never adapts (`q_{t+1} = q_t = 0`), leaving `err_t = 1 > α`. -/
def buggyW4Safe (inp : W4Input) : Bool :=
  RatQ.bleRat (errVal inp.sShifted (qtStep inp.qStatic RatQ.zero inp.alpha RatQ.one)) inp.alpha

def witnessW4 : W4Input := ⟨RatQ.zero, RatQ.one, q1_10⟩

theorem bug_w4_static_conformal_eta0_disproof :
    (¬ ∀ x : W4Input, buggyW4Safe x = true) ∧ cleanW4Safe ≠ buggyW4Safe :=
  ⟨disproof_forall_bool buggyW4Safe witnessW4 (by decide),
   clean_ne_buggy_of_bool_witness cleanW4Safe buggyW4Safe witnessW4 (by decide) (by decide)⟩

/-! ### W5: Unbounded Scorecaster (`b = 2, s = 1, qhat = -4`) Inflates `s' = 5 > b` -/

structure W5Input where
  b : RatQ
  s : RatQ
  qhatRaw : RatQ

/-- Clean clamped scorecaster keeps `s - clip(qhat, [-b/2, b/2]) ∈ [-b, b]`. -/
def cleanW5Safe (inp : W5Input) : Bool :=
  let hb := halfRat inp.b
  let qhatClamped := pidClip inp.qhatRaw (RatQ.neg hb) hb
  let sPrime := RatQ.sub inp.s qhatClamped
  RatQ.bleRat (RatQ.neg inp.b) sPrime && RatQ.bleRat sPrime inp.b

/-- Buggy unclamped scorecaster leaves `s' = s - qhat = 1 - (-4) = 5 > 2 = b`. -/
def buggyW5Safe (inp : W5Input) : Bool :=
  let sPrime := RatQ.sub inp.s inp.qhatRaw
  RatQ.bleRat (RatQ.neg inp.b) sPrime && RatQ.bleRat sPrime inp.b

def witnessW5 : W5Input := ⟨RatQ.ofInt 2, RatQ.one, RatQ.ofInt (-4)⟩

theorem bug_w5_unbounded_scorecaster_disproof :
    (¬ ∀ x : W5Input, buggyW5Safe x = true) ∧ cleanW5Safe ≠ buggyW5Safe :=
  ⟨disproof_forall_bool buggyW5Safe witnessW5 (by decide),
   clean_ne_buggy_of_bool_witness cleanW5Safe buggyW5Safe witnessW5 (by decide) (by decide)⟩

/-! ### W6: Under-Saturated Integrator (`M = 8 < b = 10` at `x = 5 ≥ cap = 1`) Fails `eq:saturation` -/

structure W6Input where
  b : RatQ
  cap : RatQ
  x : RatQ
  underCap : RatQ

/-- Clean exact rational-pole integrator achieves `r(x) ≥ b` whenever `cap > 0` and `x ≥ cap`. -/
def cleanW6Safe (inp : W6Input) : Bool :=
  if hcap : RatQ.lt RatQ.zero inp.cap then
    RatQ.bleRat inp.b (rationalPoleIntegrator inp.b inp.cap inp.x hcap)
  else false

/-- Buggy under-saturated integrator caps output at `underCap = 8 < b = 10`. -/
def buggyW6Safe (inp : W6Input) : Bool :=
  if hcap : RatQ.lt RatQ.zero inp.cap then
    RatQ.bleRat inp.b (pidMin inp.underCap (rationalPoleIntegrator inp.b inp.cap inp.x hcap))
  else false

def witnessW6 : W6Input := ⟨RatQ.ofInt 10, RatQ.one, RatQ.ofInt 5, RatQ.ofInt 8⟩

theorem bug_w6_undersaturated_integrator_disproof :
    (¬ ∀ x : W6Input, buggyW6Safe x = true) ∧ cleanW6Safe ≠ buggyW6Safe :=
  ⟨disproof_forall_bool buggyW6Safe witnessW6 (by decide),
   clean_ne_buggy_of_bool_witness cleanW6Safe buggyW6Safe witnessW6 (by decide) (by decide)⟩

/-! ### W7: Unbounded Continuous Loss (`L_t = 2 > 1`) Breaks Prop. 3 `+1` Overshoot Invariant -/

structure W7Input where
  ePrev : RatQ
  alpha : RatQ
  lossRaw : RatQ
  bound : RatQ

/-- Clean `[0, 1]`-clamped online CRC maintains `ePrev + (clip(L,0,1) - α) ≤ c·h + 1 = 2`. -/
def cleanW7Safe (inp : W7Input) : Bool :=
  let lClamped := pidClip inp.lossRaw RatQ.zero RatQ.one
  RatQ.bleRat (RatQ.add inp.ePrev (RatQ.sub lClamped inp.alpha)) inp.bound

/-- Buggy unbounded loss (`L = 2`) jumps to `eCurr = 1 + (2 - 1/5) = 14/5 > 2`. -/
def buggyW7Safe (inp : W7Input) : Bool :=
  RatQ.bleRat (RatQ.add inp.ePrev (RatQ.sub inp.lossRaw inp.alpha)) inp.bound

def witnessW7 : W7Input := ⟨RatQ.one, q1_5, RatQ.ofInt 2, RatQ.ofInt 2⟩

theorem bug_w7_unbounded_loss_crc_disproof :
    (¬ ∀ x : W7Input, buggyW7Safe x = true) ∧ cleanW7Safe ≠ buggyW7Safe :=
  ⟨disproof_forall_bool buggyW7Safe witnessW7 (by decide),
   clean_ne_buggy_of_bool_witness cleanW7Safe buggyW7Safe witnessW7 (by decide) (by decide)⟩

/-! ### W8: Appendix D Finite-Set Clipping Trap (`q_max = 5 < b = 10`, `s_t = 8`) -/

structure W8Input where
  b : RatQ
  qClipMax : RatQ
  s : RatQ

/-- Clean unclipped saturation allows `q_t = b = 10 ≥ s = 8`, yielding `err_t = 0`. -/
def cleanW8Safe (inp : W8Input) : Bool :=
  RatQ.beqRat (errVal inp.s inp.b) RatQ.zero

/-- Buggy Appendix D finite-set clipping caps `q_t ≤ qClipMax = 5 < s = 8`, yielding `err_t = 1` forever. -/
def buggyW8Safe (inp : W8Input) : Bool :=
  RatQ.beqRat (errVal inp.s (pidMin inp.b inp.qClipMax)) RatQ.zero

def witnessW8 : W8Input := ⟨RatQ.ofInt 10, RatQ.ofInt 5, RatQ.ofInt 8⟩

theorem bug_w8_app_d_clipping_trap_disproof :
    (¬ ∀ x : W8Input, buggyW8Safe x = true) ∧ cleanW8Safe ≠ buggyW8Safe :=
  ⟨disproof_forall_bool buggyW8Safe witnessW8 (by decide),
   clean_ne_buggy_of_bool_witness cleanW8Safe buggyW8Safe witnessW8 (by decide) (by decide)⟩

/-! ### Aggregated 8-Slot `ConstellationCore.BugCert` Summary Pack -/

def w1ToW8Slots : List SlotSummary :=
  [ ⟨1, if cleanW1Safe witnessW1 && !buggyW1Safe witnessW1 then [.pass] else [.fail 1]⟩,
    ⟨2, if cleanW2Safe witnessW2 && !buggyW2Safe witnessW2 then [.pass] else [.fail 2]⟩,
    ⟨3, if cleanW3Safe witnessW3 && !buggyW3Safe witnessW3 then [.pass] else [.fail 3]⟩,
    ⟨4, if cleanW4Safe witnessW4 && !buggyW4Safe witnessW4 then [.pass] else [.fail 4]⟩,
    ⟨5, if cleanW5Safe witnessW5 && !buggyW5Safe witnessW5 then [.pass] else [.fail 5]⟩,
    ⟨6, if cleanW6Safe witnessW6 && !buggyW6Safe witnessW6 then [.pass] else [.fail 6]⟩,
    ⟨7, if cleanW7Safe witnessW7 && !buggyW7Safe witnessW7 then [.pass] else [.fail 7]⟩,
    ⟨8, if cleanW8Safe witnessW8 && !buggyW8Safe witnessW8 then [.pass] else [.fail 8]⟩ ]

theorem all_8_bugcert_slots_pass :
    allSlotsPass w1ToW8Slots = true ∧ w1ToW8Slots.length = 8 := by
  decide

theorem all_8_bugcert_disproofs_pack :
    (¬ ∀ x, buggyW1Safe x = true) ∧
    (¬ ∀ x, buggyW2Safe x = true) ∧
    (¬ ∀ x, buggyW3Safe x = true) ∧
    (¬ ∀ x, buggyW4Safe x = true) ∧
    (¬ ∀ x, buggyW5Safe x = true) ∧
    (¬ ∀ x, buggyW6Safe x = true) ∧
    (¬ ∀ x, buggyW7Safe x = true) ∧
    (¬ ∀ x, buggyW8Safe x = true) ∧
    ∀ s, s ∈ w1ToW8Slots → ∀ c, c ∈ s.clauses → c = ClauseResult.pass :=
  ⟨bug_w1_nonmonotone_h_disproof.1,
   bug_w2_inverted_feedback_disproof.1,
   bug_w3_linear_drift_p_failure_disproof.1,
   bug_w4_static_conformal_eta0_disproof.1,
   bug_w5_unbounded_scorecaster_disproof.1,
   bug_w6_undersaturated_integrator_disproof.1,
   bug_w7_unbounded_loss_crc_disproof.1,
   bug_w8_app_d_clipping_trap_disproof.1,
   allSlotsPass_sound w1ToW8Slots all_8_bugcert_slots_pass.1⟩

end ConformalPidCert.BugInjection
