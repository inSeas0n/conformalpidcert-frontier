/-
  neg_02_inverted_feedback_claimed_safe — Negative Control (MUST FAIL with rc=1).
  Falsely claims the W2 inverted feedback sign witness (`e_prev = -15/8, err = 0`)
  maintains the Prop. 2 lower bound (`-83/40 >= -2`).
-/
import ConformalPidCert

open ConformalPidCert.BugInjection

theorem neg_02_false_inverted_feedback_safe : buggyW2Safe witnessW2 = true := by
  decide
