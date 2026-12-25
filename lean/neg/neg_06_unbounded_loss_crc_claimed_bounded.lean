/-
  neg_06_unbounded_loss_crc_claimed_bounded — Negative Control (MUST FAIL with rc=1).
  Falsely claims an unbounded continuous loss (`L_t = 2 > 1`) obeys the Prop. 3 `+1` overshoot bound.
-/
import ConformalPidCert

open ConformalPidCert.BugInjection

theorem neg_06_false_unbounded_loss_bounded : buggyW7Safe witnessW7 = true := by
  decide
