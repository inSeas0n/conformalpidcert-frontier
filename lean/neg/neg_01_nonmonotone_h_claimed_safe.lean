/-
  neg_01_nonmonotone_h_claimed_safe — Negative Control (MUST FAIL with rc=1).
  Falsely claims the W1 non-monotone `h` witness (`h_prev=2 > h_curr=1`) satisfies the
  Prop. 2 upper bound (`e_curr = 12/5 <= 2`).
-/
import ConformalPidCert

open ConformalPidCert.BugInjection

theorem neg_01_false_nonmonotone_h_safe : buggyW1Safe witnessW1 = true := by
  decide
