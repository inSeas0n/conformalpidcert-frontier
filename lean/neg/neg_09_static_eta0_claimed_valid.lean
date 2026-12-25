/-
  neg_09_static_eta0_claimed_valid — Negative Control (MUST FAIL with rc=1).
  Falsely claims static conformal (`eta = 0`, `q_static = 0`) achieves miscoverage <= alpha
  on shifted score `s = 1` (`W4`).
-/
import ConformalPidCert

open ConformalPidCert.BugInjection

theorem neg_09_false_static_eta0_valid : buggyW4Safe witnessW4 = true := by
  decide
