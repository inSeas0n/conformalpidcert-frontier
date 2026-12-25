/-
  neg_07_app_d_clipped_q_claimed_covers — Negative Control (MUST FAIL with rc=1).
  Falsely claims Appendix D finite-set clipping (`q_clip_max = 5 < b = 10`) covers `s_t = 8`.
-/
import ConformalPidCert

open ConformalPidCert.BugInjection

theorem neg_07_false_app_d_clipped_covers : buggyW8Safe witnessW8 = true := by
  decide
