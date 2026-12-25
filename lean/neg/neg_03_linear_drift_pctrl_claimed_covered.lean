/-
  neg_03_linear_drift_pctrl_claimed_covered — Negative Control (MUST FAIL with rc=1).
  Falsely claims P-only Quantile Tracking (`eta=1/10, alpha=1/10`) covers linear drift
  `s_100 = 20` at `q_100 = 891/100`.
-/
import ConformalPidCert

open ConformalPidCert.BugInjection

theorem neg_03_false_linear_drift_covered : buggyW3Safe witnessW3 = true := by
  decide
