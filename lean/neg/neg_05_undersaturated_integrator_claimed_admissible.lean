/-
  neg_05_undersaturated_integrator_claimed_admissible — Negative Control (MUST FAIL with rc=1).
  Falsely claims an under-saturated integrator capped at `M=8 < b=10` satisfies `r(5) >= b`.
-/
import ConformalPidCert

open ConformalPidCert.BugInjection

theorem neg_05_false_undersaturated_admissible : buggyW6Safe witnessW6 = true := by
  decide
