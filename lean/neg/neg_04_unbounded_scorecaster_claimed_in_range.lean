/-
  neg_04_unbounded_scorecaster_claimed_in_range — Negative Control (MUST FAIL with rc=1).
  Falsely claims an unbounded scorecaster (`b=2, s=1, qhat=-4`) preserves `s' in [-b, b]`.
-/
import ConformalPidCert

open ConformalPidCert.BugInjection

theorem neg_04_false_unbounded_scorecaster_safe : buggyW5Safe witnessW5 = true := by
  decide
