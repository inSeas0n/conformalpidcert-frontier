/-
  neg_08_dual_tcb_vendor_gaming_claimed_valid — Negative Control (MUST FAIL with rc=1).
  Falsely claims a 10% project-owned Tier-1 breach (`10 / 100`) passes Anti-Goodhart Dual-TCB
  simply because 5,525 LOC of vendored canon dilutes the inclusive ratio to 0.18%.
-/
import ConformalPidCert

open ConformalPidCert.Spec

theorem neg_08_false_vendor_gaming_valid : dualTcbExVendorOk 10 100 = true := by
  decide
