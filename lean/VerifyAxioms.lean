/-
  VerifyAxioms — Exhaustive Axiom Audit for ALL 170 Public ConformalPidCert Theorems
  Pure-Init Lean 4.37.0: 0 Mathlib, 0 sorryAx, 0 native_decide, 0 Classical.choice, 0 Quot.sound.
  Every public theorem in ConformalPidCert.* is pinned: 18 axiom-free + 152 [propext] only.
-/
import ConformalPidCert

/-- info: 'ConformalPidCert.BugInjection.bug_w1_nonmonotone_h_disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.BugInjection.bug_w1_nonmonotone_h_disproof

/-- info: 'ConformalPidCert.BugInjection.bug_w2_inverted_feedback_disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.BugInjection.bug_w2_inverted_feedback_disproof

/-- info: 'ConformalPidCert.BugInjection.bug_w3_linear_drift_p_failure_disproof' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.BugInjection.bug_w3_linear_drift_p_failure_disproof

/-- info: 'ConformalPidCert.BugInjection.bug_w4_static_conformal_eta0_disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.BugInjection.bug_w4_static_conformal_eta0_disproof

/-- info: 'ConformalPidCert.BugInjection.bug_w5_unbounded_scorecaster_disproof' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.BugInjection.bug_w5_unbounded_scorecaster_disproof

/-- info: 'ConformalPidCert.BugInjection.bug_w6_undersaturated_integrator_disproof' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.BugInjection.bug_w6_undersaturated_integrator_disproof

/-- info: 'ConformalPidCert.BugInjection.bug_w7_unbounded_loss_crc_disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.BugInjection.bug_w7_unbounded_loss_crc_disproof

/-- info: 'ConformalPidCert.BugInjection.bug_w8_app_d_clipping_trap_disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.BugInjection.bug_w8_app_d_clipping_trap_disproof

/-- info: 'ConformalPidCert.BugInjection.all_8_bugcert_slots_pass' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.BugInjection.all_8_bugcert_slots_pass

/-- info: 'ConformalPidCert.BugInjection.all_8_bugcert_disproofs_pack' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.BugInjection.all_8_bugcert_disproofs_pack

/-- info: 'ConformalPidCert.Core.rat_zero_lt_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_zero_lt_iff

/-- info: 'ConformalPidCert.Core.rat_le_zero_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_le_zero_iff

/-- info: 'ConformalPidCert.Core.rat_lt_zero_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_lt_zero_iff

/-- info: 'ConformalPidCert.Core.rat_eqv_zero_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_eqv_zero_iff

/-- info: 'ConformalPidCert.Core.rat_ble_true_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_ble_true_iff

/-- info: 'ConformalPidCert.Core.rat_ble_false_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_ble_false_iff

/-- info: 'ConformalPidCert.Core.rat_blt_true_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_blt_true_iff

/-- info: 'ConformalPidCert.Core.rat_blt_false_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_blt_false_iff

/-- info: 'ConformalPidCert.Core.rat_beq_true_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_beq_true_iff

/-- info: 'ConformalPidCert.Core.rat_le_of_lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_le_of_lt

/-- info: 'ConformalPidCert.Core.rat_lt_irrefl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_lt_irrefl

/-- info: 'ConformalPidCert.Core.rat_lt_trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_lt_trans

/-- info: 'ConformalPidCert.Core.rat_not_le_of_lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_not_le_of_lt

/-- info: 'ConformalPidCert.Core.rat_not_lt_of_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_not_lt_of_le

/-- info: 'ConformalPidCert.Core.rat_le_or_lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_le_or_lt

/-- info: 'ConformalPidCert.Core.rat_le_of_eqv_left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_le_of_eqv_left

/-- info: 'ConformalPidCert.Core.rat_le_of_eqv_right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_le_of_eqv_right

/-- info: 'ConformalPidCert.Core.rat_lt_of_eqv_left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_lt_of_eqv_left

/-- info: 'ConformalPidCert.Core.rat_lt_of_eqv_right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_lt_of_eqv_right

/-- info: 'ConformalPidCert.Core.rat_neg_neg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_neg_neg

/-- info: 'ConformalPidCert.Core.rat_neg_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_neg_zero

/-- info: 'ConformalPidCert.Core.rat_neg_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_neg_congr

/-- info: 'ConformalPidCert.Core.rat_neg_le_neg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_neg_le_neg

/-- info: 'ConformalPidCert.Core.rat_neg_lt_neg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_neg_lt_neg

/-- info: 'ConformalPidCert.Core.rat_add_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_add_congr

/-- info: 'ConformalPidCert.Core.rat_sub_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_sub_congr

/-- info: 'ConformalPidCert.Core.rat_mul_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_mul_congr

/-- info: 'ConformalPidCert.Core.rat_add_zero' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_add_zero

/-- info: 'ConformalPidCert.Core.rat_zero_add' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_zero_add

/-- info: 'ConformalPidCert.Core.rat_add_assoc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_add_assoc

/-- info: 'ConformalPidCert.Core.rat_add_neg_self' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_add_neg_self

/-- info: 'ConformalPidCert.Core.rat_neg_add_self' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_neg_add_self

/-- info: 'ConformalPidCert.Core.rat_sub_self' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_sub_self

/-- info: 'ConformalPidCert.Core.rat_sub_zero' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_sub_zero

/-- info: 'ConformalPidCert.Core.rat_neg_add' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_neg_add

/-- info: 'ConformalPidCert.Core.rat_neg_sub' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_neg_sub

/-- info: 'ConformalPidCert.Core.rat_add_sub_cancel' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_add_sub_cancel

/-- info: 'ConformalPidCert.Core.rat_sub_add_cancel' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_sub_add_cancel

/-- info: 'ConformalPidCert.Core.rat_mul_one' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_mul_one

/-- info: 'ConformalPidCert.Core.rat_one_mul' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_one_mul

/-- info: 'ConformalPidCert.Core.rat_mul_zero' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_mul_zero

/-- info: 'ConformalPidCert.Core.rat_zero_mul' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_zero_mul

/-- info: 'ConformalPidCert.Core.rat_mul_assoc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_mul_assoc

/-- info: 'ConformalPidCert.Core.rat_mul_neg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_mul_neg

/-- info: 'ConformalPidCert.Core.rat_neg_mul' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_neg_mul

/-- info: 'ConformalPidCert.Core.rat_mul_add' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_mul_add

/-- info: 'ConformalPidCert.Core.rat_add_mul' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_add_mul

/-- info: 'ConformalPidCert.Core.rat_mul_sub' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_mul_sub

/-- info: 'ConformalPidCert.Core.rat_add_le_add_right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_add_le_add_right

/-- info: 'ConformalPidCert.Core.rat_add_le_add_left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_add_le_add_left

/-- info: 'ConformalPidCert.Core.rat_sub_le_sub' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_sub_le_sub

/-- info: 'ConformalPidCert.Core.rat_add_lt_add_right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_add_lt_add_right

/-- info: 'ConformalPidCert.Core.rat_add_lt_add_left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_add_lt_add_left

/-- info: 'ConformalPidCert.Core.rat_sub_le_sub_right_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_sub_le_sub_right_iff

/-- info: 'ConformalPidCert.Core.rat_sub_lt_sub_right_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_sub_lt_sub_right_iff

/-- info: 'ConformalPidCert.Core.rat_mul_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_mul_pos

/-- info: 'ConformalPidCert.Core.rat_mul_lt_mul_of_pos_left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_mul_lt_mul_of_pos_left

/-- info: 'ConformalPidCert.Core.rat_mul_lt_mul_of_pos_right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_mul_lt_mul_of_pos_right

/-- info: 'ConformalPidCert.Core.rat_abs_eq_self_of_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_abs_eq_self_of_nonneg

/-- info: 'ConformalPidCert.Core.rat_abs_eq_neg_of_nonpos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_abs_eq_neg_of_nonpos

/-- info: 'ConformalPidCert.Core.rat_abs_neg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_abs_neg

/-- info: 'ConformalPidCert.Core.rat_abs_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_abs_zero

/-- info: 'ConformalPidCert.Core.rat_abs_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_abs_congr

/-- info: 'ConformalPidCert.Core.rat_le_abs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_le_abs

/-- info: 'ConformalPidCert.Core.rat_neg_le_abs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_neg_le_abs

/-- info: 'ConformalPidCert.Core.rat_abs_le_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_abs_le_iff

/-- info: 'ConformalPidCert.Core.rat_abs_lt_of_bounds' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_abs_lt_of_bounds

/-- info: 'ConformalPidCert.Core.rat_divPos_den_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_divPos_den_eq

/-- info: 'ConformalPidCert.Core.rat_divPos_le_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_divPos_le_iff

/-- info: 'ConformalPidCert.Core.rat_le_divPos_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_le_divPos_iff

/-- info: 'ConformalPidCert.Core.rat_divPos_lt_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_divPos_lt_iff

/-- info: 'ConformalPidCert.Core.rat_lt_divPos_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_lt_divPos_iff

/-- info: 'ConformalPidCert.Core.rat_mul_divPos_cancel' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_mul_divPos_cancel

/-- info: 'ConformalPidCert.Core.rat_divPos_le_divPos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_divPos_le_divPos

/-- info: 'ConformalPidCert.Core.rat_divPos_neg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_divPos_neg

/-- info: 'ConformalPidCert.Core.rat_divPos_abs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_divPos_abs

/-- info: 'ConformalPidCert.Core.rat_divPos_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_divPos_congr

/-- info: 'ConformalPidCert.Core.rat_divPos_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_divPos_nonneg

/-- info: 'ConformalPidCert.Core.rat_divPos_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_divPos_pos

/-- info: 'ConformalPidCert.Core.rat_divPos_zero' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_divPos_zero

/-- info: 'ConformalPidCert.Core.rat_half_add_half' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_half_add_half

/-- info: 'ConformalPidCert.Core.rat_half_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_half_pos

/-- info: 'ConformalPidCert.Core.rat_half_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_half_nonneg

/-- info: 'ConformalPidCert.Core.rat_le_pidMax_left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_le_pidMax_left

/-- info: 'ConformalPidCert.Core.rat_le_pidMax_right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_le_pidMax_right

/-- info: 'ConformalPidCert.Core.rat_pidMin_le_left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_pidMin_le_left

/-- info: 'ConformalPidCert.Core.rat_pidMin_le_right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_pidMin_le_right

/-- info: 'ConformalPidCert.Core.rat_pidMax_le_of_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_pidMax_le_of_le

/-- info: 'ConformalPidCert.Core.rat_pidClip_in_bounds' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.rat_pidClip_in_bounds

/-- info: 'ConformalPidCert.Core.errVal_eq_zero_of_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.errVal_eq_zero_of_le

/-- info: 'ConformalPidCert.Core.errVal_eq_one_of_lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.errVal_eq_one_of_lt

/-- info: 'ConformalPidCert.Core.errVal_bounds' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.errVal_bounds

/-- info: 'ConformalPidCert.Core.errVal_shift_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.errVal_shift_eq

/-- info: 'ConformalPidCert.Core.errVal_eqv_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.errVal_eqv_congr

/-- info: 'ConformalPidCert.Core.cumSum_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.cumSum_congr

/-- info: 'ConformalPidCert.Core.cumSum_scale' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Core.cumSum_scale

/-- info: 'ConformalPidCert.Proofs.cp08_unclipped_saturation_prevents_miscoverage' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.cp08_unclipped_saturation_prevents_miscoverage

/-- info: 'ConformalPidCert.Proofs.checkPidTraceStep_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.checkPidTraceStep_sound

/-- info: 'ConformalPidCert.Proofs.certcomb_pid_trace_pair_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.certcomb_pid_trace_pair_sound

/-- info: 'ConformalPidCert.Proofs.canonical_w1_to_w8_cert_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.canonical_w1_to_w8_cert_ok

/-- info: 'ConformalPidCert.Proofs.pairwise_w1_to_w8_strictly_separated' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.pairwise_w1_to_w8_strictly_separated

/-- info: 'ConformalPidCert.Proofs.cp10_anti_goodhart_dual_tcb_dominance' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.cp10_anti_goodhart_dual_tcb_dominance

/-- info: 'ConformalPidCert.Proofs.cp10_anti_goodhart_gaming_detected' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.cp10_anti_goodhart_gaming_detected

/-- info: 'ConformalPidCert.Proofs.cp09_compositional_8class_safety' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.cp09_compositional_8class_safety

/-- info: 'ConformalPidCert.Proofs.cp09_instantiated_domain_safety' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.cp09_instantiated_domain_safety

/-- info: 'ConformalPidCert.Proofs.cp05_scorecaster_shift_invariance' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.cp05_scorecaster_shift_invariance

/-- info: 'ConformalPidCert.Proofs.cp05_scorecaster_half_open' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.cp05_scorecaster_half_open

/-- info: 'ConformalPidCert.Proofs.pid_reduces_to_shifted_integrator' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.pid_reduces_to_shifted_integrator

/-- info: 'ConformalPidCert.Proofs.thm1_conformal_pid_cum_bound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.thm1_conformal_pid_cum_bound

/-- info: 'ConformalPidCert.Proofs.thm1_conformal_pid_avg_rate' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.thm1_conformal_pid_avg_rate

/-- info: 'ConformalPidCert.Proofs.thm1_pid_eq3_eq5_reparam' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.thm1_pid_eq3_eq5_reparam

/-- info: 'ConformalPidCert.Proofs.linAlgClampedScorecaster_bounded' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.linAlgClampedScorecaster_bounded

/-- info: 'ConformalPidCert.Proofs.linAlgSumScorecaster_bounded' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.linAlgSumScorecaster_bounded

/-- info: 'ConformalPidCert.Proofs.thm1_pid_linalg_rational_pole_end_to_end' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.thm1_pid_linalg_rational_pole_end_to_end

/-- info: 'ConformalPidCert.Proofs.cp07_crc_upper_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.cp07_crc_upper_step

/-- info: 'ConformalPidCert.Proofs.cp07_crc_lower_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.cp07_crc_lower_step

/-- info: 'ConformalPidCert.Proofs.prop3_online_crc_cum_bound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.prop3_online_crc_cum_bound

/-- info: 'ConformalPidCert.Proofs.prop3_online_crc_avg_rate' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.prop3_online_crc_avg_rate

/-- info: 'ConformalPidCert.Proofs.prop3_generalizes_binary_miscoverage' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.prop3_generalizes_binary_miscoverage

/-- info: 'ConformalPidCert.Proofs.qt_unravel_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.qt_unravel_eqv

/-- info: 'ConformalPidCert.Proofs.qt_zero_init_equiv_integrator' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.qt_zero_init_equiv_integrator

/-- info: 'ConformalPidCert.Proofs.cp03_qt_linear_strict_saturation' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.cp03_qt_linear_strict_saturation

/-- info: 'ConformalPidCert.Proofs.cp03_qt_linear_saturation' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.cp03_qt_linear_saturation

/-- info: 'ConformalPidCert.Proofs.prop1_rhs_algebraic_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.prop1_rhs_algebraic_eqv

/-- info: 'ConformalPidCert.Proofs.prop1_quantile_tracker_cum_bound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.prop1_quantile_tracker_cum_bound

/-- info: 'ConformalPidCert.Proofs.prop1_quantile_tracker_avg_bound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.prop1_quantile_tracker_avg_bound

/-- info: 'ConformalPidCert.Proofs.cp04_aci_step_isomorphism' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.cp04_aci_step_isomorphism

/-- info: 'ConformalPidCert.Proofs.cp04_aci_trajectory_isomorphism' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.cp04_aci_trajectory_isomorphism

/-- info: 'ConformalPidCert.Proofs.cp04_aci_coverage_equiv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.cp04_aci_coverage_equiv

/-- info: 'ConformalPidCert.Proofs.pinball_subgrad_dichotomy' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.pinball_subgrad_dichotomy

/-- info: 'ConformalPidCert.Proofs.pinball_loss_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.pinball_loss_nonneg

/-- info: 'ConformalPidCert.Proofs.pinball_loss_eq_subgrad_mul' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.pinball_loss_eq_subgrad_mul

/-- info: 'ConformalPidCert.Proofs.hConst_admissible' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.hConst_admissible

/-- info: 'ConformalPidCert.Proofs.hLog2Int_admissible' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.hLog2Int_admissible

/-- info: 'ConformalPidCert.Proofs.isqrtAux_step_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.isqrtAux_step_ge

/-- info: 'ConformalPidCert.Proofs.isqrtAux_mono_n' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.isqrtAux_mono_n

/-- info: 'ConformalPidCert.Proofs.isqrtNat_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.isqrtNat_mono

/-- info: 'ConformalPidCert.Proofs.isqrtAux_sq_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.isqrtAux_sq_le

/-- info: 'ConformalPidCert.Proofs.isqrtNat_sq_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.isqrtNat_sq_le

/-- info: 'ConformalPidCert.Proofs.hSqrtInt_admissible' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.hSqrtInt_admissible

/-- info: 'ConformalPidCert.Proofs.hConst_sublinear' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.hConst_sublinear

/-- info: 'ConformalPidCert.Proofs.hSqrtInt_sublinear' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.hSqrtInt_sublinear

/-- info: 'ConformalPidCert.Proofs.hLog2Int_sublinear' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.hLog2Int_sublinear

/-- info: 'ConformalPidCert.Proofs.long_run_coverage_vanishes' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.long_run_coverage_vanishes

/-- info: 'ConformalPidCert.Proofs.cp01_integrator_upper_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.cp01_integrator_upper_step

/-- info: 'ConformalPidCert.Proofs.cp02_integrator_lower_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.cp02_integrator_lower_step

/-- info: 'ConformalPidCert.Proofs.cp02_integrator_lower_step_strict' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.cp02_integrator_lower_step_strict

/-- info: 'ConformalPidCert.Proofs.avg_rate_of_cum_bound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.avg_rate_of_cum_bound

/-- info: 'ConformalPidCert.Proofs.prop2_integrator_cum_bound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.prop2_integrator_cum_bound

/-- info: 'ConformalPidCert.Proofs.prop2_integrator_avg_rate' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.prop2_integrator_avg_rate

/-- info: 'ConformalPidCert.Proofs.prop2_strict_integrator_cum_bound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.prop2_strict_integrator_cum_bound

/-- info: 'ConformalPidCert.Proofs.cp06_rational_pole_saturation' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.cp06_rational_pole_saturation

/-- info: 'ConformalPidCert.Proofs.cp06_rational_pole_odd' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.cp06_rational_pole_odd

/-- info: 'ConformalPidCert.Proofs.cp06_rational_pole_zero' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.cp06_rational_pole_zero

/-- info: 'ConformalPidCert.Proofs.cp06_rational_pole_bounded' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.cp06_rational_pole_bounded

/-- info: 'ConformalPidCert.Proofs.cp06_rational_pole_sign' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.cp06_rational_pole_sign

/-- info: 'ConformalPidCert.Proofs.prop2_rational_pole_end_to_end' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Proofs.prop2_rational_pole_end_to_end

/-- info: 'ConformalPidCert.Spec.rationalPoleDenom_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.Spec.rationalPoleDenom_pos

/-- info: 'ConformalPidCert.conformalpidcert_wire_json_lf_hygiene' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.conformalpidcert_wire_json_lf_hygiene

/-- info: 'ConformalPidCert.conformalpidcert_frontier_complete_pack' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalPidCert.conformalpidcert_frontier_complete_pack
