/-
  ConformalPidCert.Proofs.SaturatingIntegrator — Pillar 2 Proofs
  Certifies Proposition 2 (`prop:integrator`, `eq:integrator-error`), exact two-sided
  induction `CP01` & `CP02`, constructive admissible & sublinear envelopes (`hConst`,
  `hLog2Int`, `hSqrtInt`), constructive `eq:long-run-coverage` `o(1)` convergence, and
  exact zero-float rational-pole saturating integrator (`CP06`: `eq:saturation`, odd
  symmetry, zero-crossing, sign preservation, and boundedness).
  Pure-Init Lean 4.37.0: axioms strictly <= {propext}, 0 Mathlib, 0 sorry, 0 native_decide.
-/
import ConformalPidCert.Spec.SaturatingIntegrator

namespace ConformalPidCert.Proofs

open ConstellationCore
open ConstellationCore.RatQ
open ConformalPidCert.Core
open ConformalPidCert.Spec

/-! ### 1. Admissible Growth Envelopes (`hConst`, `hLog2Int`, `hSqrtInt`) -/

theorem hConst_admissible {b : RatQ} (hb : RatQ.le RatQ.zero b) :
    AdmissibleGrowthSpec (hConst b) :=
  ⟨fun _ => hb, fun _ => RatQ.le_refl b⟩

theorem hLog2Int_admissible : AdmissibleGrowthSpec hLog2Int := by
  constructor
  · intro t
    unfold hLog2Int
    show (0 : Int) * ((1 : Nat) : Int) ≤ ((Nat.log2 (t + 1) + 1 : Nat) : Int) * ((1 : Nat) : Int)
    rw [Int.zero_mul, Int.natCast_one, Int.mul_one]
    exact Int.natCast_nonneg _
  · intro t
    unfold hLog2Int
    have hmono : Nat.log2 (t + 1) ≤ Nat.log2 (t + 2) := by
      have h1 : t + 1 ≠ 0 := Nat.succ_ne_zero t
      have h2 : t + 2 ≠ 0 := Nat.succ_ne_zero (t + 1)
      have hpow : 2 ^ Nat.log2 (t + 1) ≤ t + 1 := (Nat.le_log2 h1).mp (Nat.le_refl _)
      exact (Nat.le_log2 h2).mpr (Nat.le_trans hpow (Nat.le_succ (t + 1)))
    show ((Nat.log2 (t + 1) + 1 : Nat) : Int) * ((1 : Nat) : Int) ≤
         ((Nat.log2 (t + 2) + 1 : Nat) : Int) * ((1 : Nat) : Int)
    rw [Int.natCast_one, Int.mul_one, Int.mul_one]
    exact Int.ofNat_le.mpr (Nat.add_le_add_right hmono 1)

theorem isqrtAux_step_ge (fuel n : Nat) : isqrtAux fuel n ≤ isqrtAux (fuel + 1) n := by
  show isqrtAux fuel n ≤
    if (isqrtAux fuel n + 1) * (isqrtAux fuel n + 1) ≤ n then isqrtAux fuel n + 1 else isqrtAux fuel n
  cases Nat.decLe ((isqrtAux fuel n + 1) * (isqrtAux fuel n + 1)) n with
  | isTrue h =>
    rw [ite_eq_left h]
    exact Nat.le_succ _
  | isFalse h =>
    rw [ite_eq_right h]
    exact Nat.le_refl _

theorem isqrtAux_mono_n : ∀ (fuel n : Nat), isqrtAux fuel n ≤ isqrtAux fuel (n + 1)
  | 0, _ => Nat.le_refl 0
  | fuel + 1, n => by
    have ih : isqrtAux fuel n ≤ isqrtAux fuel (n + 1) := isqrtAux_mono_n fuel n
    show (if (isqrtAux fuel n + 1) * (isqrtAux fuel n + 1) ≤ n
          then isqrtAux fuel n + 1 else isqrtAux fuel n) ≤
         (if (isqrtAux fuel (n + 1) + 1) * (isqrtAux fuel (n + 1) + 1) ≤ n + 1
          then isqrtAux fuel (n + 1) + 1 else isqrtAux fuel (n + 1))
    cases Nat.decEq (isqrtAux fuel n) (isqrtAux fuel (n + 1)) with
    | isTrue heq =>
      rw [← heq]
      cases Nat.decLe ((isqrtAux fuel n + 1) * (isqrtAux fuel n + 1)) n with
      | isTrue h1 =>
        have h2 : (isqrtAux fuel n + 1) * (isqrtAux fuel n + 1) ≤ n + 1 :=
          Nat.le_trans h1 (Nat.le_succ n)
        rw [ite_eq_left h1, ite_eq_left h2]
        exact Nat.le_refl _
      | isFalse h1 =>
        rw [ite_eq_right h1]
        cases Nat.decLe ((isqrtAux fuel n + 1) * (isqrtAux fuel n + 1)) (n + 1) with
        | isTrue h2 => rw [ite_eq_left h2]; exact Nat.le_succ _
        | isFalse h2 => rw [ite_eq_right h2]; exact Nat.le_refl _
    | isFalse hne =>
      have hlt : isqrtAux fuel n + 1 ≤ isqrtAux fuel (n + 1) :=
        Nat.lt_of_le_of_ne ih hne
      have hstepR : isqrtAux fuel (n + 1) ≤
          (if (isqrtAux fuel (n + 1) + 1) * (isqrtAux fuel (n + 1) + 1) ≤ n + 1
           then isqrtAux fuel (n + 1) + 1 else isqrtAux fuel (n + 1)) := by
        cases Nat.decLe ((isqrtAux fuel (n + 1) + 1) * (isqrtAux fuel (n + 1) + 1)) (n + 1) with
        | isTrue h2 => rw [ite_eq_left h2]; exact Nat.le_succ _
        | isFalse h2 => rw [ite_eq_right h2]; exact Nat.le_refl _
      cases Nat.decLe ((isqrtAux fuel n + 1) * (isqrtAux fuel n + 1)) n with
      | isTrue h1 =>
        rw [ite_eq_left h1]
        exact Nat.le_trans hlt hstepR
      | isFalse h1 =>
        rw [ite_eq_right h1]
        exact Nat.le_trans ih hstepR

theorem isqrtNat_mono (t : Nat) : isqrtNat t ≤ isqrtNat (t + 1) :=
  Nat.le_trans (isqrtAux_mono_n t t) (isqrtAux_step_ge t (t + 1))

theorem isqrtAux_sq_le : ∀ (fuel n : Nat), isqrtAux fuel n * isqrtAux fuel n ≤ n
  | 0, _ => Nat.zero_le _
  | fuel + 1, n => by
    show (if (isqrtAux fuel n + 1) * (isqrtAux fuel n + 1) ≤ n
          then isqrtAux fuel n + 1 else isqrtAux fuel n) *
         (if (isqrtAux fuel n + 1) * (isqrtAux fuel n + 1) ≤ n
          then isqrtAux fuel n + 1 else isqrtAux fuel n) ≤ n
    cases Nat.decLe ((isqrtAux fuel n + 1) * (isqrtAux fuel n + 1)) n with
    | isTrue h => rw [ite_eq_left h]; exact h
    | isFalse h => rw [ite_eq_right h]; exact isqrtAux_sq_le fuel n

theorem isqrtNat_sq_le (n : Nat) : isqrtNat n * isqrtNat n ≤ n :=
  isqrtAux_sq_le n n

theorem hSqrtInt_admissible : AdmissibleGrowthSpec hSqrtInt := by
  constructor
  · intro t
    unfold hSqrtInt
    show (0 : Int) * ((1 : Nat) : Int) ≤ ((isqrtNat t + 1 : Nat) : Int) * ((1 : Nat) : Int)
    rw [Int.zero_mul, Int.natCast_one, Int.mul_one]
    exact Int.natCast_nonneg _
  · intro t
    unfold hSqrtInt
    show ((isqrtNat t + 1 : Nat) : Int) * ((1 : Nat) : Int) ≤
         ((isqrtNat (t + 1) + 1 : Nat) : Int) * ((1 : Nat) : Int)
    rw [Int.natCast_one, Int.mul_one, Int.mul_one]
    exact Int.ofNat_le.mpr (Nat.add_le_add_right (isqrtNat_mono t) 1)

/-! ### 1b. Constructive Sublinearity (`h(T)/T → 0`) & `eq:long-run-coverage` (`o(1)`) -/

private theorem rat_ofNat_le_eps_mul_T {eps : RatQ} (heps : RatQ.lt RatQ.zero eps)
    {k T : Nat} (hkT : k * eps.den ≤ T) :
    RatQ.le (RatQ.ofInt (k : Int)) (RatQ.mul eps (RatQ.ofInt (T : Int))) := by
  have hnumPos : (0 : Int) < eps.num := RatQ.pos_num_of_zero_lt heps
  have h1le : (1 : Int) ≤ eps.num := Int.add_one_le_iff.mpr hnumPos
  show (k : Int) * ((eps.den * 1 : Nat) : Int) ≤ (eps.num * (T : Int)) * ((1 : Nat) : Int)
  rw [Nat.mul_one, Int.natCast_one, Int.mul_one]
  have hnat : (k : Int) * (eps.den : Int) ≤ (T : Int) := by
    rw [← Int.natCast_mul]
    exact Int.ofNat_le.mpr hkT
  have hTnn : (0 : Int) ≤ (T : Int) := Int.natCast_nonneg T
  have hmul := RatQ.int_mul_le_mul_of_nonneg_right h1le hTnn
  rw [Int.one_mul] at hmul
  exact Int.le_trans hnat hmul

private theorem nat_sq_le_pow2_add2 : ∀ m : Nat, m * m ≤ 2 ^ (m + 2)
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | 3 => by decide
  | k + 4 => by
    have ih := nat_sq_le_pow2_add2 (k + 3)
    have h1 : (k + 4) * (k + 4) ≤ 2 * ((k + 3) * (k + 3)) := by
      have hexp : (k + 4) * (k + 4) = (k + 3) * (k + 3) + ((k + 3) + (k + 3) + 1) := by
        show ((k + 3) + 1) * ((k + 3) + 1) = (k + 3) * (k + 3) + ((k + 3) + (k + 3) + 1)
        rw [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
        simp only [Nat.add_assoc]
      have h1le : 1 ≤ k + 3 := Nat.le_trans (by decide : 1 ≤ 3) (Nat.le_add_left 3 k)
      have h3le : 3 ≤ k + 3 := Nat.le_add_left 3 k
      have htail : (k + 3) + (k + 3) + 1 ≤ (k + 3) * (k + 3) := by
        have ha : (k + 3) + (k + 3) + 1 ≤ (k + 3) + (k + 3) + (k + 3) :=
          Nat.add_le_add_left h1le ((k + 3) + (k + 3))
        have hb : (k + 3) + (k + 3) + (k + 3) = (k + 3) * 3 := by
          rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_one]
        have hc : (k + 3) * 3 ≤ (k + 3) * (k + 3) := Nat.mul_le_mul_left (k + 3) h3le
        exact Nat.le_trans ha (Nat.le_trans (Nat.le_of_eq hb) hc)
      rw [hexp, Nat.two_mul]
      exact Nat.add_le_add_left htail ((k + 3) * (k + 3))
    exact Nat.le_trans h1 (Nat.le_trans (Nat.mul_le_mul_left 2 ih) (by
      rw [Nat.pow_succ, Nat.mul_comm]; exact Nat.le_refl _))

theorem hConst_sublinear {b : RatQ} (hb : RatQ.le RatQ.zero b) :
    SublinearGrowthSpec (hConst b) := by
  intro eps heps
  have hbnn : (0 : Int) ≤ b.num := (RatQ.zero_le_iff b).mp hb
  let k := b.num.toNat + 1
  refine ⟨k * eps.den + 1, Nat.succ_le_succ (Nat.zero_le _), ?_⟩
  intro T hT
  have hbLeK : RatQ.le b (RatQ.ofInt (k : Int)) := by
    show b.num * ((1 : Nat) : Int) ≤ (k : Int) * (b.den : Int)
    rw [Int.natCast_one, Int.mul_one]
    have hto : (b.num.toNat : Int) = b.num := Int.toNat_of_nonneg hbnn
    have hle1 : b.num ≤ (k : Int) := by
      rw [← hto]
      exact Int.ofNat_le.mpr (Nat.le_succ _)
    have hden1 : (1 : Int) ≤ (b.den : Int) := Int.ofNat_le.mpr b.den_pos
    have hknn : (0 : Int) ≤ (k : Int) := Int.natCast_nonneg k
    have hmul := RatQ.int_mul_le_mul_of_nonneg_left hden1 hknn
    rw [Int.mul_one] at hmul
    exact Int.le_trans hle1 hmul
  have hkT : k * eps.den ≤ T := Nat.le_trans (Nat.le_succ _) hT
  exact RatQ.le_trans hbLeK (rat_ofNat_le_eps_mul_T heps hkT)

theorem hSqrtInt_sublinear : SublinearGrowthSpec hSqrtInt := by
  intro eps heps
  let d := eps.den
  let M := 2 * d + 1
  refine ⟨M * M + 1, Nat.succ_le_succ (Nat.zero_le _), ?_⟩
  intro T hT
  unfold hSqrtInt
  apply rat_ofNat_le_eps_mul_T heps
  cases Nat.decLe (isqrtNat T) (2 * d) with
  | isTrue hle =>
    have h1 : (isqrtNat T + 1) * d ≤ M * d := Nat.mul_le_mul_right d (Nat.add_le_add_right hle 1)
    have h2 : d ≤ M := by
      have hd : d ≤ 2 * d := Nat.le_mul_of_pos_left d (by decide)
      exact Nat.le_trans hd (Nat.le_succ _)
    have h3 : M * d ≤ M * M := Nat.mul_le_mul_left M h2
    exact Nat.le_trans h1 (Nat.le_trans h3 (Nat.le_trans (Nat.le_succ _) hT))
  | isFalse hnot =>
    have hgt : 2 * d + 1 ≤ isqrtNat T := Nat.lt_of_not_le hnot
    have h2dLe : 2 * d ≤ isqrtNat T := Nat.le_trans (Nat.le_succ _) hgt
    have h1Le : 1 ≤ isqrtNat T := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) hgt
    have hr1 : isqrtNat T + 1 ≤ 2 * isqrtNat T := by
      rw [Nat.two_mul]
      exact Nat.add_le_add_left h1Le (isqrtNat T)
    have hmul1 : (isqrtNat T + 1) * d ≤ (2 * isqrtNat T) * d := Nat.mul_le_mul_right d hr1
    have hmul2 : (2 * isqrtNat T) * d = isqrtNat T * (2 * d) := by
      rw [Nat.mul_comm 2 (isqrtNat T), Nat.mul_assoc]
    have hmul3 : isqrtNat T * (2 * d) ≤ isqrtNat T * isqrtNat T := Nat.mul_le_mul_left (isqrtNat T) h2dLe
    rw [hmul2] at hmul1
    exact Nat.le_trans hmul1 (Nat.le_trans hmul3 (isqrtNat_sq_le T))

theorem hLog2Int_sublinear : SublinearGrowthSpec hLog2Int := by
  intro eps heps
  let d := eps.den
  let M := 8 * d + 8
  refine ⟨M * M + 1, Nat.succ_le_succ (Nat.zero_le _), ?_⟩
  intro T hT
  unfold hLog2Int
  apply rat_ofNat_le_eps_mul_T heps
  let m := Nat.log2 (T + 1)
  cases Nat.decLe m M with
  | isTrue hle =>
    have h1 : (m + 1) * d ≤ (M + 1) * d := Nat.mul_le_mul_right d (Nat.add_le_add_right hle 1)
    -- (8d + 9) * d <= (8d + 8) * (8d + 8) since d >= 1: 8d + 9 <= 8d + 9 <= 64d + 64? Even simpler:
    -- d <= 8*d <= M, wait: (M+1)*d <= M*M because M = 8d+8 >= 16 and M*M = M*(8d+8) = 8*M*d + 8*M >= (M+1)*d!
    have h2 : (M + 1) * d ≤ M * M := by
      have hMd : M * d + d ≤ M * (8 * d) + M * 8 := by
        have ha : M * d ≤ M * (8 * d) := Nat.mul_le_mul_left M (Nat.le_mul_of_pos_left d (by decide))
        have hb : d ≤ M * 8 := Nat.le_trans (Nat.le_mul_of_pos_left d (by decide))
          (Nat.le_trans (Nat.le_add_right (8 * d) 8) (Nat.le_mul_of_pos_right M (by decide)))
        exact Nat.add_le_add ha hb
      rw [Nat.add_mul, Nat.one_mul]
      rw [← Nat.mul_add] at hMd
      exact hMd
    exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_trans (Nat.le_succ _) hT))
  | isFalse hnot =>
    have hMle : M ≤ m := Nat.le_trans (Nat.le_succ M) (Nat.lt_of_not_le hnot)
    have hTpos : 1 ≤ T := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) hT
    have hpow : 2 ^ m ≤ T + 1 := (Nat.le_log2 (Nat.succ_ne_zero T)).mp (Nat.le_refl m)
    have hsq : m * m ≤ 2 ^ (m + 2) := nat_sq_le_pow2_add2 m
    have h4pow : 2 ^ (m + 2) = 4 * 2 ^ m := by
      rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm (2 ^ m) 4]
    have h8T : 4 * (T + 1) ≤ 8 * T := by
      have h2T : T + 1 ≤ 2 * T := by rw [Nat.two_mul]; exact Nat.add_le_add_left hTpos T
      have hmul := Nat.mul_le_mul_left 4 h2T
      rw [← Nat.mul_assoc] at hmul
      exact hmul
    have hmsq : m * m ≤ 8 * T := by
      rw [h4pow] at hsq
      exact Nat.le_trans hsq (Nat.le_trans (Nat.mul_le_mul_left 4 hpow) h8T)
    -- 8 * ((m + 1) * d) = 8*d*m + 8*d <= (8*d + 8) * m = M * m <= m * m <= 8 * T
    have h8dLe : 8 * d ≤ 8 * m := by
      have hdM : d ≤ M := Nat.le_trans (Nat.le_mul_of_pos_left d (by decide)) (Nat.le_add_right _ 8)
      exact Nat.mul_le_mul_left 8 (Nat.le_trans hdM hMle)
    have hlhs : 8 * ((m + 1) * d) ≤ m * m := by
      have heq1 : 8 * ((m + 1) * d) = 8 * d * m + 8 * d := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_comm m d, ← Nat.mul_assoc]
      have hstep : 8 * d * m + 8 * d ≤ 8 * d * m + 8 * m := Nat.add_le_add_left h8dLe (8 * d * m)
      have heq2 : 8 * d * m + 8 * m = M * m := by
        rw [← Nat.add_mul]
      rw [heq1]
      exact Nat.le_trans hstep (Nat.le_trans (Nat.le_of_eq heq2) (Nat.mul_le_mul_right m hMle))
    have hcomb : 8 * ((m + 1) * d) ≤ 8 * T := Nat.le_trans hlhs hmsq
    exact Nat.le_of_mul_le_mul_left hcomb (by decide)

/-- Constructive `eq:long-run-coverage` (`o(1)` convergence): whenever `|E_T| ≤ c·h(T) + 1`
    with `c > 0` and `SublinearGrowthSpec h`, for every `eps > 0` there exists `N ≥ 1` such that
    `|E_T / T| ≤ eps` for all `T ≥ N`. -/
theorem long_run_coverage_vanishes
    {e h : Nat → RatQ} {c : RatQ}
    (hc : RatQ.lt RatQ.zero c)
    (hSub : SublinearGrowthSpec h)
    (hCum : CumulativeErrorBoundSpec e c h) :
    ∀ eps : RatQ, RatQ.lt RatQ.zero eps →
      ∃ N : Nat, 1 ≤ N ∧
        ∀ (T : Nat) (hT : RatQ.lt RatQ.zero (RatQ.ofInt (T : Int))),
          N ≤ T →
          RatQ.le (RatQ.abs (RatQ.divPos (e T) (RatQ.ofInt (T : Int)) hT)) eps := by
  intro eps heps
  let halfEps := halfRat eps
  have hHalfPos : RatQ.lt RatQ.zero halfEps := rat_half_pos heps
  let epsC := RatQ.divPos halfEps c hc
  have hEpsCPos : RatQ.lt RatQ.zero epsC := rat_divPos_pos hHalfPos hc
  obtain ⟨N1, hN1pos, hN1⟩ := hSub epsC hEpsCPos
  let N2 := halfEps.den + 1
  let N := Nat.max N1 N2
  refine ⟨N, Nat.le_trans hN1pos (Nat.le_max_left N1 N2), ?_⟩
  intro T hT hNT
  have hT1 : N1 ≤ T := Nat.le_trans (Nat.le_max_left N1 N2) hNT
  have hT2 : N2 ≤ T := Nat.le_trans (Nat.le_max_right N1 N2) hNT
  have hhT : RatQ.le (h T) (RatQ.mul epsC (RatQ.ofInt (T : Int))) := hN1 T hT1
  have hch : RatQ.le (RatQ.mul c (h T)) (RatQ.mul halfEps (RatQ.ofInt (T : Int))) := by
    have hm := RatQ.mul_le_mul_of_nonneg_left hhT (rat_le_of_lt hc)
    have heqv : RatQ.eqv (RatQ.mul c (RatQ.mul epsC (RatQ.ofInt (T : Int))))
                         (RatQ.mul halfEps (RatQ.ofInt (T : Int))) := by
      have ha := RatQ.eqv_symm (rat_mul_assoc c epsC (RatQ.ofInt (T : Int)))
      have hb := rat_mul_congr
        (RatQ.eqv_trans (RatQ.mul_comm_eqv c epsC) (rat_mul_divPos_cancel halfEps c hc))
        (RatQ.eqv_refl (RatQ.ofInt (T : Int)))
      exact RatQ.eqv_trans ha hb
    exact rat_le_of_eqv_right hm heqv
  have h1le : RatQ.le RatQ.one (RatQ.mul halfEps (RatQ.ofInt (T : Int))) := by
    have hdT : 1 * halfEps.den ≤ T := by
      rw [Nat.one_mul]
      exact Nat.le_trans (Nat.le_succ halfEps.den) hT2
    exact rat_ofNat_le_eps_mul_T hHalfPos hdT
  have hsum : RatQ.le (RatQ.add (RatQ.mul c (h T)) RatQ.one)
                      (RatQ.mul eps (RatQ.ofInt (T : Int))) := by
    have ha := RatQ.add_le_add hch h1le
    have heqv : RatQ.eqv
        (RatQ.add (RatQ.mul halfEps (RatQ.ofInt (T : Int))) (RatQ.mul halfEps (RatQ.ofInt (T : Int))))
        (RatQ.mul eps (RatQ.ofInt (T : Int))) :=
      RatQ.eqv_trans (RatQ.eqv_symm (rat_add_mul halfEps halfEps (RatQ.ofInt (T : Int))))
        (rat_mul_congr (rat_half_add_half eps) (RatQ.eqv_refl (RatQ.ofInt (T : Int))))
    exact rat_le_of_eqv_right ha heqv
  have hbound := RatQ.le_trans (hCum T) hsum
  have hdiv : RatQ.le (RatQ.divPos (RatQ.abs (e T)) (RatQ.ofInt (T : Int)) hT) eps := by
    rw [rat_divPos_le_iff]
    exact hbound
  exact rat_le_of_eqv_left (rat_divPos_abs (e T) (RatQ.ofInt (T : Int)) hT) hdiv

/-! ### 2. `CP01` & `CP02`: Exact Two-Sided Inductive Steps (`Prop. 2`) -/

/-- `CP01` (Prop. 2 Upper Step): if `E_{t-1} ≤ c·h_{prev} + 1`, upper saturation holds,
    `s_t ≤ b`, `0 < α < 1`, and `h_{prev} ≤ h_{curr}`, then `E_t ≤ c·h_{curr} + 1`. -/
theorem cp01_integrator_upper_step
    {alpha b c hPrev hCurr ePrev s q : RatQ}
    (hAlphaPos : RatQ.lt RatQ.zero alpha)
    (hcPos : RatQ.le RatQ.zero c)
    (hMono : RatQ.le hPrev hCurr)
    (hsHi : RatQ.le s b)
    (hePrev : RatQ.le ePrev (RatQ.add (RatQ.mul c hPrev) RatQ.one))
    (hSatUp : RatQ.lt (RatQ.mul c hPrev) ePrev → RatQ.le b q) :
    RatQ.le (RatQ.add ePrev (RatQ.sub (errVal s q) alpha))
            (RatQ.add (RatQ.mul c hCurr) RatQ.one) := by
  have hchMono : RatQ.le (RatQ.mul c hPrev) (RatQ.mul c hCurr) :=
    RatQ.mul_le_mul_of_nonneg_left hMono hcPos
  have hnegAlpha : RatQ.le (RatQ.neg alpha) RatQ.zero := by
    have h1 := rat_neg_le_neg (rat_le_of_lt hAlphaPos)
    exact rat_le_of_eqv_right h1 rat_neg_zero
  cases rat_le_or_lt ePrev (RatQ.mul c hPrev) with
  | inl hle =>
    have herr1 : RatQ.le (errVal s q) RatQ.one := (errVal_bounds s q).2
    have hstep : RatQ.le (RatQ.sub (errVal s q) alpha) RatQ.one := by
      have h1 := RatQ.add_le_add herr1 hnegAlpha
      exact rat_le_of_eqv_right h1 (rat_add_zero RatQ.one)
    exact RatQ.le_trans (RatQ.add_le_add hle hstep) (rat_add_le_add_right RatQ.one hchMono)
  | inr hgt =>
    have hbq : RatQ.le b q := hSatUp hgt
    have hsq : RatQ.le s q := RatQ.le_trans hsHi hbq
    have herr0 : errVal s q = RatQ.zero := errVal_eq_zero_of_le hsq
    rw [herr0]
    have hstep0 : RatQ.le (RatQ.sub RatQ.zero alpha) RatQ.zero := by
      have h1 := RatQ.add_le_add (RatQ.le_refl RatQ.zero) hnegAlpha
      exact rat_le_of_eqv_right h1 (rat_add_zero RatQ.zero)
    have hdec : RatQ.le (RatQ.add ePrev (RatQ.sub RatQ.zero alpha)) ePrev :=
      rat_le_of_eqv_right (rat_add_le_add_left ePrev hstep0) (rat_add_zero ePrev)
    exact RatQ.le_trans hdec (RatQ.le_trans hePrev (rat_add_le_add_right RatQ.one hchMono))

/-- `CP02` (Prop. 2 Lower Step, half-open `s ∈ (-b, b]`): if `-(c·h_{prev} + 1) ≤ E_{t-1}`,
    lower saturation `E_{t-1} < -c·h_{prev} ⇒ q ≤ -b` holds, `-b < s`, `0 < α < 1`, and
    `h_{prev} ≤ h_{curr}`, then `-(c·h_{curr} + 1) ≤ E_t`. -/
theorem cp02_integrator_lower_step
    {alpha b c hPrev hCurr ePrev s q : RatQ}
    (hAlphaLt1 : RatQ.lt alpha RatQ.one)
    (hcPos : RatQ.le RatQ.zero c)
    (hMono : RatQ.le hPrev hCurr)
    (hsLo : RatQ.lt (RatQ.neg b) s)
    (hePrev : RatQ.le (RatQ.neg (RatQ.add (RatQ.mul c hPrev) RatQ.one)) ePrev)
    (hSatLo : RatQ.lt ePrev (RatQ.neg (RatQ.mul c hPrev)) → RatQ.le q (RatQ.neg b)) :
    RatQ.le (RatQ.neg (RatQ.add (RatQ.mul c hCurr) RatQ.one))
            (RatQ.add ePrev (RatQ.sub (errVal s q) alpha)) := by
  have hchMono : RatQ.le (RatQ.mul c hPrev) (RatQ.mul c hCurr) :=
    RatQ.mul_le_mul_of_nonneg_left hMono hcPos
  have hboundMono : RatQ.le (RatQ.neg (RatQ.add (RatQ.mul c hCurr) RatQ.one))
                            (RatQ.neg (RatQ.add (RatQ.mul c hPrev) RatQ.one)) :=
    rat_neg_le_neg (rat_add_le_add_right RatQ.one hchMono)
  cases rat_le_or_lt (RatQ.neg (RatQ.mul c hPrev)) ePrev with
  | inl hge =>
    have herr0 : RatQ.le RatQ.zero (errVal s q) := (errVal_bounds s q).1
    have hneg1Le : RatQ.le (RatQ.neg RatQ.one) (RatQ.neg alpha) :=
      rat_neg_le_neg (rat_le_of_lt hAlphaLt1)
    have hstep : RatQ.le (RatQ.neg RatQ.one) (RatQ.sub (errVal s q) alpha) :=
      rat_le_of_eqv_left (RatQ.eqv_symm (rat_zero_add (RatQ.neg RatQ.one)))
        (RatQ.add_le_add herr0 hneg1Le)
    have hsum := RatQ.add_le_add hge hstep
    have heq := rat_neg_add (RatQ.mul c hPrev) RatQ.one
    exact RatQ.le_trans hboundMono (rat_le_of_eqv_left heq hsum)
  | inr hlt =>
    have hqb : RatQ.le q (RatQ.neg b) := hSatLo hlt
    have hqs : RatQ.lt q s := RatQ.lt_of_le_of_lt hqb hsLo
    have herr1 : errVal s q = RatQ.one := errVal_eq_one_of_lt hqs
    rw [herr1]
    have hstepPos : RatQ.le RatQ.zero (RatQ.sub RatQ.one alpha) := by
      have h1 := rat_add_le_add_right (RatQ.neg alpha) (rat_le_of_lt hAlphaLt1)
      exact rat_le_of_eqv_left (RatQ.eqv_symm (rat_add_neg_self alpha)) h1
    have hinc : RatQ.le ePrev (RatQ.add ePrev (RatQ.sub RatQ.one alpha)) :=
      rat_le_of_eqv_left (RatQ.eqv_symm (rat_add_zero ePrev)) (rat_add_le_add_left ePrev hstepPos)
    exact RatQ.le_trans hboundMono (RatQ.le_trans hePrev hinc)

/-- `CP02` strict lower saturation variant for closed scores `s ∈ [-b, b]`. -/
theorem cp02_integrator_lower_step_strict
    {alpha b c hPrev hCurr ePrev s q : RatQ}
    (hAlphaLt1 : RatQ.lt alpha RatQ.one)
    (hcPos : RatQ.le RatQ.zero c)
    (hMono : RatQ.le hPrev hCurr)
    (hsLo : RatQ.le (RatQ.neg b) s)
    (hePrev : RatQ.le (RatQ.neg (RatQ.add (RatQ.mul c hPrev) RatQ.one)) ePrev)
    (hSatLo : RatQ.lt ePrev (RatQ.neg (RatQ.mul c hPrev)) → RatQ.lt q (RatQ.neg b)) :
    RatQ.le (RatQ.neg (RatQ.add (RatQ.mul c hCurr) RatQ.one))
            (RatQ.add ePrev (RatQ.sub (errVal s q) alpha)) := by
  have hchMono : RatQ.le (RatQ.mul c hPrev) (RatQ.mul c hCurr) :=
    RatQ.mul_le_mul_of_nonneg_left hMono hcPos
  have hboundMono : RatQ.le (RatQ.neg (RatQ.add (RatQ.mul c hCurr) RatQ.one))
                            (RatQ.neg (RatQ.add (RatQ.mul c hPrev) RatQ.one)) :=
    rat_neg_le_neg (rat_add_le_add_right RatQ.one hchMono)
  cases rat_le_or_lt (RatQ.neg (RatQ.mul c hPrev)) ePrev with
  | inl hge =>
    have herr0 : RatQ.le RatQ.zero (errVal s q) := (errVal_bounds s q).1
    have hneg1Le : RatQ.le (RatQ.neg RatQ.one) (RatQ.neg alpha) :=
      rat_neg_le_neg (rat_le_of_lt hAlphaLt1)
    have hstep : RatQ.le (RatQ.neg RatQ.one) (RatQ.sub (errVal s q) alpha) :=
      rat_le_of_eqv_left (RatQ.eqv_symm (rat_zero_add (RatQ.neg RatQ.one)))
        (RatQ.add_le_add herr0 hneg1Le)
    have hsum := RatQ.add_le_add hge hstep
    exact RatQ.le_trans hboundMono (rat_le_of_eqv_left (rat_neg_add (RatQ.mul c hPrev) RatQ.one) hsum)
  | inr hlt =>
    have hqb : RatQ.lt q (RatQ.neg b) := hSatLo hlt
    have hqs : RatQ.lt q s := RatQ.lt_of_lt_of_le hqb hsLo
    have herr1 : errVal s q = RatQ.one := errVal_eq_one_of_lt hqs
    rw [herr1]
    have hstepPos : RatQ.le RatQ.zero (RatQ.sub RatQ.one alpha) := by
      have h1 := rat_add_le_add_right (RatQ.neg alpha) (rat_le_of_lt hAlphaLt1)
      exact rat_le_of_eqv_left (RatQ.eqv_symm (rat_add_neg_self alpha)) h1
    have hinc : RatQ.le ePrev (RatQ.add ePrev (RatQ.sub RatQ.one alpha)) :=
      rat_le_of_eqv_left (RatQ.eqv_symm (rat_add_zero ePrev)) (rat_add_le_add_left ePrev hstepPos)
    exact RatQ.le_trans hboundMono (RatQ.le_trans hePrev hinc)

/-! ### 3. Full Proposition 2 Induction & Long-Run Coverage Rate (`eq:integrator-error`) -/

theorem avg_rate_of_cum_bound {e : Nat → RatQ} {c : RatQ} {h : Nat → RatQ}
    (hcum : CumulativeErrorBoundSpec e c h) :
    AvgErrorRateSpec e c h := by
  intro T hT
  have h1 := rat_divPos_le_divPos hT (hcum T)
  exact rat_le_of_eqv_left (rat_divPos_abs (e T) (RatQ.ofInt (T : Int)) hT) h1

/-- **Proposition 2 (Cumulative Two-Sided Bound, `prop:integrator`)**:
    For any score sequence `s_t ∈ (-b, b]`, admissible `h`, saturation function `r_t`,
    and `0 < α < 1`, `|E_T| ≤ c·h(T) + 1` holds deterministically for every `T : Nat`. -/
theorem prop2_integrator_cum_bound
    (r : Nat → RatQ → RatQ) (s : Nat → RatQ) (h : Nat → RatQ)
    (alpha b c q0 : RatQ)
    (hAlphaPos : RatQ.lt RatQ.zero alpha)
    (hAlphaLt1 : RatQ.lt alpha RatQ.one)
    (hcPos : RatQ.le RatQ.zero c)
    (hAdm : AdmissibleGrowthSpec h)
    (hSat : SaturationSpec r b c h)
    (hs : ∀ t, BoundedHalfOpenSpec b (s t)) :
    CumulativeErrorBoundSpec (integratorCumErr r s alpha q0) c h := by
  intro t
  induction t with
  | zero =>
    unfold integratorCumErr integratorTrajectory
    rw [rat_abs_zero]
    have hch0 : RatQ.le RatQ.zero (RatQ.mul c (h 0)) := RatQ.mul_nonneg hcPos (hAdm.1 0)
    have h01 : RatQ.le RatQ.zero RatQ.one := by decide
    have hsum := RatQ.add_le_add hch0 h01
    exact rat_le_of_eqv_left (RatQ.eqv_symm (rat_add_zero RatQ.zero)) hsum
  | succ k ih =>
    have ⟨ihLo, ihHi⟩ := (rat_abs_le_iff _ _).mp ih
    rw [rat_abs_le_iff]
    unfold integratorCumErr integratorTrajectory
    dsimp only
    constructor
    · refine cp02_integrator_lower_step hAlphaLt1 hcPos (hAdm.2 k) (hs k).1 ihLo ?_
      intro hlt
      cases k with
      | zero =>
        exfalso
        have hch0 : RatQ.le RatQ.zero (RatQ.mul c (h 0)) := RatQ.mul_nonneg hcPos (hAdm.1 0)
        have hneg : RatQ.le (RatQ.neg (RatQ.mul c (h 0))) RatQ.zero :=
          rat_le_of_eqv_right (rat_neg_le_neg hch0) rat_neg_zero
        exact rat_not_lt_of_le hneg hlt
      | succ m =>
        exact hSat.2 (m + 1) (integratorTrajectory r s alpha q0 (m + 1)).2 (rat_le_of_lt hlt)
    · refine cp01_integrator_upper_step hAlphaPos hcPos (hAdm.2 k) (hs k).2 ihHi ?_
      intro hgt
      cases k with
      | zero =>
        exfalso
        have hch0 : RatQ.le RatQ.zero (RatQ.mul c (h 0)) := RatQ.mul_nonneg hcPos (hAdm.1 0)
        exact rat_not_lt_of_le hch0 hgt
      | succ m =>
        exact hSat.1 (m + 1) (integratorTrajectory r s alpha q0 (m + 1)).2 (rat_le_of_lt hgt)

/-- **Proposition 2 (Long-Run Coverage Rate `eq:integrator-error`)**:
    `|E_T / T| ≤ (c·h(T) + 1) / T` for all `T ≥ 1`. -/
theorem prop2_integrator_avg_rate
    (r : Nat → RatQ → RatQ) (s : Nat → RatQ) (h : Nat → RatQ)
    (alpha b c q0 : RatQ)
    (hAlphaPos : RatQ.lt RatQ.zero alpha)
    (hAlphaLt1 : RatQ.lt alpha RatQ.one)
    (hcPos : RatQ.le RatQ.zero c)
    (hAdm : AdmissibleGrowthSpec h)
    (hSat : SaturationSpec r b c h)
    (hs : ∀ t, BoundedHalfOpenSpec b (s t)) :
    AvgErrorRateSpec (integratorCumErr r s alpha q0) c h :=
  avg_rate_of_cum_bound
    (prop2_integrator_cum_bound r s h alpha b c q0 hAlphaPos hAlphaLt1 hcPos hAdm hSat hs)

/-- **Proposition 2 (Closed-Interval `[-b, b]` Variant under `StrictSaturationSpec`)**:
    Used directly by Proposition 1 (`r_t(x) = η·x`). -/
theorem prop2_strict_integrator_cum_bound
    (r : Nat → RatQ → RatQ) (s : Nat → RatQ) (h : Nat → RatQ)
    (alpha b c q0 : RatQ)
    (hAlphaPos : RatQ.lt RatQ.zero alpha)
    (hAlphaLt1 : RatQ.lt alpha RatQ.one)
    (hcPos : RatQ.le RatQ.zero c)
    (hAdm : AdmissibleGrowthSpec h)
    (hSat : StrictSaturationSpec r b c h)
    (hs : ∀ t, BoundedClosedSpec b (s t)) :
    CumulativeErrorBoundSpec (integratorCumErr r s alpha q0) c h := by
  intro t
  induction t with
  | zero =>
    unfold integratorCumErr integratorTrajectory
    rw [rat_abs_zero]
    have hch0 : RatQ.le RatQ.zero (RatQ.mul c (h 0)) := RatQ.mul_nonneg hcPos (hAdm.1 0)
    have h01 : RatQ.le RatQ.zero RatQ.one := by decide
    exact rat_le_of_eqv_left (RatQ.eqv_symm (rat_add_zero RatQ.zero)) (RatQ.add_le_add hch0 h01)
  | succ k ih =>
    have ⟨ihLo, ihHi⟩ := (rat_abs_le_iff _ _).mp ih
    rw [rat_abs_le_iff]
    unfold integratorCumErr integratorTrajectory
    dsimp only
    constructor
    · refine cp02_integrator_lower_step_strict hAlphaLt1 hcPos (hAdm.2 k) (hs k).1 ihLo ?_
      intro hlt
      cases k with
      | zero =>
        exfalso
        have hch0 : RatQ.le RatQ.zero (RatQ.mul c (h 0)) := RatQ.mul_nonneg hcPos (hAdm.1 0)
        have hneg : RatQ.le (RatQ.neg (RatQ.mul c (h 0))) RatQ.zero :=
          rat_le_of_eqv_right (rat_neg_le_neg hch0) rat_neg_zero
        exact rat_not_lt_of_le hneg hlt
      | succ m =>
        exact hSat.2 (m + 1) (integratorTrajectory r s alpha q0 (m + 1)).2 hlt
    · refine cp01_integrator_upper_step hAlphaPos hcPos (hAdm.2 k) (hs k).2 ihHi ?_
      intro hgt
      cases k with
      | zero =>
        exfalso
        have hch0 : RatQ.le RatQ.zero (RatQ.mul c (h 0)) := RatQ.mul_nonneg hcPos (hAdm.1 0)
        exact rat_not_lt_of_le hch0 hgt
      | succ m =>
        exact hSat.1 (m + 1) (integratorTrajectory r s alpha q0 (m + 1)).2 hgt

/-! ### 4. `CP06`: Exact Zero-Float Rational-Pole Saturating Integrator (`Sec. 2.2`) -/

/-- `CP06` (Saturation): `rationalPoleFn` satisfies `eq:saturation` (`SaturationSpec`) without floats. -/
theorem cp06_rational_pole_saturation
    (b c : RatQ) (h : Nat → RatQ)
    (hcap : ∀ t, RatQ.lt RatQ.zero (RatQ.mul c (h t))) :
    SaturationSpec (rationalPoleFn b c h hcap) b c h := by
  constructor
  · intro t x hge
    unfold rationalPoleFn rationalPoleIntegrator
    rw [dite_eq_left hge]
    exact RatQ.le_refl b
  · intro t x hle
    unfold rationalPoleFn rationalPoleIntegrator
    have hnotHi : ¬ RatQ.le (RatQ.mul c (h t)) x := by
      intro hge
      have hcapPos := hcap t
      have hnegLt : RatQ.lt (RatQ.neg (RatQ.mul c (h t))) (RatQ.mul c (h t)) :=
        rat_lt_trans
          (rat_lt_of_eqv_right (rat_neg_lt_neg hcapPos) rat_neg_zero)
          hcapPos
      exact rat_not_le_of_lt hnegLt (RatQ.le_trans hge hle)
    rw [dite_eq_right hnotHi, dite_eq_left hle]
    exact RatQ.le_refl (RatQ.neg b)

/-- `CP06` (Odd Symmetry): `r(-x) = -r(x)` identically on all rationals. -/
theorem cp06_rational_pole_odd (b cap x : RatQ) (hcap : RatQ.lt RatQ.zero cap) :
    RatQ.eqv (rationalPoleIntegrator b cap (RatQ.neg x) hcap)
             (RatQ.neg (rationalPoleIntegrator b cap x hcap)) := by
  have hnegLtCap : RatQ.lt (RatQ.neg cap) cap :=
    rat_lt_trans (rat_lt_of_eqv_right (rat_neg_lt_neg hcap) rat_neg_zero) hcap
  unfold rationalPoleIntegrator
  cases (inferInstance : Decidable (RatQ.le cap x)) with
  | isTrue hhi =>
    rw [dite_eq_left hhi]
    have hnegLe : RatQ.le (RatQ.neg x) (RatQ.neg cap) := rat_neg_le_neg hhi
    have hnotCapNeg : ¬ RatQ.le cap (RatQ.neg x) := by
      intro h
      exact rat_not_le_of_lt hnegLtCap (RatQ.le_trans h hnegLe)
    rw [dite_eq_right hnotCapNeg, dite_eq_left hnegLe]
    exact RatQ.eqv_refl (RatQ.neg b)
  | isFalse hhi =>
    rw [dite_eq_right hhi]
    cases (inferInstance : Decidable (RatQ.le x (RatQ.neg cap))) with
    | isTrue hlo =>
      rw [dite_eq_left hlo]
      have hcapNegX : RatQ.le cap (RatQ.neg x) := by
        have h1 := rat_neg_le_neg hlo
        rw [rat_neg_neg] at h1
        exact h1
      rw [dite_eq_left hcapNegX, rat_neg_neg]
      exact RatQ.eqv_refl b
    | isFalse hlo =>
      rw [dite_eq_right hlo]
      have hnotCapNegX : ¬ RatQ.le cap (RatQ.neg x) := by
        intro h
        have h1 := rat_neg_le_neg h
        rw [rat_neg_neg] at h1
        exact hlo h1
      have hnotNegXLo : ¬ RatQ.le (RatQ.neg x) (RatQ.neg cap) := by
        intro h
        have h1 := rat_neg_le_neg h
        rw [rat_neg_neg, rat_neg_neg] at h1
        exact hhi h1
      rw [dite_eq_right hnotCapNegX, dite_eq_right hnotNegXLo]
      have hdenEq : RatQ.eqv (rationalPoleDenom cap (RatQ.neg x)) (rationalPoleDenom cap x) := by
        unfold rationalPoleDenom
        rw [rat_abs_neg]
        exact RatQ.eqv_refl _
      have hnumEq : RatQ.eqv (RatQ.mul b (RatQ.neg x)) (RatQ.neg (RatQ.mul b x)) :=
        rat_mul_neg b x
      have h1 := rat_divPos_congr hnumEq hdenEq
        (rationalPoleDenom_pos hcap hnotCapNegX hnotNegXLo)
        (rationalPoleDenom_pos hcap hhi hlo)
      exact RatQ.eqv_trans h1 (rat_divPos_neg (RatQ.mul b x) (rationalPoleDenom cap x) _)

/-- `CP06` (Zero-Crossing): `r(0) = 0`. -/
theorem cp06_rational_pole_zero (b cap : RatQ) (hcap : RatQ.lt RatQ.zero cap) :
    RatQ.eqv (rationalPoleIntegrator b cap RatQ.zero hcap) RatQ.zero := by
  unfold rationalPoleIntegrator
  have hnotHi : ¬ RatQ.le cap RatQ.zero := rat_not_le_of_lt hcap
  have hnotLo : ¬ RatQ.le RatQ.zero (RatQ.neg cap) := by
    have hnegLt0 : RatQ.lt (RatQ.neg cap) RatQ.zero :=
      rat_lt_of_eqv_right (rat_neg_lt_neg hcap) rat_neg_zero
    exact rat_not_le_of_lt hnegLt0
  rw [dite_eq_right hnotHi, dite_eq_right hnotLo]
  have hnum0 : RatQ.eqv (RatQ.mul b RatQ.zero) RatQ.zero := rat_mul_zero b
  have hden := rationalPoleDenom_pos hcap hnotHi hnotLo
  exact RatQ.eqv_trans
    (rat_divPos_congr hnum0 (RatQ.eqv_refl _) hden hden)
    (rat_divPos_zero _ hden)

/-- `CP06` (Boundedness): `|r(x)| ≤ b` for all `x`, `b ≥ 0`, `cap > 0`. -/
theorem cp06_rational_pole_bounded (b cap x : RatQ)
    (hb : RatQ.le RatQ.zero b) (hcap : RatQ.lt RatQ.zero cap) :
    BoundedClosedSpec b (rationalPoleIntegrator b cap x hcap) := by
  unfold BoundedClosedSpec
  rw [← rat_abs_le_iff]
  unfold rationalPoleIntegrator
  cases (inferInstance : Decidable (RatQ.le cap x)) with
  | isTrue hhi =>
    rw [dite_eq_left hhi]
    exact RatQ.le_of_eqv (rat_abs_eq_self_of_nonneg hb)
  | isFalse hhi =>
    rw [dite_eq_right hhi]
    cases (inferInstance : Decidable (RatQ.le x (RatQ.neg cap))) with
    | isTrue hlo =>
      rw [dite_eq_left hlo, rat_abs_neg]
      exact RatQ.le_of_eqv (rat_abs_eq_self_of_nonneg hb)
    | isFalse hlo =>
      rw [dite_eq_right hlo]
      have hden := rationalPoleDenom_pos hcap hhi hlo
      have hxlt : RatQ.lt x cap := by
        cases rat_le_or_lt cap x with
        | inl h => exact False.elim (hhi h)
        | inr h => exact h
      have hnegxlt : RatQ.lt (RatQ.neg cap) x := by
        cases rat_le_or_lt x (RatQ.neg cap) with
        | inl h => exact False.elim (hlo h)
        | inr h => exact h
      have habsLeCap : RatQ.le (RatQ.abs x) cap := rat_le_of_lt (rat_abs_lt_of_bounds hnegxlt hxlt)
      -- |x| ≤ cap ⇒ |x| ≤ 2·cap - |x|
      have h2abs : RatQ.le (RatQ.add (RatQ.abs x) (RatQ.abs x)) (RatQ.add cap cap) :=
        RatQ.add_le_add habsLeCap habsLeCap
      have habsLeDen : RatQ.le (RatQ.abs x) (rationalPoleDenom cap x) := by
        unfold rationalPoleDenom
        have h1 := rat_add_le_add_right (RatQ.neg (RatQ.abs x)) h2abs
        exact rat_le_of_eqv_left (RatQ.eqv_symm (rat_sub_add_cancel (RatQ.abs x) (RatQ.abs x))) h1
      have hprodLe : RatQ.le (RatQ.mul b (RatQ.abs x)) (RatQ.mul b (rationalPoleDenom cap x)) :=
        RatQ.mul_le_mul_of_nonneg_left habsLeDen hb
      have habsMul : RatQ.eqv (RatQ.abs (RatQ.mul b x)) (RatQ.mul b (RatQ.abs x)) := by
        have hbnn : (0 : Int) ≤ b.num := (RatQ.zero_le_iff b).mp hb
        show ((b.num * x.num).natAbs : Int) * ((b.den * x.den : Nat) : Int) =
             (b.num * (x.num.natAbs : Int)) * ((b.den * x.den : Nat) : Int)
        rw [Int.natAbs_mul, Int.natCast_mul, Int.natAbs_of_nonneg hbnn]
      have hdivLe : RatQ.le (RatQ.divPos (RatQ.abs (RatQ.mul b x)) (rationalPoleDenom cap x) hden) b := by
        rw [rat_divPos_le_iff]
        exact rat_le_of_eqv_left habsMul hprodLe
      exact rat_le_of_eqv_left (rat_divPos_abs (RatQ.mul b x) (rationalPoleDenom cap x) hden) hdivLe

/-- `CP06` (Sign Preservation): `x ≥ 0 ⇒ r(x) ≥ 0` and `x ≤ 0 ⇒ r(x) ≤ 0`. -/
theorem cp06_rational_pole_sign (b cap x : RatQ)
    (hb : RatQ.le RatQ.zero b) (hcap : RatQ.lt RatQ.zero cap) :
    (RatQ.le RatQ.zero x → RatQ.le RatQ.zero (rationalPoleIntegrator b cap x hcap)) ∧
    (RatQ.le x RatQ.zero → RatQ.le (rationalPoleIntegrator b cap x hcap) RatQ.zero) := by
  constructor
  · intro hx
    unfold rationalPoleIntegrator
    cases (inferInstance : Decidable (RatQ.le cap x)) with
    | isTrue hhi => rw [dite_eq_left hhi]; exact hb
    | isFalse hhi =>
      rw [dite_eq_right hhi]
      cases (inferInstance : Decidable (RatQ.le x (RatQ.neg cap))) with
      | isTrue hlo =>
        exfalso
        have hnegLt0 : RatQ.lt (RatQ.neg cap) RatQ.zero :=
          rat_lt_of_eqv_right (rat_neg_lt_neg hcap) rat_neg_zero
        exact rat_not_le_of_lt hnegLt0 (RatQ.le_trans hx hlo)
      | isFalse hlo =>
        rw [dite_eq_right hlo]
        exact rat_divPos_nonneg (RatQ.mul_nonneg hb hx) (rationalPoleDenom_pos hcap hhi hlo)
  · intro hx
    have hnegX : RatQ.le RatQ.zero (RatQ.neg x) :=
      rat_le_of_eqv_left (RatQ.eqv_symm rat_neg_zero) (rat_neg_le_neg hx)
    have hpos : RatQ.le RatQ.zero (rationalPoleIntegrator b cap (RatQ.neg x) hcap) := by
      unfold rationalPoleIntegrator
      cases (inferInstance : Decidable (RatQ.le cap (RatQ.neg x))) with
      | isTrue hhi => rw [dite_eq_left hhi]; exact hb
      | isFalse hhi =>
        rw [dite_eq_right hhi]
        cases (inferInstance : Decidable (RatQ.le (RatQ.neg x) (RatQ.neg cap))) with
        | isTrue hlo =>
          exfalso
          have hnegLt0 : RatQ.lt (RatQ.neg cap) RatQ.zero :=
            rat_lt_of_eqv_right (rat_neg_lt_neg hcap) rat_neg_zero
          exact rat_not_le_of_lt hnegLt0 (RatQ.le_trans hnegX hlo)
        | isFalse hlo =>
          rw [dite_eq_right hlo]
          exact rat_divPos_nonneg (RatQ.mul_nonneg hb hnegX) (rationalPoleDenom_pos hcap hhi hlo)
    have hodd := cp06_rational_pole_odd b cap x hcap
    have hnegR : RatQ.le RatQ.zero (RatQ.neg (rationalPoleIntegrator b cap x hcap)) :=
      rat_le_of_eqv_right hpos hodd
    have hfin := rat_neg_le_neg hnegR
    rw [rat_neg_neg] at hfin
    exact rat_le_of_eqv_right hfin rat_neg_zero

/-- End-to-end Proposition 2 instantiated with the exact zero-float rational-pole integrator. -/
theorem prop2_rational_pole_end_to_end
    (s h : Nat → RatQ) (alpha b c q0 : RatQ)
    (hAlphaPos : RatQ.lt RatQ.zero alpha)
    (hAlphaLt1 : RatQ.lt alpha RatQ.one)
    (hcPos : RatQ.le RatQ.zero c)
    (hAdm : AdmissibleGrowthSpec h)
    (hcap : ∀ t, RatQ.lt RatQ.zero (RatQ.mul c (h t)))
    (hs : ∀ t, BoundedHalfOpenSpec b (s t)) :
    CumulativeErrorBoundSpec (integratorCumErr (rationalPoleFn b c h hcap) s alpha q0) c h ∧
    AvgErrorRateSpec (integratorCumErr (rationalPoleFn b c h hcap) s alpha q0) c h :=
  ⟨prop2_integrator_cum_bound (rationalPoleFn b c h hcap) s h alpha b c q0
      hAlphaPos hAlphaLt1 hcPos hAdm (cp06_rational_pole_saturation b c h hcap) hs,
   prop2_integrator_avg_rate (rationalPoleFn b c h hcap) s h alpha b c q0
      hAlphaPos hAlphaLt1 hcPos hAdm (cp06_rational_pole_saturation b c h hcap) hs⟩

end ConformalPidCert.Proofs
