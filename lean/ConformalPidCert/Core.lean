/-
  ConformalPidCert.Core — Pure-Init Exact Rational Algebra & Online Conformal Primitives
  Consumes verbatim `ConstellationCore.RatQ`, `ConstellationCore.LinAlg`, `ConstellationCore.CertComb`.
  All helper names use `rat_` / `pid_` prefixes to guarantee 0 duplicate candidates vs ConstellationCore.
  Axioms strictly <= {propext}; 0 Mathlib, 0 sorry, 0 native_decide, 0 Classical.choice, 0 Quot.sound.
-/
import Vendor.ConstellationCoreSingle

namespace ConformalPidCert.Core

open ConstellationCore
open ConstellationCore.RatQ

/-! ### 1. Constructors & Decidable Bridges -/

/-- Exact rational constructor with explicit positive denominator proof. -/
def mkRat (num : Int) (den : Nat) (h : 0 < den) : RatQ := ⟨num, den, h⟩

/-- Half of a rational `b / 2` via constructive `RatQ.divPos`. -/
def halfRat (b : RatQ) : RatQ :=
  RatQ.divPos b (RatQ.ofInt 2) (by decide)

theorem rat_zero_lt_iff (a : RatQ) : RatQ.lt RatQ.zero a ↔ (0 : Int) < a.num := by
  show (0 : Int) * (a.den : Int) < a.num * ((1 : Nat) : Int) ↔ (0 : Int) < a.num
  rw [Int.zero_mul, Int.natCast_one, Int.mul_one]

theorem rat_le_zero_iff (a : RatQ) : RatQ.le a RatQ.zero ↔ a.num ≤ (0 : Int) := by
  show a.num * ((1 : Nat) : Int) ≤ (0 : Int) * (a.den : Int) ↔ a.num ≤ (0 : Int)
  rw [Int.natCast_one, Int.mul_one, Int.zero_mul]

theorem rat_lt_zero_iff (a : RatQ) : RatQ.lt a RatQ.zero ↔ a.num < (0 : Int) := by
  show a.num * ((1 : Nat) : Int) < (0 : Int) * (a.den : Int) ↔ a.num < (0 : Int)
  rw [Int.natCast_one, Int.mul_one, Int.zero_mul]

theorem rat_eqv_zero_iff (a : RatQ) : RatQ.eqv a RatQ.zero ↔ a.num = 0 := by
  show a.num * ((1 : Nat) : Int) = (0 : Int) * (a.den : Int) ↔ a.num = 0
  rw [Int.natCast_one, Int.mul_one, Int.zero_mul]

theorem rat_ble_true_iff (a b : RatQ) : RatQ.bleRat a b = true ↔ RatQ.le a b := by
  unfold RatQ.bleRat
  exact decide_eq_true_iff

theorem rat_ble_false_iff (a b : RatQ) : RatQ.bleRat a b = false ↔ RatQ.lt b a := by
  unfold RatQ.bleRat
  constructor
  · intro h
    have hnot : ¬ RatQ.le a b := of_decide_eq_false h
    exact Int.not_le.mp hnot
  · intro h
    refine decide_eq_false ?_
    exact Int.not_le.mpr h

theorem rat_blt_true_iff (a b : RatQ) : RatQ.bltRat a b = true ↔ RatQ.lt a b := by
  unfold RatQ.bltRat
  exact decide_eq_true_iff

theorem rat_blt_false_iff (a b : RatQ) : RatQ.bltRat a b = false ↔ RatQ.le b a := by
  unfold RatQ.bltRat
  constructor
  · intro h
    have hnot : ¬ RatQ.lt a b := of_decide_eq_false h
    exact Int.not_lt.mp hnot
  · intro h
    refine decide_eq_false ?_
    exact Int.not_lt.mpr h

theorem rat_beq_true_iff (a b : RatQ) : RatQ.beqRat a b = true ↔ RatQ.eqv a b := by
  unfold RatQ.beqRat
  exact decide_eq_true_iff

/-! ### 2. Order & Equivalence Congruence Laws -/

theorem rat_le_of_lt {a b : RatQ} (h : RatQ.lt a b) : RatQ.le a b :=
  Int.le_of_lt h

theorem rat_lt_irrefl (a : RatQ) : ¬ RatQ.lt a a :=
  Int.lt_irrefl _

theorem rat_lt_trans {a b c : RatQ} (hab : RatQ.lt a b) (hbc : RatQ.lt b c) : RatQ.lt a c :=
  RatQ.lt_of_lt_of_le hab (rat_le_of_lt hbc)

theorem rat_not_le_of_lt {a b : RatQ} (h : RatQ.lt a b) : ¬ RatQ.le b a :=
  Int.not_le.mpr h

theorem rat_not_lt_of_le {a b : RatQ} (h : RatQ.le a b) : ¬ RatQ.lt b a := by
  intro hlt
  exact rat_not_le_of_lt hlt h

theorem rat_le_or_lt (a b : RatQ) : RatQ.le a b ∨ RatQ.lt b a := by
  cases h : RatQ.bleRat a b with
  | true => exact Or.inl ((rat_ble_true_iff a b).mp h)
  | false => exact Or.inr ((rat_ble_false_iff a b).mp h)

theorem rat_le_of_eqv_left {a b c : RatQ} (hab : RatQ.eqv a b) (hbc : RatQ.le b c) : RatQ.le a c :=
  RatQ.le_trans (RatQ.le_of_eqv hab) hbc

theorem rat_le_of_eqv_right {a b c : RatQ} (hab : RatQ.le a b) (hbc : RatQ.eqv b c) : RatQ.le a c :=
  RatQ.le_trans hab (RatQ.le_of_eqv hbc)

theorem rat_lt_of_eqv_left {a b c : RatQ} (hab : RatQ.eqv a b) (hbc : RatQ.lt b c) : RatQ.lt a c :=
  RatQ.lt_of_le_of_lt (RatQ.le_of_eqv hab) hbc

theorem rat_lt_of_eqv_right {a b c : RatQ} (hab : RatQ.lt a b) (hbc : RatQ.eqv b c) : RatQ.lt a c :=
  RatQ.lt_of_lt_of_le hab (RatQ.le_of_eqv hbc)

/-! ### 3. Ring & Group Identities on `RatQ` -/

theorem rat_neg_neg (a : RatQ) : RatQ.neg (RatQ.neg a) = a := by
  cases a with
  | mk num den hpos =>
    simp [RatQ.neg, Int.neg_neg]

theorem rat_neg_zero : RatQ.eqv (RatQ.neg RatQ.zero) RatQ.zero := by
  decide

theorem rat_neg_congr {a b : RatQ} (h : RatQ.eqv a b) : RatQ.eqv (RatQ.neg a) (RatQ.neg b) := by
  show (-a.num) * (b.den : Int) = (-b.num) * (a.den : Int)
  rw [Int.neg_mul, Int.neg_mul, h]

theorem rat_neg_le_neg {a b : RatQ} (h : RatQ.le a b) : RatQ.le (RatQ.neg b) (RatQ.neg a) := by
  show (-b.num) * (a.den : Int) ≤ (-a.num) * (b.den : Int)
  rw [Int.neg_mul, Int.neg_mul]
  exact Int.neg_le_neg h

theorem rat_neg_lt_neg {a b : RatQ} (h : RatQ.lt a b) : RatQ.lt (RatQ.neg b) (RatQ.neg a) := by
  show (-b.num) * (a.den : Int) < (-a.num) * (b.den : Int)
  rw [Int.neg_mul, Int.neg_mul]
  exact Int.neg_lt_neg h

theorem rat_add_congr {a b c d : RatQ} (hab : RatQ.eqv a b) (hcd : RatQ.eqv c d) :
    RatQ.eqv (RatQ.add a c) (RatQ.add b d) := by
  apply RatQ.le_antisymm_eqv
  · exact RatQ.add_le_add (RatQ.le_of_eqv hab) (RatQ.le_of_eqv hcd)
  · exact RatQ.add_le_add (RatQ.le_of_eqv (RatQ.eqv_symm hab)) (RatQ.le_of_eqv (RatQ.eqv_symm hcd))

theorem rat_sub_congr {a b c d : RatQ} (hab : RatQ.eqv a b) (hcd : RatQ.eqv c d) :
    RatQ.eqv (RatQ.sub a c) (RatQ.sub b d) :=
  rat_add_congr hab (rat_neg_congr hcd)

theorem rat_mul_congr {a b c d : RatQ} (hab : RatQ.eqv a b) (hcd : RatQ.eqv c d) :
    RatQ.eqv (RatQ.mul a c) (RatQ.mul b d) := by
  show (a.num * c.num) * ((b.den * d.den : Nat) : Int) = (b.num * d.num) * ((a.den * c.den : Nat) : Int)
  rw [Int.natCast_mul, Int.natCast_mul]
  calc
    (a.num * c.num) * ((b.den : Int) * (d.den : Int))
        = (a.num * (b.den : Int)) * (c.num * (d.den : Int)) := RatQ.int_mul4 _ _ _ _
    _ = (b.num * (a.den : Int)) * (d.num * (c.den : Int)) := by rw [hab, hcd]
    _ = (b.num * d.num) * ((a.den : Int) * (c.den : Int)) := RatQ.int_mul4 _ _ _ _

theorem rat_add_zero (a : RatQ) : RatQ.eqv (RatQ.add a RatQ.zero) a := by
  show (a.num * ((1 : Nat) : Int) + 0 * (a.den : Int)) * (a.den : Int) =
       a.num * ((a.den * 1 : Nat) : Int)
  rw [Int.natCast_one, Int.mul_one, Int.zero_mul, Int.add_zero, Nat.mul_one]

theorem rat_zero_add (a : RatQ) : RatQ.eqv (RatQ.add RatQ.zero a) a :=
  RatQ.eqv_trans (RatQ.add_comm_eqv RatQ.zero a) (rat_add_zero a)

theorem rat_add_assoc (a b c : RatQ) :
    RatQ.eqv (RatQ.add (RatQ.add a b) c) (RatQ.add a (RatQ.add b c)) := by
  show ((a.num * (b.den : Int) + b.num * (a.den : Int)) * (c.den : Int) +
        c.num * ((a.den * b.den : Nat) : Int)) * ((a.den * (b.den * c.den) : Nat) : Int) =
       (a.num * ((b.den * c.den : Nat) : Int) +
        (b.num * (c.den : Int) + c.num * (b.den : Int)) * (a.den : Int)) *
        (((a.den * b.den) * c.den : Nat) : Int)
  have hd : ((a.den * (b.den * c.den) : Nat) : Int) = (((a.den * b.den) * c.den : Nat) : Int) := by
    rw [Nat.mul_assoc]
  rw [hd]
  apply congrArg (fun x => x * (((a.den * b.den) * c.den : Nat) : Int))
  rw [Int.natCast_mul, Int.natCast_mul, Int.add_mul, Int.add_mul]
  have t1 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
  have t2 : c.num * ((a.den : Int) * (b.den : Int)) = c.num * (b.den : Int) * (a.den : Int) := by
    rw [Int.mul_comm (a.den : Int) (b.den : Int), ← Int.mul_assoc]
  rw [t1, t2, Int.mul_assoc a.num (b.den : Int) (c.den : Int), Int.add_assoc]

theorem rat_add_neg_self (a : RatQ) : RatQ.eqv (RatQ.add a (RatQ.neg a)) RatQ.zero := by
  show (a.num * (a.den : Int) + (-a.num) * (a.den : Int)) * ((1 : Nat) : Int) =
       0 * ((a.den * a.den : Nat) : Int)
  rw [Int.neg_mul, Int.add_right_neg, Int.zero_mul, Int.zero_mul]

theorem rat_neg_add_self (a : RatQ) : RatQ.eqv (RatQ.add (RatQ.neg a) a) RatQ.zero :=
  RatQ.eqv_trans (RatQ.add_comm_eqv (RatQ.neg a) a) (rat_add_neg_self a)

theorem rat_sub_self (a : RatQ) : RatQ.eqv (RatQ.sub a a) RatQ.zero :=
  rat_add_neg_self a

theorem rat_sub_zero (a : RatQ) : RatQ.eqv (RatQ.sub a RatQ.zero) a :=
  RatQ.eqv_trans (rat_add_congr (RatQ.eqv_refl a) rat_neg_zero) (rat_add_zero a)

theorem rat_neg_add (a b : RatQ) :
    RatQ.eqv (RatQ.neg (RatQ.add a b)) (RatQ.add (RatQ.neg a) (RatQ.neg b)) := by
  show (-(a.num * (b.den : Int) + b.num * (a.den : Int))) * ((a.den * b.den : Nat) : Int) =
       ((-a.num) * (b.den : Int) + (-b.num) * (a.den : Int)) * ((a.den * b.den : Nat) : Int)
  rw [Int.neg_add, Int.neg_mul, Int.neg_mul]

theorem rat_neg_sub (a b : RatQ) :
    RatQ.eqv (RatQ.neg (RatQ.sub a b)) (RatQ.sub b a) := by
  have h1 := rat_neg_add a (RatQ.neg b)
  rw [rat_neg_neg] at h1
  exact RatQ.eqv_trans h1 (RatQ.add_comm_eqv (RatQ.neg a) b)

theorem rat_add_sub_cancel (a b : RatQ) :
    RatQ.eqv (RatQ.add (RatQ.sub a b) b) a := by
  have h1 := rat_add_assoc a (RatQ.neg b) b
  have h2 := rat_add_congr (RatQ.eqv_refl a) (rat_neg_add_self b)
  exact RatQ.eqv_trans h1 (RatQ.eqv_trans h2 (rat_add_zero a))

theorem rat_sub_add_cancel (a b : RatQ) :
    RatQ.eqv (RatQ.sub (RatQ.add a b) b) a := by
  have h1 := rat_add_assoc a b (RatQ.neg b)
  have h2 := rat_add_congr (RatQ.eqv_refl a) (rat_add_neg_self b)
  exact RatQ.eqv_trans h1 (RatQ.eqv_trans h2 (rat_add_zero a))

theorem rat_mul_one (a : RatQ) : RatQ.eqv (RatQ.mul a RatQ.one) a := by
  show (a.num * 1) * (a.den : Int) = a.num * ((a.den * 1 : Nat) : Int)
  rw [Int.mul_one, Nat.mul_one]

theorem rat_one_mul (a : RatQ) : RatQ.eqv (RatQ.mul RatQ.one a) a :=
  RatQ.eqv_trans (RatQ.mul_comm_eqv RatQ.one a) (rat_mul_one a)

theorem rat_mul_zero (a : RatQ) : RatQ.eqv (RatQ.mul a RatQ.zero) RatQ.zero := by
  show (a.num * 0) * ((1 : Nat) : Int) = 0 * ((a.den * 1 : Nat) : Int)
  rw [Int.mul_zero, Int.zero_mul, Int.zero_mul]

theorem rat_zero_mul (a : RatQ) : RatQ.eqv (RatQ.mul RatQ.zero a) RatQ.zero :=
  RatQ.eqv_trans (RatQ.mul_comm_eqv RatQ.zero a) (rat_mul_zero a)

theorem rat_mul_assoc (a b c : RatQ) :
    RatQ.eqv (RatQ.mul (RatQ.mul a b) c) (RatQ.mul a (RatQ.mul b c)) := by
  show ((a.num * b.num) * c.num) * ((a.den * (b.den * c.den) : Nat) : Int) =
       (a.num * (b.num * c.num)) * (((a.den * b.den) * c.den : Nat) : Int)
  rw [Int.mul_assoc a.num b.num c.num, Nat.mul_assoc]

theorem rat_mul_neg (a b : RatQ) :
    RatQ.eqv (RatQ.mul a (RatQ.neg b)) (RatQ.neg (RatQ.mul a b)) := by
  show (a.num * (-b.num)) * ((a.den * b.den : Nat) : Int) =
       (-(a.num * b.num)) * ((a.den * b.den : Nat) : Int)
  rw [Int.mul_neg]

theorem rat_neg_mul (a b : RatQ) :
    RatQ.eqv (RatQ.mul (RatQ.neg a) b) (RatQ.neg (RatQ.mul a b)) := by
  show ((-a.num) * b.num) * ((a.den * b.den : Nat) : Int) =
       (-(a.num * b.num)) * ((a.den * b.den : Nat) : Int)
  rw [Int.neg_mul]

theorem rat_mul_add (a b c : RatQ) :
    RatQ.eqv (RatQ.mul a (RatQ.add b c)) (RatQ.add (RatQ.mul a b) (RatQ.mul a c)) := by
  show (a.num * (b.num * (c.den : Int) + c.num * (b.den : Int))) *
         (((a.den * b.den) * (a.den * c.den) : Nat) : Int) =
       ((a.num * b.num) * ((a.den * c.den : Nat) : Int) +
        (a.num * c.num) * ((a.den * b.den : Nat) : Int)) *
         ((a.den * (b.den * c.den) : Nat) : Int)
  rw [Int.mul_add]
  simp only [Int.natCast_mul]
  rw [Int.add_mul, Int.add_mul]
  have h1 : a.num * (b.num * (c.den : Int)) * ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int))) =
            a.num * b.num * ((a.den : Int) * (c.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by
    have p1 : a.num * (b.num * (c.den : Int)) = (a.num * b.num) * (c.den : Int) :=
      (Int.mul_assoc a.num b.num (c.den : Int)).symm
    have p2 : (a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int)) =
              ((a.den : Int) * (c.den : Int)) * ((a.den : Int) * (b.den : Int)) :=
      Int.mul_comm _ _
    rw [p1, p2]
    calc
      (a.num * b.num) * (c.den : Int) * (((a.den : Int) * (c.den : Int)) * ((a.den : Int) * (b.den : Int)))
          = (a.num * b.num) * ((a.den : Int) * (c.den : Int)) * ((c.den : Int) * ((a.den : Int) * (b.den : Int))) :=
            RatQ.int_mul4 _ _ _ _
      _ = (a.num * b.num) * ((a.den : Int) * (c.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by
            apply congrArg (fun z => (a.num * b.num) * ((a.den : Int) * (c.den : Int)) * z)
            rw [Int.mul_comm (c.den : Int) ((a.den : Int) * (b.den : Int)), Int.mul_assoc]
  have h2 : a.num * (c.num * (b.den : Int)) * ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int))) =
            a.num * c.num * ((a.den : Int) * (b.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by
    have p1 : a.num * (c.num * (b.den : Int)) = (a.num * c.num) * (b.den : Int) :=
      (Int.mul_assoc a.num c.num (b.den : Int)).symm
    rw [p1]
    calc
      (a.num * c.num) * (b.den : Int) * (((a.den : Int) * (b.den : Int)) * ((a.den : Int) * (c.den : Int)))
          = (a.num * c.num) * ((a.den : Int) * (b.den : Int)) * ((b.den : Int) * ((a.den : Int) * (c.den : Int))) :=
            RatQ.int_mul4 _ _ _ _
      _ = (a.num * c.num) * ((a.den : Int) * (b.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by
            apply congrArg (fun z => (a.num * c.num) * ((a.den : Int) * (b.den : Int)) * z)
            rw [← Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), Int.mul_assoc]
  rw [h1, h2]

theorem rat_add_mul (a b c : RatQ) :
    RatQ.eqv (RatQ.mul (RatQ.add a b) c) (RatQ.add (RatQ.mul a c) (RatQ.mul b c)) := by
  have h1 := RatQ.mul_comm_eqv (RatQ.add a b) c
  have h2 := rat_mul_add c a b
  have h3 := rat_add_congr (RatQ.mul_comm_eqv c a) (RatQ.mul_comm_eqv c b)
  exact RatQ.eqv_trans h1 (RatQ.eqv_trans h2 h3)

theorem rat_mul_sub (a b c : RatQ) :
    RatQ.eqv (RatQ.mul a (RatQ.sub b c)) (RatQ.sub (RatQ.mul a b) (RatQ.mul a c)) :=
  RatQ.eqv_trans (rat_mul_add a b (RatQ.neg c))
    (rat_add_congr (RatQ.eqv_refl _) (rat_mul_neg a c))

/-! ### 4. Order-Arithmetic Monotonicity & Shift Invariance -/

theorem rat_add_le_add_right {a b : RatQ} (c : RatQ) (h : RatQ.le a b) :
    RatQ.le (RatQ.add a c) (RatQ.add b c) :=
  RatQ.add_le_add h (RatQ.le_refl c)

theorem rat_add_le_add_left {a b : RatQ} (c : RatQ) (h : RatQ.le a b) :
    RatQ.le (RatQ.add c a) (RatQ.add c b) :=
  RatQ.add_le_add (RatQ.le_refl c) h

theorem rat_sub_le_sub {a b c d : RatQ} (hab : RatQ.le a b) (hcd : RatQ.le d c) :
    RatQ.le (RatQ.sub a c) (RatQ.sub b d) :=
  RatQ.add_le_add hab (rat_neg_le_neg hcd)

theorem rat_add_lt_add_right {a b : RatQ} (c : RatQ) (h : RatQ.lt a b) :
    RatQ.lt (RatQ.add a c) (RatQ.add b c) := by
  show (a.num * (c.den : Int) + c.num * (a.den : Int)) * ((b.den * c.den : Nat) : Int) <
       (b.num * (c.den : Int) + c.num * (b.den : Int)) * ((a.den * c.den : Nat) : Int)
  simp only [Int.natCast_mul]
  rw [Int.add_mul, Int.add_mul]
  have hc2 : (0 : Int) < (c.den : Int) * (c.den : Int) :=
    RatQ.int_mul_pos (RatQ.den_int_pos c) (RatQ.den_int_pos c)
  have h1 : a.num * (b.den : Int) * ((c.den : Int) * (c.den : Int)) <
            b.num * (a.den : Int) * ((c.den : Int) * (c.den : Int)) :=
    Int.mul_lt_mul_of_pos_right h hc2
  have hl : a.num * (c.den : Int) * ((b.den : Int) * (c.den : Int)) =
            a.num * (b.den : Int) * ((c.den : Int) * (c.den : Int)) := by
    simp only [Int.mul_assoc]; rw [Int.mul_left_comm (c.den : Int) (b.den : Int)]
  have hr : b.num * (c.den : Int) * ((a.den : Int) * (c.den : Int)) =
            b.num * (a.den : Int) * ((c.den : Int) * (c.den : Int)) := by
    simp only [Int.mul_assoc]; rw [Int.mul_left_comm (c.den : Int) (a.den : Int)]
  have heq : c.num * (a.den : Int) * ((b.den : Int) * (c.den : Int)) =
             c.num * (b.den : Int) * ((a.den : Int) * (c.den : Int)) := by
    simp only [Int.mul_assoc]; rw [Int.mul_left_comm (a.den : Int) (b.den : Int)]
  rw [hl, hr, heq]
  exact Int.add_lt_add_right h1 _

theorem rat_add_lt_add_left {a b : RatQ} (c : RatQ) (h : RatQ.lt a b) :
    RatQ.lt (RatQ.add c a) (RatQ.add c b) :=
  rat_lt_of_eqv_left (RatQ.add_comm_eqv c a)
    (rat_lt_of_eqv_right (rat_add_lt_add_right c h) (RatQ.add_comm_eqv b c))

theorem rat_sub_le_sub_right_iff (s q qhat : RatQ) :
    RatQ.le s q ↔ RatQ.le (RatQ.sub s qhat) (RatQ.sub q qhat) := by
  constructor
  · intro h
    exact rat_add_le_add_right (RatQ.neg qhat) h
  · intro h
    have h1 := rat_add_le_add_right qhat h
    exact rat_le_of_eqv_left (RatQ.eqv_symm (rat_add_sub_cancel s qhat))
      (rat_le_of_eqv_right h1 (rat_add_sub_cancel q qhat))

theorem rat_sub_lt_sub_right_iff (s q qhat : RatQ) :
    RatQ.lt s q ↔ RatQ.lt (RatQ.sub s qhat) (RatQ.sub q qhat) := by
  constructor
  · intro h
    exact rat_add_lt_add_right (RatQ.neg qhat) h
  · intro h
    have h1 := rat_add_lt_add_right qhat h
    exact rat_lt_of_eqv_left (RatQ.eqv_symm (rat_add_sub_cancel s qhat))
      (rat_lt_of_eqv_right h1 (rat_add_sub_cancel q qhat))

theorem rat_mul_pos {a b : RatQ} (ha : RatQ.lt RatQ.zero a) (hb : RatQ.lt RatQ.zero b) :
    RatQ.lt RatQ.zero (RatQ.mul a b) := by
  rw [rat_zero_lt_iff] at ha hb ⊢
  exact RatQ.int_mul_pos ha hb

theorem rat_mul_lt_mul_of_pos_left {a b c : RatQ} (h : RatQ.lt a b) (hc : RatQ.lt RatQ.zero c) :
    RatQ.lt (RatQ.mul c a) (RatQ.mul c b) := by
  show (c.num * a.num) * ((c.den * b.den : Nat) : Int) <
       (c.num * b.num) * ((c.den * a.den : Nat) : Int)
  simp only [Int.natCast_mul]
  have hcpos : (0 : Int) < c.num * (c.den : Int) :=
    RatQ.int_mul_pos (RatQ.pos_num_of_zero_lt hc) (RatQ.den_int_pos c)
  have hmul : (c.num * (c.den : Int)) * (a.num * (b.den : Int)) <
              (c.num * (c.den : Int)) * (b.num * (a.den : Int)) :=
    Int.mul_lt_mul_of_pos_left h hcpos
  have hl : (c.num * a.num) * ((c.den : Int) * (b.den : Int)) =
            (c.num * (c.den : Int)) * (a.num * (b.den : Int)) :=
    RatQ.int_mul4 c.num a.num (c.den : Int) (b.den : Int)
  have hr : (c.num * b.num) * ((c.den : Int) * (a.den : Int)) =
            (c.num * (c.den : Int)) * (b.num * (a.den : Int)) :=
    RatQ.int_mul4 c.num b.num (c.den : Int) (a.den : Int)
  rw [hl, hr]
  exact hmul

theorem rat_mul_lt_mul_of_pos_right {a b c : RatQ} (h : RatQ.lt a b) (hc : RatQ.lt RatQ.zero c) :
    RatQ.lt (RatQ.mul a c) (RatQ.mul b c) :=
  rat_lt_of_eqv_left (RatQ.mul_comm_eqv a c)
    (rat_lt_of_eqv_right (rat_mul_lt_mul_of_pos_left h hc) (RatQ.mul_comm_eqv c b))

/-! ### 5. Absolute Value Laws on `RatQ` -/

theorem rat_abs_eq_self_of_nonneg {a : RatQ} (ha : RatQ.le RatQ.zero a) :
    RatQ.eqv (RatQ.abs a) a := by
  have hnum : (0 : Int) ≤ a.num := (RatQ.zero_le_iff a).mp ha
  show ((a.num.natAbs : Int)) * (a.den : Int) = a.num * (a.den : Int)
  have habs : (a.num.natAbs : Int) = a.num := Int.natAbs_of_nonneg hnum
  rw [habs]

theorem rat_abs_eq_neg_of_nonpos {a : RatQ} (ha : RatQ.le a RatQ.zero) :
    RatQ.eqv (RatQ.abs a) (RatQ.neg a) := by
  have hnum : a.num ≤ (0 : Int) := (rat_le_zero_iff a).mp ha
  show ((a.num.natAbs : Int)) * (a.den : Int) = (-a.num) * (a.den : Int)
  have habs : (a.num.natAbs : Int) = -a.num := by
    have hnn : (0 : Int) ≤ -a.num := by
      have hn := Int.neg_le_neg hnum
      rw [Int.neg_zero] at hn
      exact hn
    have h1 := Int.natAbs_of_nonneg hnn
    rw [Int.natAbs_neg] at h1
    exact h1
  rw [habs]

theorem rat_abs_neg (a : RatQ) : RatQ.abs (RatQ.neg a) = RatQ.abs a := by
  cases a with
  | mk num den hpos =>
    simp [RatQ.abs, RatQ.neg, Int.natAbs_neg]

theorem rat_abs_zero : RatQ.abs RatQ.zero = RatQ.zero := rfl

theorem rat_abs_congr {a b : RatQ} (h : RatQ.eqv a b) : RatQ.eqv (RatQ.abs a) (RatQ.abs b) := by
  cases rat_le_or_lt RatQ.zero a with
  | inl ha =>
    have hb : RatQ.le RatQ.zero b := rat_le_of_eqv_right ha h
    exact RatQ.eqv_trans (rat_abs_eq_self_of_nonneg ha)
      (RatQ.eqv_trans h (RatQ.eqv_symm (rat_abs_eq_self_of_nonneg hb)))
  | inr ha =>
    have ha0 : RatQ.le a RatQ.zero := rat_le_of_lt ha
    have hb0 : RatQ.le b RatQ.zero := rat_le_of_eqv_left (RatQ.eqv_symm h) ha0
    exact RatQ.eqv_trans (rat_abs_eq_neg_of_nonpos ha0)
      (RatQ.eqv_trans (rat_neg_congr h) (RatQ.eqv_symm (rat_abs_eq_neg_of_nonpos hb0)))

theorem rat_le_abs (a : RatQ) : RatQ.le a (RatQ.abs a) := by
  cases rat_le_or_lt RatQ.zero a with
  | inl ha => exact RatQ.le_of_eqv (RatQ.eqv_symm (rat_abs_eq_self_of_nonneg ha))
  | inr ha => exact RatQ.le_trans (rat_le_of_lt ha) (RatQ.abs_nonneg a)

theorem rat_neg_le_abs (a : RatQ) : RatQ.le (RatQ.neg a) (RatQ.abs a) := by
  have h := rat_le_abs (RatQ.neg a)
  rw [rat_abs_neg] at h
  exact h

theorem rat_abs_le_iff (a b : RatQ) :
    RatQ.le (RatQ.abs a) b ↔ (RatQ.le (RatQ.neg b) a ∧ RatQ.le a b) := by
  constructor
  · intro h
    constructor
    · have h1 : RatQ.le (RatQ.neg a) b := RatQ.le_trans (rat_neg_le_abs a) h
      have h2 := rat_neg_le_neg h1
      rw [rat_neg_neg] at h2
      exact h2
    · exact RatQ.le_trans (rat_le_abs a) h
  · intro ⟨hlo, hhi⟩
    cases rat_le_or_lt RatQ.zero a with
    | inl ha => exact rat_le_of_eqv_left (rat_abs_eq_self_of_nonneg ha) hhi
    | inr ha =>
      have hneg : RatQ.le (RatQ.neg a) b := by
        have h1 := rat_neg_le_neg hlo
        rw [rat_neg_neg] at h1
        exact h1
      exact rat_le_of_eqv_left (rat_abs_eq_neg_of_nonpos (rat_le_of_lt ha)) hneg

theorem rat_abs_lt_of_bounds {a b : RatQ}
    (hlo : RatQ.lt (RatQ.neg b) a) (hhi : RatQ.lt a b) : RatQ.lt (RatQ.abs a) b := by
  cases rat_le_or_lt RatQ.zero a with
  | inl ha => exact rat_lt_of_eqv_left (rat_abs_eq_self_of_nonneg ha) hhi
  | inr ha =>
    have hneg : RatQ.lt (RatQ.neg a) b := by
      have h1 := rat_neg_lt_neg hlo
      rw [rat_neg_neg] at h1
      exact h1
    exact rat_lt_of_eqv_left (rat_abs_eq_neg_of_nonpos (rat_le_of_lt ha)) hneg

/-! ### 6. Constructive `divPos` Laws & `halfRat` -/

theorem rat_divPos_den_eq (a b : RatQ) (hb : RatQ.lt RatQ.zero b) :
    ((RatQ.divPos a b hb).den : Int) = (a.den : Int) * b.num := by
  show ((a.den * b.num.toNat : Nat) : Int) = (a.den : Int) * b.num
  rw [Int.natCast_mul]
  have hbp : (0 : Int) ≤ b.num := Int.le_of_lt (RatQ.pos_num_of_zero_lt hb)
  have hto : (b.num.toNat : Int) = b.num := Int.toNat_of_nonneg hbp
  rw [hto]

theorem rat_divPos_le_iff {a b c : RatQ} (hb : RatQ.lt RatQ.zero b) :
    RatQ.le (RatQ.divPos a b hb) c ↔ RatQ.le a (RatQ.mul c b) := by
  show (a.num * (b.den : Int)) * (c.den : Int) ≤ c.num * ((RatQ.divPos a b hb).den : Int) ↔
       a.num * ((c.den * b.den : Nat) : Int) ≤ (c.num * b.num) * (a.den : Int)
  rw [rat_divPos_den_eq a b hb, Int.natCast_mul]
  have hl : (a.num * (b.den : Int)) * (c.den : Int) = a.num * ((c.den : Int) * (b.den : Int)) := by
    rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (c.den : Int)]
  have hr : c.num * ((a.den : Int) * b.num) = (c.num * b.num) * (a.den : Int) := by
    rw [Int.mul_comm (a.den : Int) b.num, ← Int.mul_assoc]
  rw [hl, hr]

theorem rat_le_divPos_iff {a b c : RatQ} (hb : RatQ.lt RatQ.zero b) :
    RatQ.le c (RatQ.divPos a b hb) ↔ RatQ.le (RatQ.mul c b) a := by
  show c.num * ((RatQ.divPos a b hb).den : Int) ≤ (a.num * (b.den : Int)) * (c.den : Int) ↔
       (c.num * b.num) * (a.den : Int) ≤ a.num * ((c.den * b.den : Nat) : Int)
  rw [rat_divPos_den_eq a b hb, Int.natCast_mul]
  have hl : c.num * ((a.den : Int) * b.num) = (c.num * b.num) * (a.den : Int) := by
    rw [Int.mul_comm (a.den : Int) b.num, ← Int.mul_assoc]
  have hr : (a.num * (b.den : Int)) * (c.den : Int) = a.num * ((c.den : Int) * (b.den : Int)) := by
    rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (c.den : Int)]
  rw [hl, hr]

theorem rat_divPos_lt_iff {a b c : RatQ} (hb : RatQ.lt RatQ.zero b) :
    RatQ.lt (RatQ.divPos a b hb) c ↔ RatQ.lt a (RatQ.mul c b) := by
  show (a.num * (b.den : Int)) * (c.den : Int) < c.num * ((RatQ.divPos a b hb).den : Int) ↔
       a.num * ((c.den * b.den : Nat) : Int) < (c.num * b.num) * (a.den : Int)
  rw [rat_divPos_den_eq a b hb, Int.natCast_mul]
  have hl : (a.num * (b.den : Int)) * (c.den : Int) = a.num * ((c.den : Int) * (b.den : Int)) := by
    rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (c.den : Int)]
  have hr : c.num * ((a.den : Int) * b.num) = (c.num * b.num) * (a.den : Int) := by
    rw [Int.mul_comm (a.den : Int) b.num, ← Int.mul_assoc]
  rw [hl, hr]

theorem rat_lt_divPos_iff {a b c : RatQ} (hb : RatQ.lt RatQ.zero b) :
    RatQ.lt c (RatQ.divPos a b hb) ↔ RatQ.lt (RatQ.mul c b) a := by
  show c.num * ((RatQ.divPos a b hb).den : Int) < (a.num * (b.den : Int)) * (c.den : Int) ↔
       (c.num * b.num) * (a.den : Int) < a.num * ((c.den * b.den : Nat) : Int)
  rw [rat_divPos_den_eq a b hb, Int.natCast_mul]
  have hl : c.num * ((a.den : Int) * b.num) = (c.num * b.num) * (a.den : Int) := by
    rw [Int.mul_comm (a.den : Int) b.num, ← Int.mul_assoc]
  have hr : (a.num * (b.den : Int)) * (c.den : Int) = a.num * ((c.den : Int) * (b.den : Int)) := by
    rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (c.den : Int)]
  rw [hl, hr]

theorem rat_mul_divPos_cancel (a b : RatQ) (hb : RatQ.lt RatQ.zero b) :
    RatQ.eqv (RatQ.mul (RatQ.divPos a b hb) b) a := by
  apply RatQ.le_antisymm_eqv
  · exact (rat_le_divPos_iff hb).mp (RatQ.le_refl (RatQ.divPos a b hb))
  · exact (rat_divPos_le_iff hb).mp (RatQ.le_refl (RatQ.divPos a b hb))

theorem rat_divPos_le_divPos {a b d : RatQ} (hd : RatQ.lt RatQ.zero d) (hab : RatQ.le a b) :
    RatQ.le (RatQ.divPos a d hd) (RatQ.divPos b d hd) := by
  rw [rat_divPos_le_iff]
  exact rat_le_of_eqv_right hab (RatQ.eqv_symm (rat_mul_divPos_cancel b d hd))

theorem rat_divPos_neg (a b : RatQ) (hb : RatQ.lt RatQ.zero b) :
    RatQ.eqv (RatQ.divPos (RatQ.neg a) b hb) (RatQ.neg (RatQ.divPos a b hb)) := by
  show ((-a.num) * (b.den : Int)) * ((RatQ.divPos a b hb).den : Int) =
       (-(a.num * (b.den : Int))) * ((RatQ.divPos (RatQ.neg a) b hb).den : Int)
  rw [rat_divPos_den_eq a b hb, rat_divPos_den_eq (RatQ.neg a) b hb]
  show ((-a.num) * (b.den : Int)) * ((a.den : Int) * b.num) =
       (-(a.num * (b.den : Int))) * ((a.den : Int) * b.num)
  rw [Int.neg_mul]

theorem rat_divPos_abs (a b : RatQ) (hb : RatQ.lt RatQ.zero b) :
    RatQ.eqv (RatQ.abs (RatQ.divPos a b hb)) (RatQ.divPos (RatQ.abs a) b hb) := by
  cases rat_le_or_lt RatQ.zero a with
  | inl ha =>
    have hdiv_nn : RatQ.le RatQ.zero (RatQ.divPos a b hb) := by
      rw [rat_le_divPos_iff]
      exact rat_le_of_eqv_left (rat_zero_mul b) ha
    have h1 := rat_abs_eq_self_of_nonneg hdiv_nn
    have h2 : RatQ.eqv (RatQ.divPos a b hb) (RatQ.divPos (RatQ.abs a) b hb) := by
      apply RatQ.le_antisymm_eqv
      · exact rat_divPos_le_divPos hb (RatQ.le_of_eqv (RatQ.eqv_symm (rat_abs_eq_self_of_nonneg ha)))
      · exact rat_divPos_le_divPos hb (RatQ.le_of_eqv (rat_abs_eq_self_of_nonneg ha))
    exact RatQ.eqv_trans h1 h2
  | inr ha =>
    have ha0 : RatQ.le a RatQ.zero := rat_le_of_lt ha
    have hdiv_np : RatQ.le (RatQ.divPos a b hb) RatQ.zero := by
      rw [rat_divPos_le_iff]
      exact rat_le_of_eqv_right ha0 (RatQ.eqv_symm (rat_zero_mul b))
    have h1 := rat_abs_eq_neg_of_nonpos hdiv_np
    have h2 := RatQ.eqv_symm (rat_divPos_neg a b hb)
    have h3 : RatQ.eqv (RatQ.divPos (RatQ.neg a) b hb) (RatQ.divPos (RatQ.abs a) b hb) := by
      apply RatQ.le_antisymm_eqv
      · exact rat_divPos_le_divPos hb (RatQ.le_of_eqv (RatQ.eqv_symm (rat_abs_eq_neg_of_nonpos ha0)))
      · exact rat_divPos_le_divPos hb (RatQ.le_of_eqv (rat_abs_eq_neg_of_nonpos ha0))
    exact RatQ.eqv_trans h1 (RatQ.eqv_trans h2 h3)

theorem rat_divPos_congr {a1 a2 b1 b2 : RatQ}
    (ha : RatQ.eqv a1 a2) (hb : RatQ.eqv b1 b2)
    (hb1 : RatQ.lt RatQ.zero b1) (hb2 : RatQ.lt RatQ.zero b2) :
    RatQ.eqv (RatQ.divPos a1 b1 hb1) (RatQ.divPos a2 b2 hb2) := by
  have h1 : RatQ.eqv (RatQ.mul (RatQ.divPos a1 b1 hb1) b1) a1 := rat_mul_divPos_cancel a1 b1 hb1
  have h2 : RatQ.eqv (RatQ.mul (RatQ.divPos a2 b2 hb2) b2) a2 := rat_mul_divPos_cancel a2 b2 hb2
  have h12 : RatQ.eqv (RatQ.mul (RatQ.divPos a2 b2 hb2) b1) a1 :=
    RatQ.eqv_trans (rat_mul_congr (RatQ.eqv_refl _) hb) (RatQ.eqv_trans h2 (RatQ.eqv_symm ha))
  apply RatQ.le_antisymm_eqv
  · rw [rat_divPos_le_iff]
    exact RatQ.le_of_eqv (RatQ.eqv_symm h12)
  · rw [rat_le_divPos_iff]
    exact RatQ.le_of_eqv h12

theorem rat_divPos_nonneg {a b : RatQ} (ha : RatQ.le RatQ.zero a) (hb : RatQ.lt RatQ.zero b) :
    RatQ.le RatQ.zero (RatQ.divPos a b hb) := by
  rw [rat_le_divPos_iff]
  exact rat_le_of_eqv_left (rat_zero_mul b) ha

theorem rat_divPos_pos {a b : RatQ} (ha : RatQ.lt RatQ.zero a) (hb : RatQ.lt RatQ.zero b) :
    RatQ.lt RatQ.zero (RatQ.divPos a b hb) := by
  rw [rat_lt_divPos_iff]
  exact rat_lt_of_eqv_left (rat_zero_mul b) ha

theorem rat_divPos_zero (b : RatQ) (hb : RatQ.lt RatQ.zero b) :
    RatQ.eqv (RatQ.divPos RatQ.zero b hb) RatQ.zero := by
  show (0 * (b.den : Int)) * ((1 : Nat) : Int) = 0 * ((RatQ.divPos RatQ.zero b hb).den : Int)
  rw [Int.zero_mul, Int.zero_mul, Int.zero_mul]

theorem rat_half_add_half (b : RatQ) :
    RatQ.eqv (RatQ.add (halfRat b) (halfRat b)) b := by
  have hmul : RatQ.eqv (RatQ.mul (halfRat b) (RatQ.ofInt 2)) b :=
    rat_mul_divPos_cancel b (RatQ.ofInt 2) (by decide)
  have h2 : RatQ.eqv (RatQ.ofInt 2) (RatQ.add RatQ.one RatQ.one) := by decide
  have h3 : RatQ.eqv (RatQ.mul (halfRat b) (RatQ.ofInt 2))
                     (RatQ.add (RatQ.mul (halfRat b) RatQ.one) (RatQ.mul (halfRat b) RatQ.one)) :=
    RatQ.eqv_trans (rat_mul_congr (RatQ.eqv_refl (halfRat b)) h2) (rat_mul_add (halfRat b) RatQ.one RatQ.one)
  have h4 : RatQ.eqv (RatQ.add (RatQ.mul (halfRat b) RatQ.one) (RatQ.mul (halfRat b) RatQ.one))
                     (RatQ.add (halfRat b) (halfRat b)) :=
    rat_add_congr (rat_mul_one (halfRat b)) (rat_mul_one (halfRat b))
  exact RatQ.eqv_trans (RatQ.eqv_symm (RatQ.eqv_trans h3 h4)) hmul

theorem rat_half_pos {b : RatQ} (hb : RatQ.lt RatQ.zero b) : RatQ.lt RatQ.zero (halfRat b) :=
  rat_divPos_pos hb (by decide)

theorem rat_half_nonneg {b : RatQ} (hb : RatQ.le RatQ.zero b) : RatQ.le RatQ.zero (halfRat b) :=
  rat_divPos_nonneg hb (by decide)

/-! ### 7. Clamping, Miscoverage Indicator `errVal`, & Cumulative Error Sums -/

/-- Rational maximum via `RatQ.bleRat`. -/
def pidMax (a b : RatQ) : RatQ :=
  if RatQ.bleRat a b then b else a

/-- Rational minimum via `RatQ.bleRat`. -/
def pidMin (a b : RatQ) : RatQ :=
  if RatQ.bleRat a b then a else b

/-- Clamp `x` into `[lo, hi]`. -/
def pidClip (x lo hi : RatQ) : RatQ :=
  pidMax lo (pidMin x hi)

theorem rat_le_pidMax_left (a b : RatQ) : RatQ.le a (pidMax a b) := by
  unfold pidMax
  cases h : RatQ.bleRat a b with
  | true => simp; exact (rat_ble_true_iff a b).mp h
  | false => simp; exact RatQ.le_refl a

theorem rat_le_pidMax_right (a b : RatQ) : RatQ.le b (pidMax a b) := by
  unfold pidMax
  cases h : RatQ.bleRat a b with
  | true => simp; exact RatQ.le_refl b
  | false => simp; exact rat_le_of_lt ((rat_ble_false_iff a b).mp h)

theorem rat_pidMin_le_left (a b : RatQ) : RatQ.le (pidMin a b) a := by
  unfold pidMin
  cases h : RatQ.bleRat a b with
  | true => simp; exact RatQ.le_refl a
  | false => simp; exact rat_le_of_lt ((rat_ble_false_iff a b).mp h)

theorem rat_pidMin_le_right (a b : RatQ) : RatQ.le (pidMin a b) b := by
  unfold pidMin
  cases h : RatQ.bleRat a b with
  | true => simp; exact (rat_ble_true_iff a b).mp h
  | false => simp; exact RatQ.le_refl b

theorem rat_pidMax_le_of_le {a b c : RatQ} (ha : RatQ.le a c) (hb : RatQ.le b c) :
    RatQ.le (pidMax a b) c := by
  unfold pidMax
  cases h : RatQ.bleRat a b with
  | true => simp; exact hb
  | false => simp; exact ha

theorem rat_pidClip_in_bounds (x lo hi : RatQ) (hlo : RatQ.le lo hi) :
    RatQ.le lo (pidClip x lo hi) ∧ RatQ.le (pidClip x lo hi) hi := by
  unfold pidClip
  exact ⟨rat_le_pidMax_left lo _, rat_pidMax_le_of_le hlo (rat_pidMin_le_right x hi)⟩

/-- Exact miscoverage indicator `err_t = 1{s_t > q_t} ∈ {0, 1}` (`arXiv:2307.16895`, Sec. 1). -/
def errVal (s q : RatQ) : RatQ :=
  if RatQ.bleRat s q then RatQ.zero else RatQ.one

theorem errVal_eq_zero_of_le {s q : RatQ} (h : RatQ.le s q) : errVal s q = RatQ.zero := by
  unfold errVal
  have hb : RatQ.bleRat s q = true := (rat_ble_true_iff s q).mpr h
  simp [hb]

theorem errVal_eq_one_of_lt {s q : RatQ} (h : RatQ.lt q s) : errVal s q = RatQ.one := by
  unfold errVal
  have hb : RatQ.bleRat s q = false := (rat_ble_false_iff s q).mpr h
  simp [hb]

theorem errVal_bounds (s q : RatQ) :
    RatQ.le RatQ.zero (errVal s q) ∧ RatQ.le (errVal s q) RatQ.one := by
  unfold errVal
  cases h : RatQ.bleRat s q with
  | true => simp; exact ⟨RatQ.le_refl _, by decide⟩
  | false => simp; exact ⟨by decide, RatQ.le_refl _⟩

theorem errVal_shift_eq (s q qhat : RatQ) :
    errVal s q = errVal (RatQ.sub s qhat) (RatQ.sub q qhat) := by
  unfold errVal
  cases h : RatQ.bleRat s q with
  | true =>
    have hle : RatQ.le s q := (rat_ble_true_iff s q).mp h
    have hle' : RatQ.le (RatQ.sub s qhat) (RatQ.sub q qhat) :=
      (rat_sub_le_sub_right_iff s q qhat).mp hle
    have hb' : RatQ.bleRat (RatQ.sub s qhat) (RatQ.sub q qhat) = true :=
      (rat_ble_true_iff _ _).mpr hle'
    simp [hb']
  | false =>
    have hlt : RatQ.lt q s := (rat_ble_false_iff s q).mp h
    have hlt' : RatQ.lt (RatQ.sub q qhat) (RatQ.sub s qhat) :=
      (rat_sub_lt_sub_right_iff q s qhat).mp hlt
    have hb' : RatQ.bleRat (RatQ.sub s qhat) (RatQ.sub q qhat) = false :=
      (rat_ble_false_iff _ _).mpr hlt'
    simp [hb']

theorem errVal_eqv_congr {s1 s2 q1 q2 : RatQ} (hs : RatQ.eqv s1 s2) (hq : RatQ.eqv q1 q2) :
    errVal s1 q1 = errVal s2 q2 := by
  unfold errVal
  cases h : RatQ.bleRat s1 q1 with
  | true =>
    have hle1 : RatQ.le s1 q1 := (rat_ble_true_iff s1 q1).mp h
    have hle2 : RatQ.le s2 q2 :=
      rat_le_of_eqv_left (RatQ.eqv_symm hs) (rat_le_of_eqv_right hle1 hq)
    have hb2 : RatQ.bleRat s2 q2 = true := (rat_ble_true_iff s2 q2).mpr hle2
    simp [hb2]
  | false =>
    have hlt1 : RatQ.lt q1 s1 := (rat_ble_false_iff s1 q1).mp h
    have hlt2 : RatQ.lt q2 s2 :=
      rat_lt_of_eqv_left (RatQ.eqv_symm hq) (rat_lt_of_eqv_right hlt1 hs)
    have hb2 : RatQ.bleRat s2 q2 = false := (rat_ble_false_iff s2 q2).mpr hlt2
    simp [hb2]

/-- Cumulative sum `∑_{i=0}^{t-1} f(i)` (1-indexed `E_t = ∑_{i=1}^t g_i`). -/
def cumSum (f : Nat → RatQ) : Nat → RatQ
  | 0 => RatQ.zero
  | t + 1 => RatQ.add (cumSum f t) (f t)

theorem cumSum_congr {f g : Nat → RatQ} (h : ∀ i, RatQ.eqv (f i) (g i)) :
    ∀ t : Nat, RatQ.eqv (cumSum f t) (cumSum g t)
  | 0 => RatQ.eqv_refl RatQ.zero
  | t + 1 => rat_add_congr (cumSum_congr h t) (h t)

theorem cumSum_scale (c : RatQ) (f : Nat → RatQ) :
    ∀ t : Nat, RatQ.eqv (RatQ.mul c (cumSum f t)) (cumSum (fun i => RatQ.mul c (f i)) t)
  | 0 => rat_mul_zero c
  | t + 1 =>
    RatQ.eqv_trans (rat_mul_add c (cumSum f t) (f t))
      (rat_add_congr (cumSum_scale c f t) (RatQ.eqv_refl _))

/-- Exact rational scaling of a `ConstellationCore.LinAlg.dotInt` inner product by positive `scale`. -/
def linAlgScaledDot {n : Nat} (w x : Fin n → Int) (scale : Nat) (hs : 0 < scale) : RatQ :=
  ⟨ConstellationCore.LinAlg.dotInt w x, scale, hs⟩

end ConformalPidCert.Core
