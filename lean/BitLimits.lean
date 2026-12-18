import BinaryWords

/-! Width bounds for the binary polynomial operations. -/
namespace Branching.Program.Family.Code

variable {a b m k : Nat}

theorem lose_bit (h : a < 2^(k+1)) (z : a.testBit k = false) : a < 2^k := by
  apply Classical.byContradiction
  intro u
  have ne : a ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos k) (Nat.le_of_not_lt u))
  have e := (Nat.log2_eq_iff ne).mpr ⟨Nat.le_of_not_lt u,h⟩
  have t := Nat.testBit_log2 ne
  rw [e,z] at t
  contradiction

theorem shift_bound (h : a < 2^m) (k : Nat) : a <<< k < 2^(m+k) := by
  rw [Nat.shiftLeft_eq,Nat.pow_add]
  exact Nat.mul_lt_mul_of_pos_right h (Nat.two_pow_pos k)

theorem cancel_bound (hb : b ≠ 0) (h : a < 2^(b.log2+(k+1))) :
    cancel b k a < 2^(b.log2+k) := by
  have bound := shift_bound (Nat.lt_log2_self (n:=b)) k
  rw [show b.log2+1+k = b.log2+k+1 by omega] at bound
  unfold cancel
  split
  next e =>
    apply lose_bit (Nat.xor_lt_two_pow h bound)
    simp [Nat.testBit_xor,Nat.testBit_shiftLeft,e,Nat.testBit_log2 hb]
  next e =>
    exact lose_bit h (by cases p : a.testBit (b.log2+k) <;> simp_all)

theorem reduce_bound (hb : b ≠ 0) (h : a < 2^(b.log2+k)) :
    reduce b k a < 2^b.log2 := by
  induction k generalizing a with
  | zero => exact h
  | succ k ih => exact ih (cancel_bound hb h)

theorem rem_bound (a : Nat) (hb : b ≠ 0) : rem a b < 2^b.log2 :=
  reduce_bound hb (Nat.lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)))

theorem productSteps_bound (h : a < 2^m) (b k : Nat) :
    productSteps a b k < 2^(m+k) := by
  induction k with
  | zero => exact Nat.two_pow_pos _
  | succ k ih =>
    have z := shift_bound h k
    rw [productSteps]
    refine Nat.lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide)
      (Nat.le_succ (m+k)))
    split
    · exact Nat.xor_lt_two_pow ih z
    · exact ih

theorem bits_bound (h : a < 2^m) (hm : 0 < m) : a.log2+1 ≤ m := by
  by_cases z : a = 0
  · subst a
    exact hm
  · exact Nat.succ_le_of_lt ((Nat.log2_lt z).mpr h)

theorem product_bound (ha : a < 2^m) (hb : b < 2^m) (hm : 0 < m) :
    product a b < 2^(2*m) :=
  Nat.lt_of_lt_of_le (productSteps_bound ha b (b.log2+1))
    (Nat.pow_le_pow_right (by decide) (by have := bits_bound hb hm; omega))

end Branching.Program.Family.Code
