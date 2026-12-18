import BinaryInterpretation
import BitLimits

/-! Correctness of carryless multiplication and high-to-low division. -/
namespace Branching.Program.Family.Code

open Polynomial Canonical
variable {a b k : ℕ}

theorem polynomial_product_steps (a b k : ℕ) :
    word (productSteps a b k) = decode k b * word a := by
  induction k with
  | zero => simp [productSteps,word_zero,decode]
  | succ i ih =>
    have e : decode (i+1) b = decode i b +
        C (if b.testBit i then 1 else 0 : ZMod 2) * X^i := by
      rw [decode,decode,Finset.sum_range_succ]
    rw [productSteps,e]
    cases b.testBit i <;> simp [word_xor,word_shift,ih,add_mul]

theorem polynomial_product (a b : ℕ) : word (product a b) = word a * word b := by
  rw [product,polynomial_product_steps,mul_comm]
  rfl

theorem cancel_mod (hb : b ≠ 0) (a k : ℕ) :
    word (cancel b k a) %ₘ word b = word a %ₘ word b := by
  unfold cancel
  split
  · have z : (X^k * word b) %ₘ word b = 0 :=
      (modByMonic_eq_zero_iff_dvd (word_monic hb).1).mpr (dvd_mul_left _ _)
    rw [word_xor,word_shift,add_modByMonic,z,add_zero]
  · rfl

theorem reduce_mod (hb : b ≠ 0) (a k : ℕ) :
    word (reduce b k a) %ₘ word b = word a %ₘ word b := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => rw [reduce,ih,cancel_mod hb]

theorem reduced (hb : b ≠ 0) (h : a < 2^b.log2) : word a %ₘ word b = word a := by
  obtain ⟨mon,eq⟩ := word_monic hb
  by_cases ha : a = 0
  · rw [ha,word_zero]
    exact (modByMonic_eq_zero_iff_dvd mon).mpr (dvd_zero _)
  · apply (modByMonic_eq_self_iff mon).mpr
    rw [degree_eq_natDegree (mon.ne_zero),eq,←natDegree_lt_iff_degree_lt
      (mt word_eq_zero.mp ha),(word_monic ha).2]
    exact (Nat.log2_lt ha).mpr h

theorem polynomial_rem (a : ℕ) (hb : b ≠ 0) :
    word (rem a b) = word a %ₘ word b := by
  rw [←reduced hb (rem_bound a hb)]
  exact reduce_mod hb _ _

end Branching.Program.Family.Code
