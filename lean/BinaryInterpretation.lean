import FirstPolynomial

/-! Interpreting a natural number as a binary polynomial. -/
namespace Branching.Program.Family.Code

open Polynomial Canonical
noncomputable section

def word (a : ℕ) : Poly := decode (a.log2+1) a

theorem decode_coeff (w a i : ℕ) : (decode w a).coeff i =
    if i < w then (if a.testBit i then 1 else 0) else 0 := by
  rw [decode,finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  simp

theorem word_coeff (a i : ℕ) :
    (word a).coeff i = if a.testBit i then 1 else 0 := by
  rw [word,decode_coeff]
  split
  · rfl
  next h =>
    have hi : a < 2^i := Nat.lt_of_lt_of_le Nat.lt_log2_self
      (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt h))
    rw [Nat.testBit_lt_two_pow hi]
    rfl

theorem decode_eq {w a : ℕ} (h : a < 2^w) : decode w a = word a := by
  ext i
  rw [decode_coeff,word_coeff]
  split
  · rfl
  next u =>
    have hi := Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt u))
    rw [Nat.testBit_lt_two_pow hi]
    rfl

theorem word_zero : word 0 = 0 := by
  ext i
  simp [word_coeff]

theorem word_one : word 1 = 1 := by
  change decode 1 1 = _
  simp [decode]

theorem word_inj : Function.Injective word := by
  intro a b h
  apply Nat.eq_of_testBit_eq
  intro i
  have e := congrArg (fun p : Poly ↦ p.coeff i) h
  rw [word_coeff,word_coeff] at e
  cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all

theorem word_eq_zero {a : ℕ} : word a = 0 ↔ a = 0 := by
  rw [←word_zero,word_inj.eq_iff]

theorem word_monic {a : ℕ} (h : a ≠ 0) : (word a).Monic ∧ (word a).natDegree = a.log2 := by
  have l : (word a).natDegree ≤ a.log2 := by
    refine natDegree_le_iff_coeff_eq_zero.mpr ?_
    intro i hi
    have b : a < 2^i := Nat.lt_of_lt_of_le Nat.lt_log2_self
      (Nat.pow_le_pow_right (by decide) hi)
    simp [word_coeff,Nat.testBit_lt_two_pow b]
  have t : (word a).coeff a.log2 = 1 := by simp [word_coeff,Nat.testBit_log2 h]
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one _ l t,
    natDegree_eq_of_le_of_coeff_ne_zero l (by rw [t]; exact one_ne_zero)⟩

theorem word_xor (a b : ℕ) : word (a ^^^ b) = word a + word b := by
  ext i
  rw [coeff_add,word_coeff,word_coeff,word_coeff,Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> simp [CharTwo.add_self_eq_zero]

theorem word_shift (a k : ℕ) : word (a <<< k) = X^k * word a := by
  ext i
  rw [coeff_X_pow_mul',word_coeff,word_coeff,Nat.testBit_shiftLeft]
  by_cases h : k ≤ i <;> simp [h,ge_iff_le]

end
end Branching.Program.Family.Code
