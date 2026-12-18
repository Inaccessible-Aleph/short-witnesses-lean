import SearchCorrect
import Canonical
import WordSizes

/-! Interpretation of binary words and their elementary operations inside
the canonical quotient field. -/
namespace Branching.Program.Family.Code

open Canonical Polynomial
attribute [local instance] Canonical.irr Canonical.charTwo

variable {N a b : ℕ}

abbrev modulusWord (N : ℕ) := modulusCode (degree N)

noncomputable def element (N a : ℕ) : K N := AdjoinRoot.mk (modulus N) (word a)

theorem value_zero (N : ℕ) : element N 0 = 0 := by rw [element,word_zero,map_zero]

theorem value_one (N : ℕ) : element N 1 = 1 := by rw [element,word_one,map_one]

theorem value_xor (N a b : ℕ) :
    element N (a ^^^ b) = element N a + element N b := by
  simp only [element,word_xor,map_add]

theorem value_times (N a b : ℕ) :
    element N (times (modulusWord N) a b) = element N a * element N b := by
  have h := congrArg (AdjoinRoot.mk (modulus N))
    (modByMonic_add_div (word (product a b)) (modulus N))
  rw [map_add,map_mul,AdjoinRoot.mk_self,zero_mul,add_zero] at h
  simp only [element,times,modulusWord,polynomial_rem _ (code_size N).1,
    code_modulus]
  rw [h,polynomial_product,map_mul]

theorem value_ne_zero (h : a < 2^degree N) (z : a ≠ 0) : element N a ≠ 0 := by
  apply AdjoinRoot.mk_ne_zero_of_natDegree_lt (modulus_spec N).1
    (mt word_eq_zero.mp z)
  rw [(word_monic z).2,(modulus_spec N).2.1]
  exact (Nat.log2_lt z).mpr h

theorem value_inj (ha : a < 2^degree N) (hb : b < 2^degree N)
    (h : element N a = element N b) : a = b := by
  apply word_inj
  rw [←sub_eq_zero,sub_eq_add_neg,CharTwo.neg_eq,←word_xor,word_eq_zero]
  by_contra z
  exact value_ne_zero (Nat.xor_lt_two_pow ha hb) z
    (by rw [value_xor,h,CharTwo.add_self_eq_zero])

theorem value_point (i : Fin N) : element N i.val = (table N).point i := by
  rw [points,element,←decode_eq (Nat.lt_of_lt_of_le i.isLt (needed N)),decode,
    map_sum,←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C,Algebra.smul_def,
    AdjoinRoot.algebraMap_eq]

theorem value_squares (N a i : ℕ) :
    element N (squares (modulusWord N) a i) = (element N a)^(2^i) := by
  induction i with
  | zero => simp [squares]
  | succ i ih =>
    rw [squares]
    rw [value_times,ih,←pow_two,←pow_mul,pow_succ]

theorem value_invSteps (N a i : ℕ) :
    element N (inverseSteps (modulusWord N) a i) = (element N a)^(2^(i+1)-2) := by
  induction i with
  | zero => simp [inverseSteps,value_one]
  | succ i ih =>
    rw [inverseSteps]
    rw [value_times,value_times,ih,←pow_two,←pow_succ,←pow_mul]
    congr 1
    have h : 2 ≤ 2^(i+1) := one_small (Nat.succ_pos _)
    rw [Nat.pow_succ 2 (i+1)]
    omega

theorem value_inverse (h : a < 2^degree N) :
    element N (inverse (degree N) (modulusWord N) a) = (element N a)⁻¹ := by
  by_cases z : a = 0
  · simp [z,inverse,value_zero]
  have nz := value_ne_zero h z
  let : Finite (K N) :=
    Finite.of_injective (ordered N).equivFun (ordered N).equivFun.injective
  let := Fintype.ofFinite (K N)
  have eq := FiniteField.pow_card_sub_one_eq_one (element N a) nz
  rw [←Nat.card_eq_fintype_card,order_field] at eq
  have pos := Nat.pos_of_ne_zero (degree_pos N)
  have big := one_small pos
  simp only [inverse,z,ite_false,value_invSteps,Nat.sub_add_cancel pos]
  apply mul_right_cancel₀ nz
  rw [inv_mul_cancel₀ nz,←pow_succ,show 2^degree N-2+1=2^degree N-1 by omega]
  exact eq

end Branching.Program.Family.Code
