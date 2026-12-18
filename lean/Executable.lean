import FieldMachine
import CanonicalExpansion

/-! A direct link between executable integer computations and both lower bounds. -/
namespace Branching.Program.Family.Code

open Canonical Formula Branching.Weighted
attribute [local instance] Canonical.irr Canonical.charTwo
variable {N a : ℕ}

theorem value_trace (N a i : ℕ) :
    element N (traceSteps (modulusWord N) a i) = trace i (element N a) := by
  induction i with
  | zero => exact value_zero _
  | succ i ih =>
    rw [traceSteps,value_xor,ih,value_squares]
    rfl

theorem trace_correct (h : a < 2^degree N) :
    decide (traceSteps (modulusWord N) a (degree N) = 1) =
      TraceBias.Block.tr (degree N) (element N a) := by
  rw [Bool.eq_iff_iff,decide_eq_true_eq,TraceBias.Block.tr,decide_eq_true_eq,←value_trace]
  constructor
  · intro e
    rw [e,value_one]
  · intro e
    exact value_inj (trace_small (code_size N).1 (code_size N).2 h _)
      (one_small (Nat.pos_of_ne_zero (degree_pos N))) (e.trans (value_one N).symm)

theorem value_weight (i j : Fin N) :
    element N (Code.weight (degree N) (modulusWord N) i j) =
      Formula.weight (table N).point i j := by
  have h := Nat.xor_lt_two_pow (Nat.lt_of_lt_of_le i.isLt (needed N))
    (Nat.lt_of_lt_of_le j.isLt (needed N))
  rw [Code.weight,value_inverse h,value_xor,value_point,value_point,Formula.weight,one_div]

theorem coefficient_correct (t : Slot (Fin N)) :
    coefficient (degree N) (modulusWord N) t =
      Formula.coeff (degree N) (table N).point t := by
  unfold coefficient
  dsimp only
  rw [trace_correct (times_small (code_size N).1 (code_size N).2 _ _)]
  simp only [value_times,value_weight,Formula.coeff,pow_two]

theorem generate_correct (N : ℕ) : generate N = gates (table N) := by
  unfold generate gates terms
  dsimp only
  apply List.map_congr_left
  intro t _
  rw [coefficient_correct]

theorem generate_size (N : ℕ) : (generate N).length ≤ N^4 := by
  rw [generate_correct]
  exact gate_bound _

theorem evaluate_correct (N : ℕ) : evaluate N = quartic N := by
  by_cases h : 5 ≤ N
  · rw [formula h,evaluate,generate_correct]
    funext x
    exact (bit_formula (table N) (by
      let : Finite (K N) :=
        Finite.of_injective (ordered N).equivFun (ordered N).equivFun.injective
      let := Fintype.ofFinite (K N)
      intro y
      rw [←order_field N,Nat.card_eq_fintype_card]
      exact FiniteField.pow_card y) x).symm
  · have e : (generate N).length = 0 := by
      rw [generate_correct,gate_count,show N/5 = 0 by omega,Nat.zero_mul]
    rw [small (Nat.lt_of_not_le h),evaluate,List.eq_nil_of_length_eq_zero e]
    rfl

theorem program_correct (N : ℕ) :
    Computes (program (generate N)) (quartic N) (4*(generate N).length) := by
  rw [←evaluate_correct]
  exact formula_computes _

theorem program_size (N : ℕ) :
    (∀ q, q ∈ Formula.states (generate N)) ∧
    (Formula.states (generate N)).length ≤ 16*(N^4+1) ∧ 4*(generate N).length ≤ 4*N^4 := by
  rw [states_length,Nat.mul_comm (_+1) 16]
  exact ⟨all_states _,Nat.mul_le_mul_left _ (Nat.succ_le_succ (generate_size N)),
    Nat.mul_le_mul_left _ (generate_size N)⟩

theorem executable_bounds (N : ℕ) (h : 5 ≤ N) : Bounds (evaluate N) := by
  rw [evaluate_correct]
  exact bounds N h

end Branching.Program.Family.Code
