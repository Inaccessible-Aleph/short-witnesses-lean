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

end Branching.Program.Family.Code
