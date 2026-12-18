import BitLimits

/-! All reduced field words have at most m bits. -/
namespace Branching.Program.Family.Code

variable {a p m : Nat}

theorem one_small (hm : 0 < m) : 1 < 2^m :=
  Nat.pow_le_pow_right (n:=2) (by decide) (show 1 ≤ m from hm)

theorem times_small (hp : p ≠ 0) (e : p.log2 = m) (a b : Nat) :
    times p a b < 2^m := by
  rw [←e]
  exact rem_bound _ hp

theorem squares_small (hp : p ≠ 0) (e : p.log2 = m)
    (ha : a < 2^m) (i : Nat) : squares p a i < 2^m := by
  cases i with
  | zero => exact ha
  | succ i => exact times_small hp e _ _

theorem inv_steps_small (hp : p ≠ 0) (e : p.log2 = m) (hm : 0 < m) (a i : Nat) :
    inverseSteps p a i < 2^m := by
  cases i with
  | zero => exact one_small hm
  | succ i => exact times_small hp e _ _

theorem inverse_small (hp : p ≠ 0) (e : p.log2 = m) (hm : 0 < m) (a : Nat) :
    inverse m p a < 2^m := by
  unfold inverse
  split
  · exact Nat.two_pow_pos _
  · exact inv_steps_small hp e hm _ _

theorem trace_small (hp : p ≠ 0) (e : p.log2 = m)
    (ha : a < 2^m) (i : Nat) : traceSteps p a i < 2^m := by
  induction i with
  | zero => exact Nat.two_pow_pos _
  | succ i ih => exact Nat.xor_lt_two_pow ih (squares_small hp e ha i)

end Branching.Program.Family.Code
