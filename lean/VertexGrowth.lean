import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.List

namespace Branching.Program.MainTheorems

private theorem square_le_two_pow {k : ℕ} (h : 4 ≤ k) : k*k ≤ 2^k := by
  induction k, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have t := Nat.mul_le_mul_left n (show 3 ≤ n by omega)
    rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.pow_succ]
    omega

/-- An explicit threshold, independent of the graph. -/
theorem vertex_growth {N c V : ℕ} (pos : 0 < c) (large : (4*c)*(8*c+4) ≤ N)
    (edges : 2^(N/c) ≤ V * ((N*2+1)*V) + 1) : 2^(N/(4*c)) ≤ V := by
  let r := N/(4*c)
  have hr : 8*c+4 ≤ r :=
    (Nat.le_div_iff_mul_le (by omega : 0 < 4*c)).2 (by rwa [Nat.mul_comm])
  have top : N < (r+1)*(4*c) :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < 4*c)).1 (Nat.lt_succ_self _)
  have hl : 4*r ≤ N/c := by
    apply (Nat.le_div_iff_mul_le pos).2
    rw [Nat.mul_comm 4 r, Nat.mul_assoc]
    exact Nat.div_mul_le_self _ _
  have hmul : N*2+1 ≤ 2^r := by
    have m := Nat.mul_le_mul_left (r+1) (show 8*c ≤ r-1 by omega)
    rw [Nat.mul_sub, Nat.mul_one, Nat.add_mul r 1 r, Nat.one_mul] at m
    rw [show (r+1)*(8*c) = 2*((r+1)*(4*c)) by
          rw [show 8*c = 2*(4*c) by omega, Nat.mul_left_comm]] at m
    have z := square_le_two_pow (k:=r) (by omega)
    omega
  apply Nat.le_of_not_gt
  intro hv
  have u := Nat.mul_le_mul (Nat.le_of_lt hv) (Nat.mul_le_mul hmul (Nat.le_of_lt hv))
  change V * ((N*2+1)*V) ≤ 2^r * (2^r * 2^r) at u
  rw [← Nat.pow_add, ← Nat.pow_add] at u
  have p : 2 ≤ 2^(r+(r+r)) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ r+(r+r) by omega)
  have d := Nat.pow_le_pow_right (by decide : 0 < 2) (show (r+(r+r))+1 ≤ N/c by omega)
  rw [Nat.pow_succ] at d
  omega

end Branching.Program.MainTheorems
