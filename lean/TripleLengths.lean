import TripleFinite
import RateTargets

/-! Padding three q by q grids to every length. -/
namespace Branching.Program.Three

open Branching.Program.Dyadic Family

variable {C N S T m : Nat}

/-- The largest odd field degree m with 4 times 2^(2m) at most N, when N ≥ 16. -/
def width (N : Nat) := 2*((N.log2-4)/4)+1

def side (N : Nat) := 2^width N
def passes (N : Nat) := N.log2 / 512
def scale (N : Nat) := 2^(N.log2 / 16)

theorem odd_width (N : Nat) : ∃ i, width N = 2*i+1 := ⟨_, rfl⟩

theorem padded (h : 4 ≤ N.log2) :
    3*(side N * side N) ≤ N ∧ N ≤ 64*(side N * side N) := by
  have ne : N ≠ 0 := by
    intro z
    subst N
    contradiction
  have a := Nat.log2_self_le ne
  have b := Nat.lt_log2_self (n:=N)
  have u : 2^(2+(width N+width N)) ≤ N :=
    Nat.le_trans (p2_le (by unfold width; omega)) a
  have v : N ≤ 2^(6+(width N+width N)) :=
    Nat.le_trans (Nat.le_of_lt b) (p2_le (by unfold width; omega))
  rw [Nat.pow_add, Nat.pow_add 2 (width N)] at u v
  unfold side
  omega

theorem side_degree (N : Nat) : degree (side N) = width N := by
  have p : 1 ≤ width N := Nat.le_add_left _ _
  have h : 2 ≤ side N := p2_le p
  have a := minimal h
  have b := needed (side N)
  unfold side at a b ⊢
  have c := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp a
  have d := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp b
  omega

theorem poly_space (lc : C ≤ N.log2) (h : 1024 ≤ N.log2) :
    stateBits C N + 1 ≤ scale N := by
  let r := N.log2 / 16 - 12
  have a : N.log2 + 1 ≤ 64*r := by unfold r; omega
  have b := Nat.mul_le_mul a a
  have c := Nat.mul_le_mul_left (2^12) (square_le_power r (by unfold r; omega))
  have d : 2^12 * 2^r = scale N := by
    rw [← Nat.pow_add, show 12+r = N.log2/16 by unfold r; omega]
    rfl
  have e := Nat.mul_le_mul_right (N.log2+1) lc
  rw [d] at c
  unfold stateBits
  grind

theorem pay (h : 1024 ≤ N.log2) (u : S+1 ≤ scale N) :
    2^(66*passes N+106)*(passes N+1)*(S+1)*scale N ≤ side N := by
  let j := N.log2 / 16
  have a : 66*passes N + 106 ≤ 4*j := by unfold passes j; omega
  have b : passes N + 1 ≤ 2^j := by
    have r := square_le_power j (by unfold j; omega)
    have w : passes N + 1 ≤ j := by unfold passes j; omega
    exact Nat.le_trans w (Nat.le_trans (Nat.le_mul_of_pos_left _ (by omega)) r)
  apply Nat.le_trans (Nat.mul_le_mul_right (scale N)
    (Nat.mul_le_mul (Nat.mul_le_mul (p2_le a) b) u))
  change 2^(4*j) * 2^j * 2^j * 2^j ≤ 2^width N
  rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
  exact p2_le (by unfold width j; omega)

/-- A strict pass lower bound implies the stated time lower bound. -/
theorem strict_time (h : 1024 ≤ N.log2) (u : passes N * (side N * side N) < T) :
    N * N.log2 < 65536 * T := by
  have a := (padded (show 4 ≤ N.log2 by omega)).2
  have b : N.log2 ≤ 1024 * passes N := by unfold passes; omega
  have c := Nat.mul_le_mul a b
  have d := Nat.mul_lt_mul_of_pos_left u (by decide : 0 < 65536)
  grind

end Branching.Program.Three
