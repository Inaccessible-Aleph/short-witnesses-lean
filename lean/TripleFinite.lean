import TripleCosts

/-!
# The finite deterministic inequality for one trilinear form

For q the side of a grid, T ≤ kq² and 2^(66k+106)(k+1)(S+1)B ≤ q
imply correlation at most 4 · 2^(-B) in absolute value, for any
machine of at most 2^S states. All input reads are individual bit tests.
-/
open Lean.Grind
namespace Branching.Program.Three
open TraceBias TraceBias.Cube Branching.Program.Dyadic Color

variable {F K Q : Type} {n S p k B T : Nat}

/-- Segment count. -/
def segments (k B : Nat) := (k+1) * (2^(2*k+6) * B)

theorem segment_lower (k B : Nat) : B ≤ segments k B :=
  Nat.le_trans (Nat.le_mul_of_pos_left B (p2 _)) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

theorem fits (h : segments k B ≤ n) (ht : T ≤ k*n) :
    2^(2*k+6)*B * (T / segments k B + 1) ≤ n := by
  let p := segments k B
  have e := Nat.div_mul_le_self T p
  have d : p*(T/p+1) ≤ (k+1)*n := by
    rw [Nat.mul_add, Nat.mul_one, Nat.succ_mul, Nat.mul_comm p]
    exact Nat.add_le_add (Nat.le_trans e ht) h
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos k)
  rw [← Nat.mul_assoc]
  exact d

end Branching.Program.Three
