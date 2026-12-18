import ProbeRates

/-!
# Additive space and precision in the number of displacements
-/
namespace Branching.Program.Three.Probe
open Branching.Program.Dyadic Color
variable {k S B : Nat}

def slotBudget (k S B : Nat) := 2^(2*k+7)*(S+B)*segments k 4

theorem product_cost (k S B : Nat) :
    2^(4*bitsNeeded (k+3))*slotBudget k S B =
      2^(196*k+975)*(k+1)*(S+B) := by
  rw [slotBudget,segments,
    show 196*k+975 = 4*bitsNeeded (k+3)+(2*k+7)+(2*k+6)+2 by unfold bitsNeeded; omega]
  rw [Nat.pow_add 2 (4*bitsNeeded (k+3)+(2*k+7)+(2*k+6)) 2,
      Nat.pow_add 2 (4*bitsNeeded (k+3)+(2*k+7)) (2*k+6),
      Nat.pow_add 2 (4*bitsNeeded (k+3)) (2*k+7)]
  grind

theorem room_sum (k S B : Nat) : S + 3*length (2*k+3) B + B ≤ 2^(2*k+7)*(S+B) := by
  have j : 1 ≤ 2^(2*k+3+2) := p2 _
  have a := Nat.mul_le_mul_right (S+B) j
  have b := Nat.zero_le (2^(2*k+3+2)*S)
  rw [length, show 2*k+7 = 2*k+3+2+2 by omega, Nat.pow_add 2 (2*k+3+2) 2]
  grind

theorem lower_cost (k S : Nat) (hb : 0 < B) :
    segments k 4 ≤ slotBudget k S B := by
  unfold slotBudget
  exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (p2 _) (by omega))

theorem room_records (k S B : Nat) :
    (S+3*length (2*k+3) B)*segments k 4 + B ≤ slotBudget k S B := by
  have hp := segment_lower k 4
  have a := Nat.mul_le_mul_right (segments k 4) (room_sum k S B)
  rw [Nat.add_mul] at a
  exact Nat.le_trans (Nat.add_le_add_left (Nat.le_mul_of_pos_right B (by omega :
    0 < segments k 4)) _) a

theorem total_cost (k S B : Nat) :
    big ((S+3*length (2*k+3) B)*segments k 4)*(2*tiny (slotBudget k S B)) + 2*(3*tiny B)
      ≤ 8*tiny B := by
  have h := shift_small (room_records k S B)
  grind

end Branching.Program.Three.Probe
