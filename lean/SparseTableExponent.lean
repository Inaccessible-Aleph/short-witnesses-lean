import SparseTableReadout

/-!
# A direct time bound in the logarithm of N divided by space plus precision
-/
open Lean.Grind
namespace Branching.Program.Quartic.SparseTable
open TraceBias TraceBias.Cube Finite Color Sample Three.Probe Branching.Program.Dyadic
open Branching.Program.Quartic.Probe
open scoped Classical

variable {S B n l j L N T : Nat}

theorem square_fee (h : l ≤ L) (r : j = L.log2) :
    surcharge l ≤ 2^(2*j+10) := by
  have u := Nat.lt_log2_self (n:=L)
  have v : l+1 ≤ 2^(j+1) := by rw [r]; omega
  have a : surcharge l ≤ 2^8*((l+1)*(l+1)) := by
    unfold surcharge
    have h1 := Nat.zero_le (l*l)
    grind
  refine Nat.le_trans a ?_
  have z := Nat.mul_le_mul_left (2^8) (Nat.mul_le_mul v v)
  rw [← Nat.pow_add,← Nat.pow_add] at z
  rw [show 8+(j+1+(j+1))=2*j+10 by omega] at z
  exact z

def height (L : Nat) := (L-(2*L.log2+14))/10

def reserveBits (L : Nat) := 96 + L.log2

theorem enough_space (hb : 0 < B) (e : L = logRatio N (S+B))
    (r : 512 + 7*L.log2 ≤ L) :
    2^(10*height L)*(S+surcharge (height L)*B) ≤ N/5 := by
  have h : 0 < N/(S+B) := by
    apply Classical.byContradiction
    intro t
    have a : N/(S+B) = 0 := Nat.eq_zero_of_not_pos t
    rw [e,logRatio,a] at r
    have z : (0:Nat).log2 = 0 := rfl
    omega
  have budget : 2^L * (S+B) ≤ N := by
    rw [e,logRatio]
    exact (Nat.le_div_iff_mul_le (show 0 < S+B by omega)).mp (Nat.log2_self_le (Nat.ne_of_gt h))
  have z := square_fee (show height L ≤ L by unfold height; omega) (rfl : L.log2 = L.log2)
  have p := Nat.le_mul_of_pos_left S (p2 (2*L.log2+10))
  have f : S+surcharge (height L)*B ≤ 2^(2*L.log2+10)*(S+B) := by
    rw [Nat.mul_add]
    exact Nat.add_le_add p (Nat.mul_le_mul_right B z)
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 5)).mpr
  refine Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ f) (show 5 ≤ 2^4 by decide)) ?_
  rw [← Nat.mul_assoc,Nat.mul_right_comm _ (S+B),← Nat.pow_add,← Nat.pow_add]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (p2_le (by unfold height; omega))) budget

theorem enough_room (r : 512+7*L.log2 ≤ L) :
    96 ≤ reserveBits L ∧ reserveBits L ≤ 2*height L ∧
    2^28*height L ≤ 2^reserveBits L := by
  have h : height L ≤ 2^(L.log2+1) := by
    have := Nat.lt_log2_self (n:=L)
    unfold height
    omega
  unfold reserveBits
  refine ⟨by omega,by unfold height; omega,Nat.le_trans (Nat.mul_le_mul_left (2^28) h) ?_⟩
  rw [← Nat.pow_add]
  exact p2_le (by omega)

end Branching.Program.Quartic.SparseTable
