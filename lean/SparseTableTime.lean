import SparseTableExponent

/-!
# Absorb the rounding terms without a lower bound on N divided by S+B
-/
open Lean.Grind
namespace Branching.Program.Quartic.SparseTable
open TraceBias TraceBias.Cube Finite Color Sample Three.Probe Branching.Program.Dyadic
open Branching.Program.Quartic.Probe
open scoped Classical

variable {S B N L T : Nat}

theorem close_time (hn : 0 < N) (hL : L ≤ N)
    (h : 50*T+3*N*(512+7*L.log2) ≤ 3*N*L) :
    512+7*L.log2 ≤ L ∧
    2*T + 3*reserveBits L*(N/5) ≤ 6*height L*(N/5) := by
  have pos : 0 < 3*N := by omega
  have r := Nat.le_of_mul_le_mul_left
    (Nat.le_trans (Nat.le_add_left _ _) h) pos
  refine ⟨r,?_⟩
  let n := N/5
  have lo : 5*n ≤ N := Nat.mul_div_le N 5
  have hi : N ≤ 5*n+4 := by unfold n; omega
  have a : L ≤ 9*n := by omega
  have b := Nat.mul_le_mul_right L hi
  have c := Nat.mul_le_mul_right (512+7*L.log2) lo
  have d := Nat.mul_le_mul_right n (show L ≤ 10*height L+2*L.log2+23 by
    unfold height; omega)
  change 2*T+3*reserveBits L*n ≤ 6*height L*n
  unfold reserveBits
  grind

def early (N S B T : Nat) : Prop :=
  let L := logRatio N (S+B)
  50*T + 3*N*(512 + 7*L.log2) ≤ 3*N*L

theorem choose_time (hn : 0 < N) (hb : 0 < B) (t : early N S B T) :
    ∃ l k : Nat, 96 ≤ k ∧ k ≤ 2*l ∧ 2^28*l ≤ 2^k ∧
      2^(10*l)*(S+surcharge l*B) ≤ N/5 ∧
      2*T + 3*k*(N/5) ≤ 6*l*(N/5) := by
  let L := logRatio N (S+B)
  have hL : L ≤ N := Nat.le_trans (Nat.log2_le_self _) (Nat.div_le_self _ _)
  obtain ⟨r,u⟩ := close_time hn hL t
  obtain ⟨a,b,c⟩ := enough_room r
  exact ⟨height L,reserveBits L,a,b,c,enough_space hb rfl r,u⟩

end Branching.Program.Quartic.SparseTable
