import QuarticProbeBudget
import QuarticProbeRegain

/-!
# A time, state and precision tradeoff for the three-block quartic
-/
open Lean.Grind
namespace Branching.Program.Quartic.Probe
open TraceBias TraceBias.Cube Finite Color Sample Three.Probe Branching.Program.Dyadic
open scoped Classical
variable {K Q : Type} [Field K] [IsCharP K 2] {P : Parts K}
  {n k m S B T : Nat}

theorem trade (hu : 3*n ≤ P.u.length) (hy : n ≤ P.y.length) (hz : n ≤ P.z.length)
    (period : ∀ x : K, x^(2^m) = x) (lo : n ≤ 2^m) (hi : 2^m ≤ 16*n)
    (hb : 0 < B) (cost : 2^(42*k+386)*(S+B) ≤ n)
    (D : Machine K Q) (qs : List Q) (hq : ∀ q, q ∈ qs) (size : qs.length ≤ 2^S)
    (ht : T ≤ 3*k*n) :
    -(8*tiny B) ≤ bias D P m T ∧ bias D P m T ≤ 8*tiny B := by
  have h := Nat.le_trans (Nat.mul_le_mul_right (S+B) (p2_le (power k))) cost
  have base := Nat.le_trans (Nat.le_mul_of_pos_right _ (show 0 < S+B by omega)) h
  have wd := field_width (large k) base lo hi
  obtain ⟨L,lu,ly,lz,H⟩ := local_sizes k base (by omega : n ≤ P.u.length) hy hz
  have hn := Nat.le_trans (p2_le (show 2*k+2 ≤ 10*depth k by unfold depth; omega)) base
  have slots : Three.segments k 4 ≤ n := by
    have b := sample_price k S B
    have a := lower_cost k S hb
    have p := Nat.le_trans (Nat.mul_le_mul_right (S+B)
      (p2_le (show 2*depth k ≤ 10*depth k by omega))) h
    omega
  have cap := Three.fits slots (show T/3 ≤ k*n by
    have u := Nat.div_mul_le_self T 3
    grind)
  rw [Nat.div_div_eq_div_mul] at cap
  obtain ⟨ns,np,nt,nc⟩ := schedule T (3*Three.segments k 4)
    (Nat.mul_pos (by decide) (Nat.lt_of_lt_of_le (by decide) (Three.segment_lower k 4)))
  have z := restore D ns L hn hu hy hz (by rw [nt]; exact ht) cap nc lu ly lz
    period wd.1 wd.2 (tiny_nn _) H qs hq size B
  rw [np,nt] at z
  have a := shift_small (final_price h)
  grind

end Branching.Program.Quartic.Probe
