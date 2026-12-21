import TripleGrid
import DyadicFeasible

/-!
# Scalar parameters for three sampled displacements

Write q for the number of points on a side, n = q². If T ≤ k n,
a surviving fraction of at least 2^(-2k-3) suffices in each block.
The field condition 2^(64k+100) t ≤ q pays for all three normalizations.
-/
namespace Branching.Program.Three

open TraceBias TraceBias.Cube Branching.Program.Dyadic Color

variable {F K : Type} {t k q n u : Nat}

theorem small_ratio {r u : Nat} (h : 2^u * r ≤ q) (hq : 0 < q) :
    (q : Rat)⁻¹ * (r : Rat) ≤ tiny u := by
  have a := cast_scale h
  have b : 0 < (q : Rat) := by
    have := Rat.natCast_le_natCast.mpr (show 1 ≤ q from hq)
    grind
  have c := Rat.mul_le_mul_of_nonneg_left a (Rat.le_of_lt (Rat.inv_pos.mpr b))
  rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt b)] at c
  apply le_tiny
  grind

theorem sample_ratio (hn : 2^(u+2) ≤ n) :
    tiny (u+3) ≤ (n : Rat)⁻¹ * (threshold n u : Rat) := by
  have a := cast_lower (low_threshold hn)
  have b : 0 < (n : Rat) := by
    have := Rat.le_trans (big_one _) (show big (u+2) ≤ (n : Rat) by
      rw [big_cast]; exact Rat.natCast_le_natCast.mpr hn)
    grind
  have c := Rat.mul_le_mul_of_nonneg_left a (Rat.le_of_lt (Rat.inv_pos.mpr b))
  have e := Rat.inv_mul_cancel _ (Rat.ne_of_gt b)
  rw [Rat.mul_comm (tiny _) _, ← Rat.mul_assoc, e, Rat.one_mul] at c
  exact c

end Branching.Program.Three
