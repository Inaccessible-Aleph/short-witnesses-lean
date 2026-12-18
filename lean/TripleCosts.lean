import TripleBound
import DyadicFeasible

/-!
# Scalar parameters for three sampled displacements

Write q for the number of points on a side, n = q². If T ≤ k n,
a surviving fraction of at least 2^(-2k-3) suffices in each block.
The field condition 2^(64k+100) t ≤ q pays for all three normalizations.
-/
namespace Branching.Program.Three

open TraceBias TraceBias.Cube Branching.Program.Dyadic Triple Color

variable {F K : Type} {t k q n u : Nat}

def cutoff (k t : Nat) := tiny ((2*k+3)*t)
def rho (k : Nat) := tiny (32*k+48)

theorem rho_range (k : Nat) : 0 < rho k ∧ rho k ≤ 1 :=
  ⟨tiny_pos _, Rat.le_trans (tiny_anti (Nat.zero_le _)) (by rw [tiny0]; exact Rat.le_refl)⟩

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

theorem eighth_cutoff (k t : Nat) :
    eighth (cutoff k t * cutoff k t * cutoff k t * tiny t) = tiny ((48*k+80)*t) := by
  simp only [eighth, sq, cutoff, tiny_prod]
  congr 1
  grind

theorem budget (D : Deck F) (ht : 0 < t) (h : 2^(64*k+100) * t ≤ D.items.length) :
    (D.items.length : Rat)⁻¹ * ↑(t+t) ≤ rho k * rho k ∧
    D.error t (rho k) ≤ eighth (cutoff k t * cutoff k t * cutoff k t * tiny t) := by
  have qpos := Nat.lt_of_lt_of_le (Nat.mul_pos (p2 _) ht) h
  have hx : 2^(32*k+48+(32*k+48)) * (t+t) ≤ D.items.length := by
    rw [← Nat.two_mul t, ← Nat.mul_assoc, ← Nat.pow_succ]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (p2_le (by omega))) h
  have hy : 2^(32*k+47) * (8*t) ≤ D.items.length := by
    rw [← Nat.mul_assoc, show 8 = (2 : Nat)^3 by decide, ← Nat.pow_add]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (p2_le (by omega))) h
  refine ⟨by rw [rho, tiny_prod]; exact small_ratio hx qpos, ?_⟩
  have u : D.scale t ≤ tiny (32*k+47) := small_ratio hy qpos
  have nn : 0 ≤ D.scale t :=
    Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr D.pos)) Rat.natCast_nonneg
  have v := sq_mono (Rat.pow_nonneg nn) (pow_mon t nn u)
  unfold sq at v
  rw [power_tiny, tiny_prod, ← Nat.mul_add] at v
  have z : 2 * rho k ≤ tiny (32*k+47) :=
    shift_small (u:=1) (show 1 + (32*k+47) ≤ 32*k+48 by omega)
  have y := pow_mon (t+t) (Rat.mul_nonneg (by decide) (Rat.le_of_lt (rho_range k).1)) z
  rw [power_tiny] at y
  have exp : 2 + (48*k+80)*t ≤ (32*k+47)*(t+t) := by
    have e : (32*k+47)*(t+t) = (48*k+80)*t + (16*k+14)*t := by grind
    have a := Nat.le_mul_of_pos_right (16*k+14) ht
    omega
  have cost := shift_small exp
  rw [show big 2 = 4 by decide +kernel] at cost
  rw [eighth_cutoff, Deck.error, sq]
  have := tiny_nn ((32*k+47)*(t+t))
  grind

theorem grid_safe (D : Deck F) (f : F × F → K) (hf : Function.Injective f) (t k : Nat)
    (hn : 2^(2*k+2) ≤ D.grid.length) :
    Safe (D.arm f t) (D.grid.map f) (cutoff k t) (threshold D.grid.length (2*k)) := by
  apply motion_safe _ _ _ _ _ (map_nodup f hf D.grid_nd)
  rw [cutoff, ← power_tiny]
  exact pow_mon t (tiny_nn _) (sample_ratio hn)

end Branching.Program.Three
