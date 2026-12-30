import SparseTableBase

/-!
# Each sampled address costs at most the mean number of visits
-/
open Lean.Grind
namespace Branching.Program.Quartic.SparseTable
open TraceBias TraceBias.Cube Finite Color Sample Three.Probe Branching.Program.Dyadic
open Branching.Program.Quartic.Probe
open scoped Classical

variable {K : Type} {ls : List (List K)} {v l : Nat}

theorem degree_cap (i : K) (ls : List (List K)) : degree i ls ≤ ls.length := by
  induction ls with
  | nil => exact Nat.le_refl _
  | cons a ls ih =>
    by_cases e : i ∈ a <;> simp [degree,e] <;> omega

noncomputable def spend (v : Nat) (ls : List (List K)) (i : K) :=
  growth v ^ degree i ls

theorem unit_cost (xs : List K) (ne : xs ≠ []) (nd : xs.Nodup)
    (hb : visits xs ls ≤ 3*l*xs.length) :
    (Mass.uniform xs ne fun i ↦ (degree i ls : Rat)) ≤ (3*l:Nat) := by
  rw [Mass.uniform_eval,size_cast]
  have p : 0 < (xs.length:Rat) := by
    have a := Rat.natCast_le_natCast.mpr (show 1 ≤ xs.length by
      cases xs with
      | nil => contradiction
      | cons => simp)
    grind
  have h := Rat.le_trans (degree_total xs nd ls) (Rat.natCast_le_natCast.mpr hb)
  rw [Rat.natCast_mul] at h
  have k := Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt (Rat.inv_pos.mpr p))
  rw [Rat.mul_comm ((3*l:Nat):Rat),← Rat.mul_assoc,Rat.inv_mul_cancel _ (Rat.ne_of_gt p),
    Rat.one_mul] at k
  exact k

theorem one_cost (xs : List K) (ne : xs ≠ []) (nd : xs.Nodup)
    (hb : visits xs ls ≤ 3*l*xs.length) (hv : 2 ≤ v) (hp : ls.length = 2^v) :
    Mass.uniform xs ne (spend v ls) ≤ growth v ^ (6*l) := by
  let μ := Mass.uniform xs ne
  have a := (Mass.uniform_avg xs ne)
  have u : μ (spend v ls) ≤ μ (fun i ↦ 1+2*coinage v*(degree i ls:Rat)) :=
    μ.mono _ _ (fun i ↦ slow hv (Nat.le_trans (degree_cap i ls) (Nat.le_of_eq hp)))
  rw [Mass.add,Mass.scale,a.const] at u
  have r : 0 ≤ coinage v := tiny_nn _
  have b := Rat.mul_le_mul_of_nonneg_left (unit_cost xs ne nd hb)
    (show 0 ≤ 2*coinage v by grind)
  refine Rat.le_trans ?_ (rise v (6*l))
  change μ (spend v ls) ≤ _
  unfold μ at u ⊢
  simp only [Rat.natCast_mul] at b ⊢
  grind

end Branching.Program.Quartic.SparseTable
