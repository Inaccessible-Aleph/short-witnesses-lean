import SemanticLinear

/-!
# Linear costs on a uniform layer of coordinates

The tariff can depend jointly on the individual input and the coordinate.
It is fixed before the random layer is chosen.
-/
namespace Branching.Program.Information

open TraceBias TraceBias.Cube Certificate Logarithm Sample Color Branching.Program.Dyadic
open Witness Witness.Graph
open scoped Classical

variable {K X : Type} {us xs : List K} {j : Nat}

theorem ways_one (j : Nat) : ways j 1 = (j:Rat) := by
  induction j with
  | zero => rw [ways]; rfl
  | succ j ih =>
    rw [ways,ih,ways,Rat.natCast_add]
    grind

theorem restrict_count (nd : us.Nodup) (sub : xs.Sublist us) (f : K → Rat) :
    Mass.count xs f = Mass.count us (fun i ↦ ind ([i] ⊆ xs) * f i) := by
  induction sub with
  | slnil => rfl
  | @cons xs us i h ih =>
    obtain ⟨ni,nu⟩ := List.nodup_cons.mp nd
    have ne : ¬ [i] ⊆ xs := fun e ↦ ni (h.subset (e List.mem_cons_self))
    rw [Mass.count_cons, ind_off ne,Rat.zero_mul,Rat.zero_add,ih nu]
  | @cons_cons xs us i h ih =>
    obtain ⟨ni,nu⟩ := List.nodup_cons.mp nd
    have hi : [i] ⊆ i::xs := by simp
    rw [Mass.count_cons,Mass.count_cons,ind_on hi,Rat.one_mul,ih nu]
    apply congrArg (fun q ↦ f i + q)
    apply count_agree
    intro z hz
    have ne : z ≠ i := by intro e; exact ni (e ▸ hz)
    simp [ne]

theorem weighted_layer (nd : us.Nodup) (hj : 0 < j) (small : j ≤ us.length)
    (f : K → Rat) :
    card us * layer us j (fun xs ↦ Mass.count xs f) = (j:Rat)*Mass.count us f := by
  have e : layer us j (fun xs ↦ Mass.count xs f) =
      layer us j (fun xs ↦ Mass.count us (fun i ↦ ind ([i] ⊆ xs) * f i)) :=
    layer_eq small (fun _ u _ ↦ restrict_count nd u f)
  rw [e,Mass.commute_count,←Mass.scale,←Mass.scale]
  apply count_agree
  intro i hi
  have sub : [i].Sublist us := List.singleton_sublist.mpr hi
  have a := inclusion_exact nd sub (show [i].length ≤ j from hj) small
  rw [List.length_singleton,ways_one,ways_one] at a
  rw [Mass.right,←Rat.mul_assoc,card,a]

noncomputable def tariff (g : X → K → Rat) (ls : List X) (xs : List K) :=
  Mass.count ls (fun x ↦ Mass.count xs (g x))

theorem tariff_layer (nd : us.Nodup) (hj : 0 < j) (small : j ≤ us.length)
    (g : X → K → Rat) (ls : List X) :
    card us * layer us j (tariff g ls) = (j:Rat)*tariff g ls us := by
  unfold tariff
  rw [Mass.commute_count,←Mass.scale,←Mass.scale]
  exact count_agree _ _ _ (fun x _ ↦ weighted_layer nd hj small _)

theorem tariff_cap (nd : us.Nodup) (hj : 0 < j) (small : j ≤ us.length)
    {g : X → K → Rat} {ls : List X} {c : Rat}
    (h : tariff g ls us ≤ card us * c) :
    layer us j (tariff g ls) ≤ (j:Rat)*c := by
  apply Rat.le_of_mul_le_mul_left _ (show 0 < card us from rn (by omega))
  rw [tariff_layer nd hj small]
  have := Rat.mul_le_mul_of_nonneg_left h (Rat.natCast_nonneg (a:=j))
  grind

end Branching.Program.Information
