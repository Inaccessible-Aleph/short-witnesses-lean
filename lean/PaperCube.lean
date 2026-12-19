import UniformCube
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators

/-!
# Identifying the input law with uniform counting measure
-/

namespace Branching.Program.Paper
open TraceBias TraceBias.Cube Information Witness Witness.Graph Branching.Program.Dyadic
open scoped Classical

variable {N : ℕ}

theorem cube_length {I : Type} (xs : List I) : (cubeList xs).length = 2^xs.length := by
  induction xs with
  | nil => simp [cubeList]
  | cons i xs ih => simp [cubeList,ih,pow_succ,Nat.mul_two]

theorem cube_all (N : ℕ) :
    (cubeList (List.finRange N)).toFinset = (Finset.univ : Finset (Bits (Fin N))) := by
  apply Finset.eq_univ_of_card
  rw [List.toFinset_card_of_nodup (cube_nodup (List.nodup_finRange N)),cube_length]
  simp [Bits]

noncomputable def events (E : Bits (Fin N) → Prop) := Finset.univ.filter E

/-- An event is counted once for each input, irrespective of witness multiplicity. -/
theorem count_inputs (E : Bits (Fin N) → Prop) :
    ((events E).card : Rat) = (2:Rat)^N * law (List.finRange N) (fun x ↦ ind (E x)) := by
  let ys := cubeList (List.finRange N)
  have h : (ys.filter (fun x ↦ decide (E x))).toFinset = events E := by
    ext x
    have mem : x ∈ ys := List.mem_toFinset.mp (by
      unfold ys
      rw [cube_all]
      simp)
    simp [events,mem]
  have n : ys.Nodup := cube_nodup (List.nodup_finRange N)
  rw [← h,List.toFinset_card_of_nodup (n.filter _)]
  change card (ys.filter (fun x ↦ decide (E x))) = _
  rw [card_filter]
  unfold ys
  rw [cube_total,List.length_finRange,eq_exp]

end Branching.Program.Paper
