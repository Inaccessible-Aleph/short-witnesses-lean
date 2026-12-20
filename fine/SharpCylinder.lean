import BitRank
import SymbolBall

/-! Union bound with separate costs for thin cylinders and distinct short errors. -/
noncomputable section
namespace Branching.Program.Paper.Encoded
open Finset Witness TraceBias
open scoped Classical

variable {I J K Q : Type} [Fintype I] [Fintype J] [Field K] [Fintype K] [Nonempty I]
variable (A : I → I → K)

theorem thin (mix : ∀ i j, i ≠ j → A i j + A j i ≠ 0)
    (C E : Finset (I → K)) (rect : box C) (err : ∀ x ∈ C, quad A x ≠ 0 → x ∈ E)
    {x} (hx : x ∈ C) (ok : x ∉ E) (far : x ∉ nearby E) : C.card ≤ Fintype.card K := by
  have both : ¬ ∃ i j, i ≠ j ∧ 1 < (C.image fun x ↦ x i).card ∧
      1 < (C.image fun x ↦ x j).card := by
    rintro ⟨i,j,ne,h,k⟩
    exact far (close A C E rect err i j ne (mix i j ne) h k hx ok)
  have key : ∃ i, ∀ j, j ≠ i → (C.image fun x ↦ x j).card ≤ 1 := by
    by_cases any : ∃ i, 1 < (C.image fun x ↦ x i).card
    · obtain ⟨i,h⟩ := any
      exact ⟨i,fun j ne ↦ le_of_not_gt fun z ↦ both ⟨i,j,ne.symm,h,z⟩⟩
    · exact ⟨Classical.arbitrary I,fun j _ ↦ le_of_not_gt fun z ↦ any ⟨j,z⟩⟩
  obtain ⟨i,h⟩ := key
  rw [← card_univ]
  apply card_le_card_of_injOn (fun x ↦ x i) (fun _ _ ↦ mem_univ _)
  intro x hx y hy eq
  funext j
  by_cases e : j = i
  · subst j; exact eq
  · exact (card_le_one.mp (h j e)) _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy)


variable (owner : J → I) (code : J → K → Bool) (G : Graph J Q) (T : ℕ)

theorem remote (mix : ∀ i j, i ≠ j → A i j + A j i ≠ 0) :
    (correct A owner code G T \ nearby (errors A owner code G T)).card ≤
      Fintype.card K * monomials (Fintype.card J) T := by
  let L := correct A owner code G T \ nearby (errors A owner code G T)
  let P := polys (bits owner code) T
  apply le_trans _ (Nat.mul_le_mul_left _ (dim_le (bits owner code) T))
  apply sparse_cover L P
  intro x hx
  obtain ⟨good,far⟩ := mem_sdiff.mp hx
  obtain ⟨eq,w,path,fit,len⟩ := (mem_filter.mp good).2
  let s := (w.map Prod.fst).toFinset
  let v := bits owner code x
  let C := cells owner code s (fun j ↦ v j.val)
  have h : ∀ y ∈ C, G.Short T (bits owner code y) := by
    intro y hy
    refine ⟨w,path,?_,len⟩
    intro l hl
    have j : l.1 ∈ s := List.mem_toFinset.mpr (List.mem_map_of_mem hl)
    exact ((mem_filter.mp hy).2 ⟨l.1,j⟩).trans (fit l hl)
  have small : s.card ≤ T := (List.toFinset_card_le _).trans (by simpa using len)
  have no : x ∉ errors A owner code G T := fun h ↦ (mem_filter.mp h).2.1 eq
  have bound : C.card ≤ Fintype.card K :=
    thin A mix C _ (product _ _ _ _) (fun y hy ne ↦ mem_filter.mpr ⟨mem_univ _,ne,h y hy⟩)
      (mem_filter.mpr ⟨mem_univ x,fun _ ↦ rfl⟩) no far
  refine ⟨_,pattern_mem (bits owner code) v s ∅ (by simpa using small),?_,?_⟩
  · simp [pattern,v]
  · apply le_trans _ bound
    apply card_le_card
    intro y hy
    have a := (mem_filter.mp hy).2
    unfold pattern at a
    split at a
    · rename_i b
      exact mem_filter.mpr ⟨mem_univ _,fun j ↦ b.1 j.val j.property⟩
    · contradiction

theorem sharp (mix : ∀ i j, i ≠ j → A i j + A j i ≠ 0) :
    (correct A owner code G T).card ≤
    min (patterns (Fintype.card J) T * max (Fintype.card K) (4*(errors A owner code G T).card))
      (Fintype.card K * monomials (Fintype.card J) T +
        volume (Fintype.card I) (Fintype.card K) * (errors A owner code G T).card) := by
  refine le_min (count A owner code G T mix) ?_
  let E := errors A owner code G T
  let H := correct A owner code G T
  have sub : H ⊆ H \ nearby E ∪ nearby E := by
    intro x hx
    by_cases e : x ∈ nearby E
    · exact mem_union_right _ e
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,e⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (remote A owner code G T mix) (nearby_le E)))

end Branching.Program.Paper.Encoded
end
