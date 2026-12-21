import BitEntropy
noncomputable section
namespace Branching.Program.Paper.Encoded.Coding
open Finset Witness TraceBias Real Filter
open scoped Classical Topology

variable {I J K V : Type} [Fintype I] [Fintype K] [Field K]
  {A : I → I → K} {owner : J → I} {code : J → K → Bool} {G : Graph J V}
  {T : ℕ} {s : Finset J} {v : ↥s → Bool} {x : I → K}

omit [Field K] in
theorem in_cell : x ∈ cells owner code s v ↔ ∀ j : ↥s, bits owner code x j.val = v j := by
  simp only [cells, mem_filter, mem_univ,true_and]

theorem right : x ∈ correct A owner code G T ↔ quad A x = 0 ∧ G.Short T (bits owner code x) := by
  simp only [correct,mem_filter,mem_univ,true_and]

theorem wrong : x ∈ errors A owner code G T ↔ quad A x ≠ 0 ∧ G.Short T (bits owner code x) := by
  simp only [errors,mem_filter,mem_univ,true_and]

omit [Fintype I] [Fintype K] [Field K] in
theorem frozen {C : Finset (I → K)} {i : I} {y : I → K}
    (h : (C.image fun u ↦ u i).card ≤ 1) (hx : x ∈ C) (hy : y ∈ C) : x i = y i :=
  card_le_one.mp h _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy)

theorem pos_upper (A : I → I → K) :
    (pos A).card ≤ Fintype.card K ^ Fintype.card I := by
  simpa [Fintype.card_fun] using card_le_univ (pos A)

end Branching.Program.Paper.Encoded.Coding
end
