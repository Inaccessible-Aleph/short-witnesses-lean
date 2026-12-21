import SplitMass

noncomputable section
namespace Branching.Program.Paper.Encoded.HarmonicBound.Separation
open Finset Witness TraceBias Real Filter Coding Reconstruction
open scoped Classical Topology

set_option maxHeartbeats 1300000

variable {I J K V : Type} [Fintype I] [Fintype J] [Field K] [Fintype K]
variable (A : I → I → K)

variable (owner : J → I) (code : J → K → Bool) (G : Graph J V) (T : ℕ)

def small (B : ℕ) : Finset (I → K) :=
  (correct A owner code G T).filter fun x ↦ ∃ s : Finset J, s.card ≤ T ∧
    ∏ i, (side owner code s x i).card ≤ B

theorem small_count (B : ℕ) :
    (small A owner code G T B).card ≤ B * monomials (Fintype.card J) T := by
  apply le_trans _ (Nat.mul_le_mul_left _ (dim_le (bits owner code) T))
  apply sparse_cover (small A owner code G T B) (polys (bits owner code) T)
  intro x hx
  obtain ⟨s,small,h⟩ := (mem_filter.mp hx).2
  refine ⟨_,pattern_mem (bits owner code) (bits owner code x) s ∅ (by simpa using small),?_,?_⟩
  · simp [pattern]
  apply le_trans _ h
  rw [← Fintype.card_piFinset]
  apply card_le_card
  intro y hy
  have a := (mem_filter.mp hy).2
  unfold pattern at a
  split at a
  · rename_i b
    apply Fintype.mem_piFinset.mpr
    intro i
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro j hj e
    subst i
    exact b.1 j hj
  · contradiction


def cutoff (n q : ℕ) := q*2^n

end Branching.Program.Paper.Encoded.HarmonicBound.Separation
end
