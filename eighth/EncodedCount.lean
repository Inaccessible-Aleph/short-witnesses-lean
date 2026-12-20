import Cylinder
import WitnessGraph

noncomputable section
namespace Branching.Program.Paper.Encoded
open Finset TraceBias Witness
open scoped Classical
variable {I J K Q : Type} [Fintype I] [Fintype J] [Field K] [Fintype K]

/-- The number of distinct consistent partial words, even when a graph has cycles. -/
def patterns (M T : ℕ) := ∑ k ∈ range (min T M + 1), M.choose k * 2^k

theorem cover_count {X : Type} {T B : ℕ} (L : Finset X)
    (F : ∀ s : Finset J, (↥s → Bool) → Finset X)
    (small : ∀ s v, (F s v).card ≤ B)
    (hit : ∀ x ∈ L, ∃ s : Finset J, s.card ≤ T ∧ ∃ v, x ∈ F s v) :
    L.card ≤ patterns (Fintype.card J) T * B := by
  let piece (s : Finset J) := univ.biUnion (F s)
  let level (k : ℕ) := (powersetCard k (univ : Finset J)).biUnion piece
  let R := range (min T (Fintype.card J) + 1)
  have h (s : Finset J) : (piece s).card ≤ 2^s.card * B := by
    apply card_biUnion_le.trans
    simpa [Fintype.card_fun] using sum_le_card_nsmul univ (fun v ↦ (F s v).card)
      B (fun v _ ↦ small s v)
  have a (k : ℕ) : (level k).card ≤ (Fintype.card J).choose k * 2^k * B := by
    apply card_biUnion_le.trans
    rw [mul_assoc]
    simpa only [card_powersetCard,card_univ,smul_eq_mul] using
      sum_le_card_nsmul (powersetCard k (univ : Finset J)) (fun s ↦ (piece s).card)
        (2^k * B) (fun s hs ↦ by rw [← (mem_powersetCard.mp hs).2]; exact h s)
  have sub : L ⊆ R.biUnion level := by
    intro x hx
    obtain ⟨s,t,v,y⟩ := hit x hx
    have r : s.card ∈ R := mem_range.mpr (Nat.lt_succ_of_le (le_min t (card_le_univ s)))
    exact mem_biUnion.mpr ⟨_,r,mem_biUnion.mpr ⟨s,mem_powersetCard.mpr
      ⟨subset_univ s,rfl⟩,mem_biUnion.mpr ⟨v,mem_univ _,y⟩⟩⟩
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  rw [patterns,Finset.sum_mul]
  exact Finset.sum_le_sum (fun k _ ↦ a k)

variable (A : I → I → K) (owner : J → I) (code : J → K → Bool)
    (G : Graph J Q) (T : ℕ)

def bits (x : I → K) : Bits J := fun j ↦ code j (x (owner j))

def cells (s : Finset J) (v : ↥s → Bool) :=
  univ.filter (fun x : I → K ↦ ∀ j : ↥s, bits owner code x j.val = v j)

omit [Fintype J] in
theorem product (s : Finset J) (v : ↥s → Bool) : box (cells owner code s v) := by
  intro i p x hx h
  obtain ⟨y,hy,e⟩ := mem_image.mp h
  refine mem_filter.mpr ⟨mem_univ _,fun j ↦ ?_⟩
  by_cases z : owner j.val = i
  · have a := (mem_filter.mp hy).2 j
    simp only [bits,z,same,← e] at a ⊢
    exact a
  · simpa only [bits,other i p x z] using (mem_filter.mp hx).2 j

def correct := univ.filter (fun x : I → K ↦ quad A x = 0 ∧ G.Short T (bits owner code x))
def errors := univ.filter (fun x : I → K ↦ quad A x ≠ 0 ∧ G.Short T (bits owner code x))

/-- Errors are counted as distinct valid inputs. No bound on states, paths or long errors. -/
theorem count [Nonempty I] (mix : ∀ i j, i ≠ j → A i j + A j i ≠ 0) :
    (correct A owner code G T).card ≤ patterns (Fintype.card J) T *
      max (Fintype.card K) (4*(errors A owner code G T).card) := by
  let good (C : Finset (I → K)) := ∀ x ∈ C, G.Short T (bits owner code x)
  let F (s : Finset J) (v : ↥s → Bool) :=
    if good (cells owner code s v) then cells owner code s v else ∅
  apply cover_count _ F
  · intro s v
    unfold F
    split
    · rename_i h
      exact cylinder A mix _ _ (product owner code s v)
        (fun x hx e ↦ mem_filter.mpr ⟨mem_univ _,e,h x hx⟩)
    · simp
  · intro x hx
    obtain ⟨w,path,fit,len⟩ := (mem_filter.mp hx).2.2
    let s := (w.map Prod.fst).toFinset
    let v : ↥s → Bool := fun j ↦ bits owner code x j.val
    have h : good (cells owner code s v) := by
      intro y hy
      refine ⟨w,path,?_,len⟩
      intro l hl
      have j : l.1 ∈ s := List.mem_toFinset.mpr (List.mem_map_of_mem hl)
      exact ((mem_filter.mp hy).2 ⟨l.1,j⟩).trans (fit l hl)
    have small : s.card ≤ T := (List.toFinset_card_le _).trans (by simpa using len)
    refine ⟨s,small,v,?_⟩
    simp only [F, h, ↓reduceIte]
    exact mem_filter.mpr ⟨mem_univ _,fun _ ↦ rfl⟩

/-- The error-free numerator. Long accepting paths need not be sound. -/
theorem sound [Nonempty I] (mix : ∀ i j, i ≠ j → A i j + A j i ≠ 0)
    (h : ∀ x, G.Short T (bits owner code x) → quad A x = 0) :
    (correct A owner code G T).card ≤ patterns (Fintype.card J) T * Fintype.card K := by
  have z : errors A owner code G T = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    have e := (mem_filter.mp hx).2
    exact e.1 (h x e.2)
  simpa [z] using count A owner code G T mix

end Branching.Program.Paper.Encoded
end
