import PairDecode

noncomputable section
namespace Branching.Program.Paper.Encoded.HarmonicBound
open Finset Witness TraceBias Real Filter Coding Reconstruction
open scoped Classical Topology

variable {I J K V : Type} [Fintype I] [Fintype J] [Field K] [Fintype K]
variable (A : I → I → K)

variable (owner : J → I) (code : J → K → Bool) (G : Graph J V) (T : ℕ)
def side (s : Finset J) (x : I → K) (i : I) :=
  univ.filter fun a ↦ ∀ j ∈ s, owner j = i → code j a = code j (x i)

def light : Finset (I → K) :=
  (correct A owner code G T).filter fun x ↦ ∃ s : Finset J, s.card ≤ T ∧
    ∏ i, (side owner code s x i).card ≤ Fintype.card K

theorem light_count :
    (light A owner code G T).card ≤ Fintype.card K * monomials (Fintype.card J) T := by
  apply le_trans _ (Nat.mul_le_mul_left _ (dim_le (bits owner code) T))
  apply sparse_cover (light A owner code G T) (polys (bits owner code) T)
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

set_option maxHeartbeats 800000 in
theorem charged (zero : ∀ i, A i i = 0) (mix : ∀ i j, i ≠ j → A i j + A j i ≠ 0)
    {x : I → K} (hx : x ∈ correct A owner code G T \ light A owner code G T) :
    1 ≤ singles A (errors A owner code G T) x +
      pairs A (errors A owner code G T) x / (2 * gain (Fintype.card K)) := by
  let E := errors A owner code G T
  have gp := gain_pos (Fintype.one_lt_card (α:=K))
  by_cases close : 1 ≤ singles A E x
  · exact close.trans (le_add_of_nonneg_right (div_nonneg (sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ Nat.cast_nonneg _) (mul_pos two_pos gp).le))
  obtain ⟨good,out⟩ := mem_sdiff.mp hx
  obtain ⟨ok,w,path,fit,len⟩ := right.mp good
  let s := (w.map Prod.fst).toFinset
  let B := side owner code s x
  have mem (i : I) : x i ∈ B i := mem_filter.mpr ⟨mem_univ _,fun _ _ _ ↦ rfl⟩
  have err (y : I → K) (hy : ∀ i, y i ∈ B i) (bad : quad A y ≠ 0) : y ∈ E := by
    refine wrong.mpr ⟨bad,w,path,?_,len⟩
    intro l hl
    have j : l.1 ∈ s := List.mem_toFinset.mpr (List.mem_map_of_mem hl)
    exact ((mem_filter.mp (hy (owner l.1))).2 l.1 j rfl).trans (fit l hl)
  have large : Fintype.card K < ∏ i, (B i).card := by
    apply lt_of_not_ge
    intro h
    exact out (mem_filter.mpr ⟨good,s,(List.toFinset_card_le _).trans (by simpa using len),h⟩)
  refine le_add_of_nonneg_of_le (sum_nonneg fun i _ ↦ Nat.cast_nonneg _) ?_
  rw [one_le_div (by positivity)]
  apply (pair_weight Fintype.one_lt_card (fun i ↦ (B i).card)
    (fun i ↦ card_pos.mpr ⟨_,mem i⟩) (fun i ↦ card_le_univ _) large).trans
  exact sum_le_sum (fun i _ ↦ sum_le_sum fun j hj ↦
    pair_count A zero mix E x ok B mem err (lt_of_not_ge close) i j (mem_erase.mp hj).1.symm)

def factor (n q : ℕ) : ℝ := n + (n:ℝ) * ((n-1:ℕ):ℝ) / (2 * gain q)

theorem split_count (zero : ∀ i, A i i = 0) (mix : ∀ i j, i ≠ j → A i j + A j i ≠ 0) :
    ((correct A owner code G T).card:ℝ) ≤ (light A owner code G T).card +
      factor (Fintype.card I) (Fintype.card K) * (errors A owner code G T).card := by
  let E := errors A owner code G T
  let P := correct A owner code G T
  let L := light A owner code G T
  let H := P \ L
  have h : H.card + L.card = P.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have gp := gain_pos (Fintype.one_lt_card (α:=K))
  have s : ∑ x ∈ H, singles A E x ≤ (Fintype.card I:ℝ)*E.card := by
    unfold singles
    rw [sum_comm]
    simpa using sum_le_sum (s:=univ) (fun i _ ↦ mass_sum A E H {i})
  have p : ∑ x ∈ H, pairs A E x ≤ (Fintype.card I:ℝ) * (((Fintype.card I-1:ℕ):ℝ)*E.card) := by
    unfold pairs
    rw [sum_comm]
    have r (i : I) : ∑ x ∈ H, ∑ j ∈ univ.erase i, mass A E {i,j} x ≤
        ((Fintype.card I - 1 : ℕ):ℝ) * E.card := by
      rw [sum_comm]
      simpa [card_erase_of_mem] using sum_le_sum (s:=univ.erase i) (fun j _ ↦ mass_sum A E H {i,j})
    simpa using sum_le_sum (s:=univ) (fun i _ ↦ r i)
  have a := sum_le_sum (s:=H) (fun _ hx ↦ charged A owner code G T zero mix hx)
  rw [sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,← sum_div] at a
  have z := a.trans (add_le_add s (div_le_div_of_nonneg_right p (by positivity)))
  change (P.card:ℝ) ≤ L.card + factor _ _ * E.card
  rw [← h,Nat.cast_add,add_comm]
  apply add_le_add_right
  unfold factor
  exact z.trans (by apply le_of_eq; ring)

theorem all_codes (zero : ∀ i, A i i = 0) (mix : ∀ i j, i ≠ j → A i j + A j i ≠ 0) :
    ((correct A owner code G T).card:ℝ) ≤
      (Fintype.card K:ℝ) * monomials (Fintype.card J) T +
      factor (Fintype.card I) (Fintype.card K) * (errors A owner code G T).card :=
  (split_count A owner code G T zero mix).trans (add_le_add_left
    (by exact_mod_cast light_count A owner code G T) _)

end Branching.Program.Paper.Encoded.HarmonicBound
end
