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

variable [Nonempty I]
def cutoff (n q : ℕ) := q*2^n

theorem large_charge (zero : ∀ i, A i i = 0) (mix : ∀ i j, i ≠ j → A i j + A j i ≠ 0)
    {x : I → K} (hx : x ∈ correct A owner code G T \
      small A owner code G T (cutoff (Fintype.card I) (Fintype.card K))) :
    (Fintype.card I:ℝ)^2 ≤ 2*(Fintype.card I:ℝ)*singles A (errors A owner code G T) x +
      4*pairs A (errors A owner code G T) x := by
  let E := errors A owner code G T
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
  have large : Fintype.card K * 2 ^ Fintype.card I < ∏ i, (B i).card := by
    apply lt_of_not_ge
    intro h
    exact out (mem_filter.mpr ⟨good,s,(List.toFinset_card_le _).trans (by simpa using len),h⟩)
  let C (i : I) := (B i).filter fun u ↦ quad A (x+spike i (u-x i)) = 0
  have cm (i) : x i ∈ C i := by
    have z : spike i (x i - x i) = 0 := by funext j; simp [spike]
    exact mem_filter.mpr ⟨mem i,by rw [z,add_zero,ok]⟩
  have sub (i) : C i ⊆ B i := filter_subset _ _
  rcases alternatives (fun i ↦ (B i).card) (fun i ↦ (C i).card)
    (fun i ↦ card_pos.mpr ⟨_,cm i⟩) (fun i ↦ card_le_card (sub i))
    (fun i ↦ card_le_univ _) large with r | r
  · have g : (Fintype.card I:ℝ) ≤ 2*∑ i, (((B i).card - (C i).card : ℕ):ℝ) := by
      rw [← Nat.cast_sum]
      exact_mod_cast r
    have f : (Fintype.card I:ℝ) ≤ 2*singles A E x :=
      g.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦
        single_mass A zero E x ok B mem err i) (by norm_num))
    have h := mul_le_mul_of_nonneg_left f (Nat.cast_nonneg (α:=ℝ) (Fintype.card I))
    apply le_add_of_le_of_nonneg (by convert h using 1 <;> ring)
    exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  · refine le_add_of_nonneg_of_le (mul_nonneg (by positivity)
      (sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)) ?_
    apply (many_pairs (fun i ↦ (C i).card-1) r).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact sum_le_sum fun i _ ↦ sum_le_sum fun j hj ↦
      double_mass A zero mix E x ok C cm
        (fun y hy ↦ err y fun k ↦ sub k (hy k))
        (fun _ _ hu ↦ (mem_filter.mp hu).2) i j (mem_erase.mp hj).1.symm

theorem six_split (zero : ∀ i, A i i = 0) (mix : ∀ i j, i ≠ j → A i j + A j i ≠ 0) :
    ((correct A owner code G T).card:ℝ) ≤
      (small A owner code G T (cutoff (Fintype.card I) (Fintype.card K))).card +
      6 * (errors A owner code G T).card := by
  let E := errors A owner code G T
  let P := correct A owner code G T
  let L := small A owner code G T (cutoff (Fintype.card I) (Fintype.card K))
  let H := P \ L
  have h : H.card + L.card = P.card := card_sdiff_add_card_eq_card (filter_subset _ _)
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
  have a := sum_le_sum (s:=H) (fun _ hx ↦ large_charge A owner code G T zero mix hx)
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,← mul_sum,← mul_sum] at a
  let n := (Fintype.card I:ℝ)
  have np : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have pc : ∑ x ∈ H, pairs A E x ≤ n * (n * E.card) :=
    p.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.sub_le ..)) (Nat.cast_nonneg _)) np.le)
  have z := a.trans (add_le_add (mul_le_mul_of_nonneg_left s (by positivity))
    (mul_le_mul_of_nonneg_left pc (by norm_num)))
  change (P.card:ℝ) ≤ L.card + 6 * E.card
  rw [← h,Nat.cast_add,add_comm]
  apply add_le_add_right
  apply le_of_mul_le_mul_right _ (pow_pos np 2)
  exact z.trans (by unfold n; apply le_of_eq; ring)

theorem six_all_codes (zero : ∀ i, A i i = 0) (mix : ∀ i j, i ≠ j → A i j + A j i ≠ 0) :
    ((correct A owner code G T).card:ℝ) ≤
      (Fintype.card K:ℝ)*2^Fintype.card I*monomials (Fintype.card J) T +
      6 * (errors A owner code G T).card := by
  apply (six_split A owner code G T zero mix).trans
  apply add_le_add_left
  unfold cutoff
  exact_mod_cast small_count A owner code G T (Fintype.card K*2^Fintype.card I)

end Branching.Program.Paper.Encoded.HarmonicBound.Separation
end
