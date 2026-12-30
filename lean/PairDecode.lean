import PairWeight

noncomputable section
namespace Branching.Program.Encoded.HarmonicBound
open Finset Witness TraceBias Real Filter Coding Reconstruction
open scoped Classical Topology

variable {I J K V : Type} [Fintype I] [Fintype J] [Field K] [Fintype K]
variable (A : I → I → K)

/-- Slope of the quadratic on the line through an error vector. -/
def slope (y : I → K) (i : I) := quad A (y + spike i 1) - quad A y

/-- Decode only when each requested axis has a unique root. Otherwise
return the error itself, so no zero receives a spurious double charge. -/
def restore (y : I → K) (s : Finset I) : I → K :=
  if ∀ i ∈ s, slope A y i ≠ 0 then recover A y s else y

def mass (E : Finset (I → K)) (s : Finset I) (x : I → K) : ℝ :=
  (E.filter fun y ↦ restore A y s = x).card

omit [Fintype K] in
theorem decoded (zero : ∀ i, A i i = 0) {x y : I → K}
    (bad : quad A y ≠ 0) (s : Finset I) (off : ∀ i ∉ s, y i = x i)
    (roots : ∀ i ∈ s, quad A (y + spike i (x i - y i)) = 0) :
    restore A y s = x := by
  have valid : ∀ i ∈ s, slope A y i ≠ 0 := by
    intro i hi h
    have r := roots i hi
    rw [affine A y i (zero i)] at r
    unfold slope at h
    rw [h, mul_zero, add_zero] at r
    exact bad r
  rw [restore, ite_eq_left valid]
  funext i
  unfold recover
  by_cases hi : i ∈ s
  · simp only [hi, ↓reduceIte]
    have r := roots i hi
    rw [affine A y i (zero i)] at r
    have h : quad A (y+spike i 1) - quad A y ≠ 0 := valid i hi
    have b : -quad A y / (quad A (y+spike i 1) - quad A y) = x i - y i := by
      apply (div_eq_iff h).mpr
      linear_combination -r
    rw [b]
    ring
  · simp only [hi, ↓reduceIte]
    exact off i hi

omit [Fintype K] in
theorem mass_sum (E H : Finset (I → K)) (s : Finset I) :
    ∑ x ∈ H, mass A E s x ≤ E.card := by
  unfold mass
  rw [← Nat.cast_sum, sum_card_fiberwise_eq_card_filter]
  exact Nat.cast_le.mpr (card_filter_le _ _)

def singles (E : Finset (I → K)) (x : I → K) := ∑ i, mass A E {i} x
def pairs (E : Finset (I → K)) (x : I → K) :=
  ∑ i, ∑ j ∈ univ.erase i, mass A E {i,j} x

omit [Fintype K] in
theorem pair_count (zero : ∀ i, A i i = 0) (mix : ∀ i j, i ≠ j → A i j + A j i ≠ 0)
    (E : Finset (I → K)) (x : I → K) (good : quad A x = 0) (B : I → Finset K)
    (hx : ∀ i, x i ∈ B i) (err : ∀ y, (∀ i, y i ∈ B i) → quad A y ≠ 0 → y ∈ E)
    (remote' : singles A E x < 1) (i j : I) (ne : i ≠ j) :
    (((B i).card - 1 : ℕ):ℝ) * ((B j).card - 1 : ℕ) ≤ mass A E {i,j} x := by
  have line (i : I) (u : K) (h : u ∈ B i) : quad A (x+spike i (u-x i)) = 0 := by
    let y := x+spike i (u-x i)
    have off (k : I) (d : k ≠ i) : y k = x k := by simp [y,spike,d]
    by_contra bad
    have ey : y ∈ E := by
      apply err y _ bad
      intro k
      by_cases d : k = i
      · subst k; simpa [y,spike] using h
      · rw [off k d]; exact hx k
    have r : restore A y {i} = x := by
      apply decoded A zero (y:=y) bad
      · simpa using off
      · intro k hk
        rw [mem_singleton.mp hk,undo x y i off,good]
    have low : 1 ≤ (E.filter fun v ↦ restore A v {i} = x).card :=
      card_pos.mpr ⟨y,mem_filter.mpr ⟨ey,r⟩⟩
    have one : 1 ≤ mass A E {i} x := by unfold mass; exact_mod_cast low
    exact remote'.not_ge (one.trans (single_le_sum (f:=fun k ↦ mass A E {k} x)
      (fun k _ ↦ by unfold mass; positivity) (mem_univ i)))
  unfold mass
  rw [← Nat.cast_mul, Nat.cast_le, ← card_erase_of_mem (hx i), ← card_erase_of_mem (hx j),
    ← card_product]
  let f := fun p : K × K ↦ x + spike i (p.1-x i) + spike j (p.2-x j)
  apply card_le_card_of_injOn f
  · rintro ⟨u,v⟩ hp
    obtain ⟨hu,hv⟩ := mem_product.mp hp
    obtain ⟨un,ub⟩ := mem_erase.mp hu
    obtain ⟨vn,vb⟩ := mem_erase.mp hv
    have r := line i u ub
    have t := line j v vb
    have bad : quad A (f (u,v)) ≠ 0 := by
      have d := difference A x i j (u-x i) (v-x j)
      rw [r,t,good,sub_zero,sub_zero,add_zero] at d
      exact d.symm ▸ mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr un) (sub_ne_zero.mpr vn))
        (mix i j ne)
    refine mem_filter.mpr ⟨err _ ?_ bad,decoded A zero bad _ ?_ ?_⟩
    · intro k
      by_cases c : k = i
      · subst k; simpa [f,spike,ne] using ub
      by_cases d : k = j
      · subst k; simpa [f,spike,ne.symm] using vb
      simpa [f,spike,c,d] using hx k
    · intro k hk
      simp only [mem_insert,mem_singleton,not_or] at hk
      simp [f,spike,hk.1,hk.2]
    · intro k hk
      simp only [mem_insert,mem_singleton] at hk
      rcases hk with h|h
      · subst k
        rw [← show (x+spike j (v-x j)) i = x i by simp [spike,ne],
            undo (x+spike j (v-x j)) (f (u,v)) i (fun k hk ↦ by simp [f,spike,hk]),t]
      · subst k
        rw [← show (x+spike i (u-x i)) j = x j by simp [spike,ne.symm],
            undo (x+spike i (u-x i)) (f (u,v)) j (fun k hk ↦ by simp [f,spike,hk]),r]
  · intro p _ z _ e
    exact Prod.ext (by simpa [f,spike,ne] using congrFun e i)
      (by simpa [f,spike,ne.symm] using congrFun e j)

end Branching.Program.Encoded.HarmonicBound
end
