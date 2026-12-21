import CellSplit

noncomputable section
namespace Branching.Program.Paper.Encoded.HarmonicBound.Separation
open Finset Witness TraceBias Real Filter Coding Reconstruction
open scoped Classical Topology

set_option maxHeartbeats 1300000

/-- Remove the one-coordinate errors. If their number is small, even after
deleting one more coordinate at least half the bit budget remains. -/
theorem alternatives {I : Type} [Fintype I] {q : ℕ}
    (b c : I → ℕ) (hc : ∀ i, 0 < c i) (sub : ∀ i, c i ≤ b i)
    (cap : ∀ i, b i ≤ q) (big : q * 2 ^ Fintype.card I < ∏ i, b i) :
    Fintype.card I ≤ 2 * ∑ i, (b i - c i) ∨
    ∀ i, Fintype.card I ≤ 2 * ∑ j ∈ univ.erase i, (c j - 1) := by
  let e (i : I) := b i - c i
  let a (i : I) := c i - 1
  have cost (i : I) : b i ≤ c i * 2 ^ e i := by
    have hi : e i + 1 ≤ 2 ^ e i := Nat.lt_two_pow_self
    have he := Nat.mul_le_mul_left (c i) hi
    rw [Nat.mul_add,Nat.mul_one] at he
    have h := Nat.le_mul_of_pos_left (e i) (hc i)
    unfold e at *
    omega
  have all : ∏ i, b i ≤ (∏ i, c i) * 2 ^ (∑ i, e i) := by
    have s := prod_le_prod (s:=univ) fun i _ ↦ cost i
    rwa [prod_mul_distrib,prod_pow_eq_pow_sum] at s
  have base (j : I) : c j ≤ 2 ^ a j := by
    have := Nat.lt_two_pow_self (n:=a j)
    unfold a at this ⊢
    omega
  by_cases many : Fintype.card I ≤ 2 * ∑ i, e i
  · exact Or.inl many
  right
  intro i
  have p : (∏ j ∈ univ.erase i, c j) ≤ 2 ^ (∑ j ∈ univ.erase i, a j) := by
    have z := prod_le_prod (s:=univ.erase i) fun j _ ↦ base j
    rwa [prod_pow_eq_pow_sum] at z
  rw [← mul_prod_erase _ c (mem_univ i)] at all
  have z := big.trans_le (all.trans (Nat.mul_le_mul_right _
    (Nat.mul_le_mul ((sub i).trans (cap i)) p)))
  rw [mul_assoc,← pow_add] at z
  have t : Fintype.card I < (∑ j ∈ univ.erase i, a j) + ∑ i, e i := by
    by_contra! bad
    exact z.not_ge (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) bad))
  change _ ≤ 2 * ∑ j ∈ univ.erase i, a j
  omega

theorem many_pairs {I : Type} [Fintype I] [Nonempty I] (a : I → ℕ)
    (h : ∀ i, Fintype.card I ≤ 2 * ∑ j ∈ univ.erase i, a j) :
    (Fintype.card I : ℝ)^2 ≤
      4 * ∑ i, ∑ j ∈ univ.erase i, ((a i:ℝ) * a j) := by
  let n := (Fintype.card I : ℝ)
  let t := fun i ↦ ∑ j ∈ univ.erase i, (a j:ℝ)
  have r (i) : n / 2 ≤ t i := by
    have u : n ≤ 2 * t i := by unfold n t; exact_mod_cast h i
    linarith
  have y : n / 2 ≤ ∑ i, (a i:ℝ) :=
    (r (Classical.arbitrary I)).trans (sum_le_sum_of_subset_of_nonneg
      (erase_subset _ _) fun _ _ _ ↦ Nat.cast_nonneg _)
  simp_rw [← mul_sum]
  have p := sum_le_sum (s:=univ) (fun i _ ↦
    mul_le_mul_of_nonneg_left (r i) (Nat.cast_nonneg (α:=ℝ) (a i)))
  rw [← sum_mul] at p
  have z := (mul_le_mul_of_nonneg_right y (show 0 ≤ n / 2 by unfold n; positivity)).trans p
  change n^2 ≤ 4 * ∑ i, (a i:ℝ) * t i
  linarith

variable {I J K V : Type} [Fintype I] [Fintype J] [Field K] [Fintype K]
variable (A : I → I → K)

omit [Fintype K] in
theorem single_mass (zero : ∀ i, A i i = 0)
    (E : Finset (I → K)) (x : I → K) (good : quad A x = 0) (B : I → Finset K)
    (hx : ∀ i, x i ∈ B i) (err : ∀ y, (∀ i, y i ∈ B i) → quad A y ≠ 0 → y ∈ E)
    (i : I) :
    (((B i).card - ((B i).filter fun u ↦ quad A (x+spike i (u-x i)) = 0).card : ℕ):ℝ)
      ≤ mass A E {i} x := by
  let C := (B i).filter fun u ↦ quad A (x+spike i (u-x i)) = 0
  let f := fun u ↦ x+spike i (u-x i)
  have off (u) (k : I) (h : k ≠ i) : f u k = x k := by simp [f,spike,h]
  have on' (u) : f u i = u := by simp [f,spike]
  unfold mass
  rw [Nat.cast_le, ← card_sdiff_of_subset (show C ⊆ B i from filter_subset _ _)]
  apply card_le_card_of_injOn f
  · intro u hu
    obtain ⟨ub,uc⟩ := mem_sdiff.mp hu
    have bad : quad A (f u) ≠ 0 := fun h ↦ uc (mem_filter.mpr ⟨ub,h⟩)
    refine mem_filter.mpr ⟨err _ ?_ bad,decoded A zero bad _ ?_ ?_⟩
    · intro k
      by_cases e : k = i
      · subst k; rwa [on']
      · rw [off u k e]; exact hx k
    · simpa using off u
    · intro k hk
      rw [mem_singleton.mp hk,undo x (f u) i (off u),good]
  · intro u _ v _ e
    exact (on' u).symm.trans ((congrFun e i).trans (on' v))

omit [Fintype K] in
theorem double_mass (zero : ∀ i, A i i = 0) (mix : ∀ i j, i ≠ j → A i j + A j i ≠ 0)
    (E : Finset (I → K)) (x : I → K) (good : quad A x = 0) (B : I → Finset K)
    (hx : ∀ i, x i ∈ B i) (err : ∀ y, (∀ i, y i ∈ B i) → quad A y ≠ 0 → y ∈ E)
    (line : ∀ i u, u ∈ B i → quad A (x+spike i (u-x i)) = 0) (i j : I) (ne : i ≠ j) :
    (((B i).card - 1 : ℕ):ℝ) * ((B j).card - 1 : ℕ) ≤ mass A E {i,j} x := by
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

end Branching.Program.Paper.Encoded.HarmonicBound.Separation
end
