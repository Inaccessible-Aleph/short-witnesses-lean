import QuadraticErrorBounds

/-! A zero with few flat directions must pay more for a large product.
Raising the volume to the tenth power avoids logarithms in the local estimate. -/
noncomputable section
namespace Branching.Program.Encoded.Sylvester
open Finset Witness TraceBias Real Coding Reconstruction HarmonicBound HarmonicBound.Separation
open scoped Classical
set_option maxHeartbeats 1800000

private theorem wordVolume (m : ℕ) (h : 0 < m) :
    m^10 ≤ 2^(5*(m-1) + (if 1 < m then 6 else 0)) := by
  suffices step : ∀ k : ℕ, (k+3)^10 ≤ 2^(5*(k+2)+6) by
    match m with
    | 0 => omega
    | 1 | 2 => decide
    | k+3 => simpa [show 1 < k+3 by omega] using step k
  intro k
  induction k with
  | zero => decide
  | succ k ih =>
    have t := Nat.pow_le_pow_left (show 3*(k+1+3) ≤ 4*(k+3) by omega) 10
    rw [mul_pow, mul_pow] at t
    rw [show 5*(k+1+2)+6 = 5*(k+2)+6+5 by omega, pow_add]
    have x := Nat.mul_le_mul_left (4^10) ih
    norm_num at t x ⊢
    omega

variable {I : Type} [Fintype I] [Nonempty I]

/-- After deleting a largest flat side, the remaining flat sides cost
at most six extra bits each in the tenth power of the product. -/
theorem flatBudget {q : ℕ} (b c : I → ℕ) (hc : ∀ i, 0 < c i)
    (sub : ∀ i, c i ≤ b i) (cap : ∀ i, b i ≤ q)
    (big : q*2^Fintype.card I < ∏ i, b i)
    (few : 4 * (univ.filter fun i ↦ 1 < c i).card ≤ Fintype.card I + 4) (j : I) :
    17 * Fintype.card I ≤ 10 * (∑ k ∈ univ.erase j, (c k-1)) + 20 * ∑ k, (b k-c k) := by
  obtain ⟨i,hi,top⟩ := exists_max_image univ c univ_nonempty
  let U := univ.erase i
  let F := univ.filter fun k ↦ 1 < c k
  have count : 4 * (U.filter fun k ↦ 1 < c k).card ≤ Fintype.card I := by
    have eq : (U.filter fun k ↦ 1 < c k) = F.erase i := by ext; simp [F,U]
    rw [eq]
    by_cases p : 1 < c i
    · rw [card_erase_of_mem (show i ∈ F by simp [F,p])]
      change 4 * F.card ≤ _ at few
      omega
    · have e : F = ∅ := eq_empty_of_forall_notMem fun k hk ↦
        p ((mem_filter.mp hk).2.trans_le (top k (mem_univ _)))
      simp [e]
  have one (k) : b k ≤ c k * 2^(b k-c k) := by
    have a : b k-c k+1 ≤ 2^(b k-c k) := Nat.lt_two_pow_self
    have d := Nat.mul_le_mul_left (c k) a
    rw [Nat.mul_add, Nat.mul_one] at d
    have v := Nat.le_mul_of_pos_left (b k-c k) (hc k)
    omega
  have all : ∏ k, b k ≤ (∏ k, c k) * 2^(∑ k, (b k-c k)) := by
    have e := prod_le_prod (s:=univ) fun k _ ↦ one k
    rwa [prod_mul_distrib, prod_pow_eq_pow_sum] at e
  rw [← mul_prod_erase _ c hi] at all
  have e := big.trans_le (all.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    ((sub i).trans (cap i)))))
  rw [mul_assoc] at e
  have vol := Nat.lt_of_mul_lt_mul_left e
  have pow : (2^Fintype.card I:ℕ)^10 <
      ((∏ k ∈ U, c k) * 2^(∑ k, (b k-c k)))^10 :=
    Nat.pow_lt_pow_left vol (by decide)
  have w := prod_le_prod (s:=U) (fun k _ ↦ wordVolume (c k) (hc k))
  rw [prod_pow, prod_pow_eq_pow_sum, sum_add_distrib, ← mul_sum,
    ← sum_filter, sum_const, smul_eq_mul] at w
  rw [← pow_mul, mul_pow, ← pow_mul] at pow
  have t := pow.trans_le (Nat.mul_le_mul_right _ w)
  rw [← pow_add] at t
  have exp := lt_of_not_ge (fun h ↦ t.not_ge (Nat.pow_le_pow_right (by decide) h))
  have s := sum_erase_add univ (fun k ↦ c k-1) hi
  have s' := sum_erase_add univ (fun k ↦ c k-1) (mem_univ j)
  have := top j (mem_univ _)
  unfold U at *
  omega

/-- The weight depends only on the zero, not on the chosen witness. -/
def flatSet {I K : Type} [Fintype I] [Field K] (A : I → I → K) (x : I → K) :=
  univ.filter fun i ↦ HarmonicBound.slope A x i = 0

def manyFlat {I K : Type} [Fintype I] [Field K] (A : I → I → K) (x : I → K) : Prop :=
  Fintype.card I + 4 < 4 * (flatSet A x).card

variable {J K V : Type} [Fintype J] [Field K] [Fintype K]
variable (A : I → I → K) (owner : J → I) (code : J → K → Bool) (G : Graph J V) (T : ℕ)

/-- Local charge when the zero has at most a quarter of the axes plus one flat. -/
theorem flatCharge (zero : ∀ i, A i i = 0) (mix : ∀ i j, i ≠ j → A i j + A j i ≠ 0)
    {x : I → K} (few : ¬manyFlat A x) (hx : x ∈ correct A owner code G T \
      small A owner code G T (cutoff (Fintype.card I) (Fintype.card K))) :
    3/4*(Fintype.card I:ℝ)^2 ≤ (Fintype.card I:ℝ)*singles A (errors A owner code G T) x +
      5/8*pairs A (errors A owner code G T) x := by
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
  have inside : (univ.filter fun i ↦ 1 < (C i).card) ⊆ flatSet A x := by
    intro i hi
    have hi' := (mem_filter.mp hi).2
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    by_contra h
    have subset : C i ⊆ {x i} := by
      intro a ha
      have z := (mem_filter.mp ha).2
      rw [affine A x i (zero i), ok, zero_add, sub_zero] at z
      exact mem_singleton.mpr (sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right
        (by simpa only [HarmonicBound.slope, ok, sub_zero] using h)))
    exact hi'.not_ge ((card_le_card subset).trans (by simp))
  have few' := (Nat.mul_le_mul_left 4 (card_le_card inside)).trans (le_of_not_gt few)
  let n := (Fintype.card I:ℝ)
  have d := flatBudget (fun i ↦ (B i).card) (fun i ↦ (C i).card)
    (fun i ↦ card_pos.mpr ⟨_,cm i⟩) (fun i ↦ card_le_card (sub i))
    (fun i ↦ card_le_univ _) large few'
  have budget (i : I) : (Fintype.card I:ℝ) ≤
      ∑ j ∈ univ.erase i, (((C j).card-1:ℕ):ℝ) + (2*singles A E x-7*n/10) := by
    have h : 17*(Fintype.card I:ℝ) ≤ 10*(∑ j ∈ univ.erase i, (((C j).card-1:ℕ):ℝ)) +
        20*∑ j, (((B j).card - (C j).card:ℕ):ℝ) := by exact_mod_cast d i
    have s : (∑ j, (((B j).card - (C j).card:ℕ):ℝ)) ≤ singles A E x :=
      sum_le_sum fun j _ ↦ single_mass A zero E x ok B mem err j
    unfold n
    linarith only [h,s]
  have t := tangent (fun i ↦ (C i).card-1) _ (pairs A E x) (2/5) (by norm_num)
    (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) budget
    (sum_le_sum fun i _ ↦ sum_le_sum fun j hj ↦
      double_mass A zero mix E x ok C cm
        (fun y hy ↦ err y fun k ↦ sub k (hy k))
        (fun _ _ hu ↦ (mem_filter.mp hu).2) i j (mem_erase.mp hj).1.symm)
  unfold n E at t
  linarith only [t]

end Branching.Program.Encoded.Sylvester
end
