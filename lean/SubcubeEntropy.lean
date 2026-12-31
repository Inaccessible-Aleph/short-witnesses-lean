import EntropyCurve

/-! Entropy from edges that stay in the same disclosure class. -/

noncomputable section
namespace Branching.Program.ClockEntropy
open Finset Real History
open scoped Classical

namespace Model
variable {n p : ℕ} (M : Model n p)

/-- Input at the opposite end of an edge in direction i. -/
def neighbor (i : Fin n) (x : W n) : W n :=
  fun j ↦ if j = i then !(x j) else x j

private theorem twice (i : Fin n) (x : W n) : neighbor i (neighbor i x) = x := by
  funext j
  by_cases h : j = i <;> simp [neighbor,h]

variable {i : Fin n}

private theorem invariance (closed : ∀ x ∈ M.X, neighbor i x ∈ M.X) (f : W n → ℝ) :
    av M.X (fun x ↦ f (neighbor i x)) = av M.X f := by
  unfold av
  congr 1
  exact sum_bij' (fun x _ ↦ neighbor i x) (fun x _ ↦ neighbor i x)
    closed closed (fun x _ ↦ twice i x) (fun x _ ↦ twice i x) (fun _ _ ↦ rfl)

private theorem two_halves {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : a+b ≤ c) :
    2 ≤ (logb 2 c - logb 2 a) + (logb 2 c - logb 2 b) := by
  have cp : 0 < c := by linarith
  have x : (2*a)*(2*b) ≤ c*c := by
    nlinarith [sq_nonneg (a-b),mul_self_le_mul_self (by positivity : 0 ≤ a+b) hc]
  have h := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) x
  rw [logb_mul (by positivity) (by positivity),logb_mul cp.ne' cp.ne',
    logb_mul (by norm_num) ha.ne',logb_mul (by norm_num) hb.ne',
    logb_self_eq_one (by norm_num)] at h
  linarith

private def change (i : Fin n) (x : W n) :=
  M.marks x i ∪ M.marks (neighbor i x) i

private theorem no_change {x : W n} (hx : x ∈ M.X) (hy : neighbor i x ∈ M.X)
    {B : List (Fin p)} (live : ∀ j ∈ M.change i x, j ∈ B) :
    M.tag B (neighbor i x) = M.tag B x := by
  rw [M.tag_eq hy hx]
  intro j hj
  have e (u v : W n) (hu : u ∈ M.X) (hv : v ∈ M.X)
      (agree : ∀ k, k ≠ i → u k = v k) (sub : M.marks u i ⊆ M.change i x)
      (lt : M.f j u < M.f j v) : False := by
    obtain ⟨k,b,hc,ne⟩ := M.later j u hu v hv lt
    by_cases h : k = i
    · subst k
      exact hj (live j (sub (mem_filter.mpr ⟨mem_univ _,by simp [hc]⟩)))
    exact ne ((agree k h).symm.trans (M.right j u hu k b hc))
  exact le_antisymm
    (le_of_not_gt (e x _ hx hy (by intro k hk; simp [neighbor,hk]) subset_union_left))
    (le_of_not_gt (e _ x hy hx (by intro k hk; simp [neighbor,hk]) subset_union_right))

private theorem gain (D : List (Fin n)) (hi : i ∉ D)
    (closed : ∀ x ∈ M.X, neighbor i x ∈ M.X) (B : List (Fin p)) :
    av M.X (fun x ↦ if ∀ j ∈ M.change i x, j ∈ B then 1 else 0) ≤
      M.raw (i::D) B - M.raw D B := by
  let f := fun x ↦ bits (M.Y (i::D) B x) - bits (M.Y D B x)
  have pos (x : W n) (hx : x ∈ M.X) : 0 < ((M.Y D B x).card : ℝ) := by
    exact_mod_cast (card_pos.mpr ⟨x,inside _ _ hx⟩ : 0 < (M.Y D B x).card)
  have sub (x : W n) : M.Y D B x ⊆ M.Y (i::D) B x := by
    unfold Y
    rw [reveal _ _ _ i hi]
    exact filter_subset _ _
  have nn (x : W n) (hx : x ∈ M.X) : 0 ≤ f x :=
    sub_nonneg.mpr (logb_le_logb_of_le (by norm_num) (pos x hx)
      (Nat.cast_le.mpr (card_le_card (sub x))))
  have point (x : W n) (hx : x ∈ M.X) :
      2 * (if ∀ j ∈ M.change i x, j ∈ B then (1:ℝ) else 0) ≤ f x + f (neighbor i x) := by
    have hy := closed x hx
    split
    · next h =>
      have mem : neighbor i x ∈ M.Y (i::D) B x := by
        refine cell_iff.mpr ⟨hy,M.no_change hx hy h,?_⟩
        intro k hk
        have hk' : k ≠ i := fun e ↦ hk (List.mem_cons.mpr (Or.inl e))
        simp [neighbor,hk']
      have eq : M.Y (i::D) B (neighbor i x) = M.Y (i::D) B x := same mem
      have dis : Disjoint (M.Y D B x) (M.Y D B (neighbor i x)) := by
        refine disjoint_left.mpr fun z u v ↦ ?_
        have a := (cell_iff.mp u).2.2 i hi
        have b := (cell_iff.mp v).2.2 i hi
        have ab := a.symm.trans b
        simp [neighbor] at ab
      have cap := card_le_card (union_subset (sub x) ((sub (neighbor i x)).trans eq.le))
      rw [card_union_of_disjoint dis] at cap
      unfold f bits
      rw [eq,mul_one]
      exact two_halves (pos _ hx) (pos _ hy) (by exact_mod_cast cap)
    · rw [mul_zero]
      exact add_nonneg (nn _ hx) (nn _ hy)
  have a := av_le point
  rw [av_mul,av_add,M.invariance closed f] at a
  rw [raw,raw,← av_sub]
  exact le_of_mul_le_mul_left (a.trans_eq (two_mul _).symm) (by norm_num)

private theorem edge_bound {s : ℝ} (hs : 0 ≤ s) (D : List (Fin n)) (hi : i ∉ D)
    (closed : ∀ x ∈ M.X, neighbor i x ∈ M.X) (H : ℝ) :
    exp (-(2*H*s)) * (1+2*H*s-2*s*av M.X (fun x ↦ M.degree x i)) ≤
      M.clockH (i::D) s - M.clockH D s := by
  have a := monoE (exp_pos (-s)).le (surv_le hs) (allL p)
    (fun B _ ↦ M.gain D hi closed B)
  rw [minus,eav] at a
  let f := fun x ↦ M.degree x i
  have point (x : W n) (_ : x ∈ M.X) :
      exp (-(2*H*s)) * (1+2*H*s-s*(f x + f (neighbor i x))) ≤
        E (exp (-s)) (allL p) (fun B ↦ if ∀ j ∈ M.change i x, j ∈ B then 1 else 0) := by
    have h := inclusion (exp (-s)) _ (allND p) (M.change i x) (by simp [allL])
    refine le_trans ?_ (h.ge.trans_eq ?_)
    · have cost : ((M.change i x).card : ℝ) ≤ f x + f (neighbor i x) := by
        unfold change f degree
        exact_mod_cast card_union_le _ _
      rw [← exp_nat_mul]
      have b := add_one_le_exp (2*H*s-s*(f x+f (neighbor i x)))
      have e := mul_le_mul_of_nonneg_left b (exp_pos (-(2*H*s))).le
      rw [← exp_add] at e
      refine le_trans (le_of_eq ?_) (e.trans (exp_le_exp.mpr ?_))
      · ring
      · nlinarith
    · exact eqE _ _ fun B _ ↦ by split_ifs <;> rfl
  have e := av_le point
  rw [av_mul,av_sub,av_const M.ne,av_mul,av_add,M.invariance closed f] at e
  refine le_trans (le_of_eq ?_) (e.trans a)
  unfold f
  ring

/-- Closure under active flips gives a sharp bound under an average degree budget.
    No pointwise bound on the load, or independence outside the active set, is needed. -/
theorem subcube_entropy {H s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) (hu : t ≤ 1)
    (u : 0 < M.U.card)
    (closed : ∀ i ∈ M.U, ∀ x ∈ M.X, neighbor i x ∈ M.X)
    (budget : av M.X (fun x ↦ ∑ i ∈ M.U, M.degree x i) ≤ H*M.U.card) :
    exp (-(2*H*s)) ≤ M.F s t := by
  let w := fun i ↦ exp (-(2*H*s)) * (1+2*H*s-2*s*av M.X (fun x ↦ M.degree x i))
  have step (D : List (Fin n)) (nd : D.Nodup) (sub : ∀ i ∈ D, i ∈ M.U) :
      ∑ i ∈ D.toFinset, w i ≤ M.clockH D s := by
    induction D with
    | nil =>
      simp only [List.toFinset_nil,sum_empty]
      rw [← con (exp (-s)) (allL p) 0]
      exact monoE (exp_pos _).le (surv_le hs) _ (fun B _ ↦ M.entropy_nn [] B)
    | cons i D ih =>
      obtain ⟨hi,nd⟩ := List.nodup_cons.mp nd
      obtain ⟨a,b⟩ := List.forall_mem_cons.mp sub
      rw [List.toFinset_cons,sum_insert (by simpa using hi)]
      exact (add_le_add le_rfl (ih nd b)).trans
        (le_sub_iff_add_le.mp (M.edge_bound hs D hi (closed i a) H))
  have e := monoE ht.le hu M.U.toList fun D hd ↦
    step D (hd.nodup M.U.nodup_toList) (fun i hi ↦ mem_toList.mp (hd.subset hi))
  rw [restrictSum _ _ M.U.nodup_toList,toList_toFinset] at e
  have sp : 0 < M.size t := by unfold size; positivity
  rw [F,le_div_iff₀ sp]
  refine le_trans ?_ e
  unfold w size
  rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  rw [av_sum] at budget
  have b := mul_le_mul_of_nonneg_left budget (show 0 ≤ 2*s by positivity)
  have a : (M.U.card:ℝ) ≤ M.U.card*(1+2*H*s)-2*s*∑ i ∈ M.U, av M.X (fun x ↦ M.degree x i) :=
    by linarith
  refine le_trans (le_of_eq ?_)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a (exp_pos _).le) ht.le)
  ring

end Model
end Branching.Program.ClockEntropy
end
