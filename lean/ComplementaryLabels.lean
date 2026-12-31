import ProtectionComparison
import EntropyCurve

/-! Two opposite first choices, each paid on only one value of a fair bit. -/

noncomputable section
namespace Branching.Program.Complementary
open ClockEntropy History Finset Real
open scoped Classical

/-- On the first half the first certificate tests for true, on the rest for false. -/
def pair (r : ℕ) : Model 1 (r+r) where
  X := univ
  U := univ
  f i x := if x 0 = decide (i.val < r) then 0 else 1
  c i j _ := if j = 0 then some (decide (i.val < r)) else none
  ne := univ_nonempty
  right := by
    intro i x _ v e
    rw [Subsingleton.elim v 0]
    split <;> simp_all
  later := by
    intro i x _ y _ h
    refine ⟨0,decide (i.val < r),?_⟩
    split_ifs at * <;> simp_all

/-- Each input pays for exactly half of the labels, all at its sole coordinate. -/
theorem load (r : ℕ) (x : W 1) : (pair r).load x = r ∧ (pair r).degree x 0 = r := by
  have d : ∑ i : Fin (r+r), (if x 0 = decide (i.val < r) then 1 else 0 : ℕ) = r := by
    rw [Fin.sum_univ_add]
    cases x 0 <;> simp
  constructor
  · unfold Model.load
    refine Eq.trans (sum_congr rfl ?_) d
    intro i _
    by_cases h : x 0 = decide (i.val < r) <;> simp [pair,h]
  · unfold Model.degree Model.marks
    congr 1
    rw [card_eq_sum_ones, sum_filter]
    refine Eq.trans (sum_congr rfl ?_) d
    intro i _
    by_cases h : x 0 = decide (i.val < r) <;> simp [pair,h]

private theorem cells (r : ℕ) (D : List (Fin 1)) (B : List (Fin (r+r))) (x : W 1) :
    (pair r).Y D B x =
      if 0 ∈ D ∧ ∀ i : Fin (r+r), i ∈ B then univ else {x} := by
  have e (i : Fin (r+r)) (y : W 1) : (pair r).f i y = (pair r).f i x → y 0 = x 0 := by
    cases hx : x 0 <;> cases hy : y 0 <;> by_cases h : i.val < r <;> simp [pair,h,hx,hy]
  ext y
  rw [(pair r).memY (show x ∈ (pair r).X from mem_univ x)]
  split
  · next h =>
      exact iff_of_true ⟨mem_univ _,fun i hi ↦ (hi (h.2 i)).elim, fun k hk ↦
        (hk ((Subsingleton.elim 0 k) ▸ h.1)).elim⟩ (mem_univ _)
  · next h =>
      rw [mem_singleton]
      refine ⟨fun a ↦ ?_, by rintro rfl; exact ⟨mem_univ _,by simp⟩⟩
      funext v
      rw [Subsingleton.elim v 0]
      by_contra u
      exact h ⟨Classical.byContradiction fun hd ↦ u (a.2.2 _ hd),
        fun i ↦ Classical.byContradiction fun hi ↦ u (e i y (a.2.1 i hi))⟩

private theorem exact_mean (r : ℕ) (s t : ℝ) (ht : 0 < t)
    (f : Finset (W 1) → W 1 → ℝ) (zero : ∀ x, f {x} x = 0) :
    (E t (pair r).U.toList fun D ↦ E (exp (-s)) (allL (r+r)) fun B ↦
      av (pair r).X (fun x ↦ f ((pair r).Y D B x) x)) / (pair r).size t =
      av univ (f univ) * exp (-(2*r*s)) := by
  let c := av univ (f univ)
  have h (D : List (Fin 1)) (B : List (Fin (r+r))) :
      av (pair r).X (fun x ↦ f ((pair r).Y D B x) x) =
        (if 0 ∈ D then (1:ℝ) else 0) * (c *
          if ∀ i ∈ (univ : Finset (Fin (r+r))), i ∈ B then 1 else 0) := by
    by_cases a : 0 ∈ D <;> by_cases b : ∀ i : Fin (r+r), i ∈ B <;>
      simp [cells,a,b,zero,c,show (pair r).X = univ from rfl,av]
  have z := inclusion (exp (-s)) _ (allND (r+r)) univ (by simp [allL])
  have u := inclusion t _ (pair r).U.nodup_toList {0} (by simp [pair])
  simp only [mem_singleton,forall_eq,card_singleton,pow_one] at u
  have ez (D : List (Fin 1)) :
      (E (exp (-s)) (allL (r+r)) fun B ↦
        av (pair r).X (fun x ↦ f ((pair r).Y D B x) x)) =
      (if 0 ∈ D then 1 else 0) * (c * exp (-s)^(univ : Finset (Fin (r+r))).card) := by
    rw [← z,← times,← times]
    apply eqE
    intro B _
    rw [h]
    split_ifs <;> rfl
  simp_rw [ez]
  simp_rw [mul_comm (ite _ (1:ℝ) 0),times]
  have u' : (E t (pair r).U.toList fun D ↦ if 0 ∈ D then 1 else 0) = t := by
    refine Eq.trans ?_ u
    exact eqE _ _ fun D _ ↦ by split_ifs <;> rfl
  rw [u']
  rw [card_univ,Fintype.card_fin,← exp_nat_mul]
  have size : (pair r).size t = t := by simp [Model.size,pair]
  rw [size, mul_div_cancel_right₀ _ ht.ne']
  have ee : ↑(r+r:ℕ)*(-s) = -(2*(r:ℝ)*s) := by push_cast; ring
  rw [ee]

/-- Exact plain entropy for all positive retention probabilities. -/
theorem entropy (r : ℕ) (s : ℝ) {t : ℝ} (ht : 0 < t) :
    (pair r).F s t = exp (-(2*r*s)) := by
  have h := exact_mean r s t ht (fun Y _ ↦ bits Y) (by simp [bits])
  have a : bits (univ : Finset (W 1)) = 1 := by
    simp [bits,W]
  rw [av_const univ_nonempty,a,one_mul] at h
  exact h

/-- With reports the multiplier is the conditional entropy of the fair bit. -/
theorem reported (r : ℕ) (L : ℝ) (m : ℕ) (s : ℝ) {t : ℝ} (ht : 0 < t) :
    Protection.F (pair r) L m s t =
      av univ (Protection.joint (pair r) L m univ) * exp (-(2*r*s)) := by
  refine exact_mean r s t ht (Protection.joint (pair r) L m) ?_
  intro x
  unfold Protection.joint Protection.avgR
  simp only [Protection.remH,Protection.vol,sum_singleton,sub_self,mul_zero]
  have e := Protection.re_sub (L:=L) (m:=m) (l:=(pair r).U.toList)
    (w:=fun _ ↦ 1) (f:=fun _ ↦ 0) (g:=fun _ ↦ 0)
  simpa only [sub_self] using e

/-- The report multiplier is strictly positive. -/
theorem positive (r : ℕ) (L : ℝ) (m : ℕ) :
    0 < av univ (Protection.joint (pair r) L m univ) := by
  have z := Protection.Zpos L m
  have e := Protection.fromPlain (pair r) L m (s:=0) (t:=1) le_rfl zero_lt_one le_rfl
  rw [entropy _ _ (by positivity),reported _ _ _ _ zero_lt_one] at e
  simp only [mul_zero,neg_zero,exp_zero,mul_one] at e
  exact lt_of_lt_of_le (by positivity) e

/-- The plain and protected gaps vanish identically. -/
theorem gaps (r : ℕ) (L : ℝ) (m : ℕ) (s : ℝ) {t : ℝ} (ht : 0 < t) :
    (pair r).G s t = 0 ∧ Protection.G (pair r) L m s t = 0 := by
  have u : 0 < (pair r).U.card := by simp [pair]
  have a := (pair r).derivative u s (log t)
  have b := Protection.derivative (pair r) L m u s (log t)
  rw [exp_log ht] at a b
  simp_rw [entropy _ _ (exp_pos _)] at a
  simp_rw [reported _ _ _ _ (exp_pos _)] at b
  exact ⟨a.unique (hasDerivAt_const _ _),b.unique (hasDerivAt_const _ _)⟩

open Filter
open scoped Topology

/-- A step valid on the paired labels with a first-order negligible additive cost
    must charge at least twice the degree, even when there is no marginal gap. -/
theorem coefficient {r : ℕ} (hr : 0 < r) (L : ℝ) (m : ℕ) (s : ℝ) {t : ℝ} (ht : 0 < t)
    (c : ℝ) (a : ℝ → ℝ)
    (small : Tendsto (fun h ↦ a h / h) (𝓝[>] 0) (𝓝 0))
    (step : ∀ᶠ h in 𝓝[>] (0:ℝ), (1-c*r*h)*Protection.F (pair r) L m s t - a h ≤
      Protection.F (pair r) L m (s+h) t) :
    2 ≤ c := by
  let p := av univ (Protection.joint (pair r) L m univ)
  let f := fun u ↦ Protection.F (pair r) L m u t
  have fp : 0 < f s := by
    unfold f
    rw [reported _ _ _ _ ht]
    exact mul_pos (positive r L m) (exp_pos _)
  have d : HasDerivAt f (-(2*r)*f s) s := by
    have e : f = fun v ↦ p * exp (-(2*r*v)) := funext fun v ↦ reported r L m v ht
    rw [e]
    convert (((hasDerivAt_id' s).const_mul (2*(r:ℝ))).neg.exp.const_mul p) using 1
    simp only [Pi.neg_apply]
    ring
  have h : Tendsto (fun _ ↦ -c*r*f s) (𝓝[>] (0:ℝ)) (𝓝 (-c*r*f s)) := tendsto_const_nhds
  have bound : -c*r*f s - 0 ≤ -(2*r)*f s := by
    refine le_of_tendsto_of_tendsto (h.sub small) d.tendsto_slope_zero_right ?_
    filter_upwards [step,self_mem_nhdsWithin] with u hu pos
    change 0 < u at pos
    change (1-c*r*u)*f s - a u ≤ f (s+u) at hu
    simp only [smul_eq_mul,inv_mul_eq_div]
    rw [le_div_iff₀ pos,sub_mul,div_mul_cancel₀ _ pos.ne']
    linarith
  have rp : 0 < (r:ℝ)*f s := mul_pos (Nat.cast_pos.mpr hr) fp
  apply le_of_mul_le_mul_right _ rp
  linarith

end Branching.Program.Complementary
end
