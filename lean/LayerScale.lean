import LogarithmicPrecision
import Mathlib.Analysis.Real.Sqrt

/-!
# Choosing scales for the general many-changes lemma

The selected layer starts at the ceiling of the geometric mean of N
and a padded deficit. Every distance in the finite theorem's interval
therefore satisfies both required little-o conditions.
-/
noncomputable section
namespace Branching.Program.Information.Invisible
open Filter Real
open scoped Topology

private theorem sqratio :
    Tendsto (fun n : ℕ ↦ Real.sqrt n / n) atTop (𝓝 0) := by
  have t : Tendsto (fun n : ℕ ↦ Real.sqrt n) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine (t.inv_tendsto_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have p : (0:ℝ) < n := by exact_mod_cast hn
  have r := sqrt_pos.mpr p
  dsimp
  field_simp
  nlinarith [Real.sq_sqrt p.le]

/-- The limit argument is uniform over all choices in the permitted interval. -/
theorem scales (d : ℕ → ℝ) (a M : ℕ) (dn : ∀ᶠ n in atTop, 0 ≤ d n)
    (small : Tendsto (fun n : ℕ ↦ d n / n) atTop (𝓝 0)) :
    ∃ l : ℕ → ℕ,
      (∀ᶠ n in atTop, 16*⌈d n⌉₊ + a ≤ l n ∧ 2*M*l n ≤ n) ∧
      ∀ (s : ℕ → ℕ) (C : ℕ),
        (∀ᶠ n in atTop, 0 < s n ∧ l n ≤ C*s n ∧ s n ≤ M*l n) →
        Tendsto (fun n : ℕ ↦ (s n:ℝ)/n) atTop (𝓝 0) ∧
        Tendsto (fun n : ℕ ↦ (d n + Real.sqrt n)/s n) atTop (𝓝 0) := by
  let H := fun n : ℕ ↦ 16*(d n+1) + (a:ℝ) + Real.sqrt n
  let r := fun n : ℕ ↦ Real.sqrt (H n/n)
  let l := fun n : ℕ ↦ ⌈(n:ℝ)*r n⌉₊
  have inv : Tendsto (fun n : ℕ ↦ 1/(n:ℝ)) atTop (𝓝 0) := by
    simp only [one_div]
    exact (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop
  have h : Tendsto (fun n : ℕ ↦ H n/n) atTop (𝓝 0) := by
    convert (((small.add inv).const_mul 16).add (inv.const_mul (a:ℝ))).add sqratio using 1
    · ext n
      unfold H
      ring
    · simp
  have z : Tendsto r atTop (𝓝 0) := by simpa [r] using h.sqrt
  have eq : ∀ᶠ n : ℕ in atTop, H n ≤ l n ∧ H n ≤ l n*r n := by
    filter_upwards [dn,eventually_gt_atTop 0,z.eventually (gt_mem_nhds
      (by norm_num : (0:ℝ)<1))] with n pos hn v
    have pn : (0:ℝ) < n := by exact_mod_cast hn
    have hp : 0 ≤ H n := by unfold H; positivity
    have e : H n = n*r n*r n := by
      rw [mul_assoc,show r n*r n = H n/n from mul_self_sqrt (div_nonneg hp pn.le),
        mul_div_cancel₀ _ pn.ne']
    have p : 0 ≤ r n := sqrt_nonneg _
    have u : (n:ℝ)*r n ≤ l n := Nat.le_ceil _
    have y : H n ≤ l n*r n := by
      exact e.le.trans (mul_le_mul_of_nonneg_right u p)
    exact ⟨y.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) v.le),y⟩
  have lim : Tendsto (fun n : ℕ ↦ (l n:ℝ)/n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun n ↦ r n + 1/(n:ℝ)) atTop (𝓝 0) by simpa using z.add inv)
      (Eventually.of_forall fun n ↦ by positivity) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have p : (0:ℝ) < n := by exact_mod_cast hn
    have u : (l n:ℝ) < (n:ℝ)*r n + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg p.le (sqrt_nonneg _))
    rw [div_le_iff₀ p,add_mul,div_mul_cancel₀ _ p.ne',mul_comm (r n)]
    exact u.le
  refine ⟨l,?_,?_⟩
  · have e : Tendsto (fun n : ℕ ↦ (2:ℝ)*M*((l n:ℝ)/n)) atTop (𝓝 0) := by
      simpa using lim.const_mul ((2:ℝ)*M)
    filter_upwards [dn,eq,eventually_gt_atTop 0,e.eventually
      (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with n pos hl hn he
    have p : (0:ℝ) < n := by exact_mod_cast hn
    constructor
    · have lo : (16:ℝ)*⌈d n⌉₊ + a ≤ l n := by
        have b := hl.1
        unfold H at b
        linarith [Nat.ceil_lt_add_one pos,Real.sqrt_nonneg (n:ℝ)]
      exact_mod_cast lo
    · rw [← mul_div_assoc,div_lt_iff₀ p,one_mul] at he
      exact_mod_cast he.le
  intro s C ok
  constructor
  · have u : Tendsto (fun n : ℕ ↦ (M:ℝ)*((l n:ℝ)/n)) atTop (𝓝 0) := by
      simpa using lim.const_mul (M:ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u
      (Eventually.of_forall fun n ↦ by positivity) ?_
    filter_upwards [ok] with n hn
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hn.2.2) (Nat.cast_nonneg _)
  · have u : Tendsto (fun n ↦ (C:ℝ)*r n) atTop (𝓝 0) := by
      simpa using z.const_mul (C:ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u ?_ ?_
    · filter_upwards [dn] with n hn
      positivity
    filter_upwards [ok,dn,eq] with n hn pos hl
    have t : (0:ℝ) < s n := by exact_mod_cast hn.1
    have w : (l n:ℝ) ≤ C*(s n:ℝ) := by exact_mod_cast hn.2.1
    have y := mul_le_mul_of_nonneg_right w (show 0 ≤ r n from sqrt_nonneg _)
    have a' := hl.2
    unfold H at a'
    rw [div_le_iff₀ t]
    linarith [Nat.cast_nonneg (α:=ℝ) a]

end Branching.Program.Information.Invisible
