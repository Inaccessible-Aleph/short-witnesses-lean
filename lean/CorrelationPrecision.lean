import PredictionLimits

/-! A numerical consequence of a small-correlation estimate.
The external correlation theorem and the construction it concerns
are not assumed as Lean constants. -/
noncomputable section
namespace Branching.Program.Precision
open Filter Real
open scoped Topology
set_option maxHeartbeats 2000000

private theorem logMargin {α : ℝ} (range : α < 1/9) (D : ℝ) :
    ∀ᶠ v : ℝ in atTop, 9*α*v + D + 74*logb 2 v < v := by
  have a : Tendsto (fun x : ℝ ↦ 1/x) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero (𝕜 := ℝ)
  have b : Tendsto (fun x : ℝ ↦ logb 2 x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_logb_div_mul_add_atTop (b:=2) 1 0 1 one_ne_zero
  have limit := (a.const_mul D).add (b.const_mul 74)
  filter_upwards [limit.eventually (gt_mem_nhds (show D*0+74*0 < 1-9*α by linarith)),
    eventually_gt_atTop (0:ℝ)] with v h pos
  change D*(1/v)+74*(logb 2 v/v) < 1-9*α at h
  field_simp at h
  linarith

/-- With k rounded up, the negative binary logarithm in the correlation
estimate eventually exceeds any prescribed multiple of the space. -/
theorem exponent {α γ : ℝ} (pos : 0 < α) (range : α < 1/9) (coef : 0 < γ) :
    ∀ᶠ v : ℝ in atTop, ∀ n s : ℝ, 0 < n → 0 < s → v = logb 2 (n/s) →
      let k := (⌈α*v⌉₊ : ℝ)
      s < γ*n*2^(-(9*k))/k^74 := by
  filter_upwards [logMargin range (9-logb 2 γ),eventually_gt_atTop (2:ℝ)] with v h hv
  intro n s hn hs eq k
  have av : 0 < α*v := mul_pos pos (by linarith)
  have lower : α*v ≤ k := Nat.le_ceil _
  have upper : k < α*v+1 := Nat.ceil_lt_add_one av.le
  have pk := av.trans_le lower
  have kv : k ≤ v := by nlinarith
  have t : (1:ℝ)<2 := by norm_num
  have z : (0:ℝ)<2 := by norm_num
  have l := logb_le_logb_of_le t pk kv
  have p2 : 0 < (2:ℝ)^(-(9*k)) := by positivity
  by_contra! small
  have hlog := logb_le_logb_of_le t (by positivity) small
  rw [logb_div (by positivity) (by positivity),logb_mul (by positivity) p2.ne',
    logb_mul coef.ne' hn.ne',logb_rpow z (by norm_num : (2:ℝ) ≠ 1),logb_pow] at hlog
  rw [logb_div hn.ne' hs.ne'] at eq
  norm_num only [Nat.cast_ofNat] at hlog
  linarith only [l,h,upper,eq,hlog]

/-- Transfer the external estimate to an arbitrary target advantage.
W denotes the original space plus log₂(2/δ), s its integer ceiling.
β is the fraction of the input reserved for data. -/
theorem timeBound {α γ β a : ℝ} (pos : 0 < α) (range : α < 1/9) (coef : 0 < γ)
    (fraction : 0 < β) (target : a < α*β) :
    ∀ᶠ r : ℝ in atTop, ∀ N W n s δ T : ℝ, 0 < N → 1 ≤ W → β*N ≤ n →
      W ≤ s → s ≤ 2*W → 0 < δ → logb 2 (1/δ) ≤ W → r = logb 2 (N/W) →
      let v := logb 2 (n/s)
      let k := (⌈α*v⌉₊ : ℝ)
      (T ≤ α*n*v → δ ≤ 2^(-(γ*n*2^(-(9*k))/k^74))) → a*N*r < T := by
  let d := logb 2 (β/2)
  obtain ⟨v₀,hv⟩ := eventually_atTop.1 (exponent pos range coef)
  filter_upwards [eventually_gt_atTop (max v₀ 0-d),
    eventually_gt_atTop (-(α*β*d)/(α*β-a))] with r hr large
  intro N W n s δ T hN hW hn hs top hδ prec eq v k bound
  have pw : 0 < W := by linarith
  have ps := pw.trans_le hs
  have pn := (mul_pos fraction hN).trans_le hn
  have t : (1:ℝ)<2 := by norm_num
  have shift : r+d ≤ v := by
    unfold v d
    rw [eq,← logb_mul (by positivity) (by positivity)]
    apply logb_le_logb_of_le t (by positivity)
    rw [div_mul_div_comm,div_le_div_iff₀ (by positivity) ps]
    nlinarith only [mul_le_mul_of_nonneg_right hn ps.le,
      mul_le_mul_of_nonneg_left top pn.le]
  have vpos : 0 < v := by linarith [le_max_right v₀ (0:ℝ)]
  have enough : v₀ ≤ v := by linarith [le_max_left v₀ (0:ℝ)]
  have margin := hv v enough n s pn ps rfl
  have time : α*n*v < T := by
    by_contra! small
    have e := logb_le_logb_of_le t hδ (bound small)
    rw [logb_rpow (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ) ≠ 1)] at e
    rw [one_div,logb_inv] at prec
    change s < γ*n*2^(-(9*k))/k^74 at margin
    linarith only [hs,e,margin,prec]
  have grow := (div_lt_iff₀ (sub_pos.mpr target)).mp large
  apply lt_trans _ time
  have z := mul_le_mul_of_nonneg_left shift (mul_pos pos fraction).le
  have zz := mul_le_mul_of_nonneg_left hn (mul_pos pos vpos).le
  have gain : a*r < α*β*v := by linarith
  linarith only [mul_lt_mul_of_pos_right gain hN,zz]

end Branching.Program.Precision
end
