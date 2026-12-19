import PaperAlternatives
import PaperPrediction

/-! The two alternative time bounds with the exact precision parameter. -/
noncomputable section
namespace Branching.Program.Paper
open TraceBias Family Family.Canonical Readout MeasureTheory Filter Real
open scoped Classical Topology

def penalty (r : ℝ) := (650 + 7 * logb 2 (logb 2 r)) / logb 2 r
def extra (δ : ℝ) := logb 2 (logb 2 (20/δ))

theorem penalty_zero : Tendsto penalty atTop (𝓝 0) := by
  have a : Tendsto (fun x : ℝ ↦ 1/x) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero (𝕜 := ℝ)
  have b : Tendsto (fun x : ℝ ↦ logb 2 x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_logb_div_mul_add_atTop (b:=2) 1 0 1 one_ne_zero
  convert ((a.const_mul 650).add (b.const_mul 7)).comp
    (Real.tendsto_logb_atTop (by norm_num : (1:ℝ)<2)) using 1
  · ext x; simp only [penalty,Function.comp_apply]; ring
  · norm_num

theorem extra_bound {δ : ℝ} (pos : 0 < δ) (small : δ ≤ 1) :
    ((precision δ).log2:ℝ) ≤ 1 + extra δ := by
  have h := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by norm_num : (0:ℝ)<2)
    (show 2 ≤ 20/δ from (le_div_iff₀ pos).mpr (by linarith))
  rw [logb_self_eq_one (by norm_num)] at h
  have up : (precision δ:ℝ) < logb 2 (20/δ)+1 := Nat.ceil_lt_add_one (by linarith)
  have a := log_index (m:=precision δ)
    (show (precision δ:ℝ) ≤ 2*logb 2 (20/δ) by linarith) (by linarith)
  rwa [logb_mul (by norm_num) (by linarith),logb_self_eq_one (by norm_num)] at a

/-- A common finite comparison for all independent seed spaces and readouts. -/
def Alternatives (N S T : ℕ) (δ : ℝ) (ε : ℝ) : Prop :=
  ∀ {J : Type} [MeasurableSpace J] {ν : Measure J} [IsProbabilityMeasure ν]
    {W : J → Type} [∀ i, Fintype (W i)]
    (A : ∀ i, Machine (Fin N) (W i)) (g : ∀ i, W i → ℝ),
    (∀ i q, |g i q| ≤ 1) → (∀ i, Fintype.card (W i) ≤ 2^S) →
    δ ≤ |∫ i, score (A i) (quartic N) T (g i) ∂ν| →
    (T:ℝ) ≥ (1/20-ε)*N*logb 2 (ratioReal N S δ) ∧
    (T:ℝ) ≥ (3/50-ε-(3/10)*(extra δ/logb 2 (ratioReal N S δ)))*N*logb 2 (ratioReal N S δ)

theorem alternatives {N S T : ℕ} {δ : ℝ} (hn : 0 < N) (pos : 0 < δ)
    (small : δ ≤ 1) (large : 2 ≤ ratioReal N S δ) :
    Alternatives N S T δ (penalty (ratioReal N S δ)) := by
  intro J ms ν pr W fw A g unit cap adv
  obtain ⟨i,h⟩ := find_seed A (quartic N) g unit pos small adv
  have hb := (precision_bounds pos small).1
  let L := level N S δ
  let x := logb 2 (ratioReal N S δ)
  have lc : 1 ≤ x := by
    simpa [logb_self_eq_one (by norm_num : (1:ℝ)<2)] using logb_le_logb_of_le
      (by norm_num : (1:ℝ)<2) (by norm_num : (0:ℝ)<2) large
  have xp : 0 < x := by linarith
  have lp := logb_nonneg (by norm_num : (1:ℝ)<2) lc
  have ⟨a,b⟩ : (L:ℝ) ≤ x ∧ x ≤ L+4 := level_bounds pos small large
  have c := log_index a lc
  have d := extra_bound pos small
  have h1 : 3*(N:ℝ)*L < 60*T+3*N*(640+6*(L.log2:ℝ)) := by
    exact_mod_cast dense_time hn hb (A i) (cap i) h
  have h2 : 3*(N:ℝ)*L < 50*T+3*N*(540+5*(L.log2:ℝ)+5*((precision δ).log2:ℝ)) := by
    exact_mod_cast unsampled_time hn hb (A i) (cap i) h
  have nn := Nat.cast_nonneg (α:=ℝ) N
  have mult : penalty (ratioReal N S δ) * x = 650+7*logb 2 x := div_mul_cancel₀ _ xp.ne'
  constructor
  · have u : x - 20*(penalty (ratioReal N S δ)*x) ≤ (L:ℝ) - (640+6*(L.log2:ℝ)) := by
      linarith
    change (T:ℝ) ≥ (1/20-penalty (ratioReal N S δ))*N*x
    linarith [mul_le_mul_of_nonneg_left u nn]
  · have u : 3*x - 50*(penalty (ratioReal N S δ)*x) - 15*(extra δ/x*x) ≤
        3*((L:ℝ) - (540+5*(L.log2:ℝ)+5*((precision δ).log2:ℝ))) := by
      rw [div_mul_cancel₀ _ xp.ne']
      linarith
    change (T:ℝ) ≥ (3/50-penalty (ratioReal N S δ)-(3/10)*(extra δ/x))*N*x
    linarith [mul_le_mul_of_nonneg_left u nn]

variable (S : ℕ → ℕ) (δ : ℕ → ℝ)
    (valid : ∀ᶠ n in atTop, 0 < δ n ∧ δ n ≤ 1)
    (large : Tendsto (fun n ↦ ratioReal n (S n) (δ n)) atTop atTop)

def Lower (N S : ℕ) (δ c : ℝ) : Prop :=
  ∀ {t : ℕ} {J : Type} [MeasurableSpace J] {ν : Measure J} [IsProbabilityMeasure ν]
    {W : J → Type} [∀ i, Fintype (W i)]
    (A : ∀ i, Machine (Fin N) (W i)) (g : ∀ i, W i → ℝ),
    (∀ i q, |g i q| ≤ 1) → (∀ i, Fintype.card (W i) ≤ 2^S) →
    δ ≤ |∫ i, score (A i) (quartic N) t (g i) ∂ν| →
    c*N*logb 2 (ratioReal N S δ) ≤ t

include valid large in
theorem dense_limit {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, Lower n (S n) (δ n) (1/20-ε) := by
  filter_upwards [valid,large.eventually (eventually_ge_atTop 2),eventually_gt_atTop 0,
    (penalty_zero.comp large).eventually (gt_mem_nhds he)] with n ok r hn h
  intro t J ms ν pr W fw A g unit cap adv
  have a : penalty (ratioReal n (S n) (δ n)) < ε := h
  exact le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (sub_le_sub_left a.le _) (Nat.cast_nonneg n))
    (logb_nonneg (by norm_num) (by linarith)))
    (alternatives hn ok.1 ok.2 r A g unit cap adv).1

include valid large in
theorem unsampled_limit
    (little : Tendsto (fun n ↦ extra (δ n) / logb 2 (ratioReal n (S n) (δ n)))
      atTop (𝓝 0)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, Lower n (S n) (δ n) (3/50-ε) := by
  have z := (penalty_zero.comp large).add (little.const_mul (3/10:ℝ))
  simp only [mul_zero,add_zero] at z
  filter_upwards [valid,large.eventually (eventually_ge_atTop 2),eventually_gt_atTop 0,
    z.eventually (gt_mem_nhds he)] with n ok r hn h
  intro t J ms ν pr W fw A g unit cap adv
  let x := ratioReal n (S n) (δ n)
  have a : penalty x + (3/10)*(extra (δ n)/logb 2 x) < ε := h
  have b : 3/50-ε ≤ 3/50-penalty x-(3/10)*(extra (δ n)/logb 2 x) := by linarith
  exact le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right b (Nat.cast_nonneg n))
    (logb_nonneg (by norm_num) (by linarith)))
    (alternatives hn ok.1 ok.2 r A g unit cap adv).2

end Branching.Program.Paper
