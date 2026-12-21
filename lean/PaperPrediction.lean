import PublicClaims
import PaperRandom

/-!
# The state theorem for real readouts and the asymptotic prediction corollary
-/

noncomputable section
namespace Branching.Program.Paper
open TraceBias Family Family.Canonical Readout MeasureTheory Filter Real
open scoped Classical Topology

variable {N S T : ℕ} {I : Type*} [MeasurableSpace I] {μ : Measure I}
    [IsProbabilityMeasure μ] {Q : I → Type} [∀ i, Fintype (Q i)]

/-- The finite theorem applied to a seed that beats the rounded threshold. -/
theorem seeded_time (A : ∀ i, Machine (Fin N) (Q i))
    (g : ∀ i, Q i → ℝ) (unit : ∀ i q, |g i q| ≤ 1)
    (hn : 0 < N) (cap : ∀ i, Fintype.card (Q i) ≤ 2^S)
    {δ : ℝ} (pos : 0 < δ) (small : δ ≤ 1)
    (adv : δ ≤ |∫ i, score (A i) (quartic N) T (g i) ∂μ|) :
    3*N*level N S δ < 50*T + 3*N*(512+7*(level N S δ).log2) := by
  obtain ⟨i,w⟩ := find_seed A (quartic N) g unit pos small adv
  exact Review.finite_bias hn (precision_bounds pos small).1 (A i) (cap i) w

/-- The coefficient is uniform over all seed spaces, machines, readouts and parameters. -/
theorem randomized_prediction (A : ∀ i, Machine (Fin N) (Q i))
    (g : ∀ i, Q i → ℝ) (unit : ∀ i q, |g i q| ≤ 1)
    (hn : 0 < N) (cap : ∀ i, Fintype.card (Q i) ≤ 2^S)
    {δ : ℝ} (pos : 0 < δ) (small : δ ≤ 1)
    (adv : δ ≤ |∫ i, score (A i) (quartic N) T (g i) ∂μ|)
    (r : 2 ≤ ratioReal N S δ) :
    (3/50 - overhead (ratioReal N S δ)) * N * logb 2 (ratioReal N S δ) ≤ T :=
  leading pos small r (seeded_time A g unit hn cap pos small adv)

/-- The epsilon form of Corollary 4, without a free asymptotic error term. -/
theorem prediction_limit {ε : ℝ} (he : 0 < ε) :
    ∃ R₀ : ℝ, ∀ {n s t : ℕ} {δ : ℝ} {J : Type} [MeasurableSpace J]
      {ν : Measure J} [IsProbabilityMeasure ν] {W : J → Type} [∀ i, Fintype (W i)]
      (A : ∀ i, Machine (Fin n) (W i)) (g : ∀ i, W i → ℝ),
      (∀ i q, |g i q| ≤ 1) → 0 < n → (∀ i, Fintype.card (W i) ≤ 2^s) →
      0 < δ → δ ≤ 1 → δ ≤ |∫ i, score (A i) (quartic n) t (g i) ∂ν| →
      R₀ ≤ ratioReal n s δ → (3/50-ε)*n*logb 2 (ratioReal n s δ) ≤ t := by
  obtain ⟨R,hR⟩ := eventually_atTop.1 (overhead_zero.eventually (gt_mem_nhds he))
  refine ⟨max R 2, ?_⟩
  intro n s t δ J ms ν pr W fw A g unit hn cap pos small adv large
  obtain ⟨u,v⟩ := max_le_iff.mp large
  have b := randomized_prediction A g unit hn cap pos small adv v
  have h : overhead (ratioReal n s δ) < ε := hR _ u
  have p := Real.logb_nonneg (by norm_num : (1:ℝ)<2) (show 1 ≤ ratioReal n s δ by linarith)
  exact le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (sub_le_sub_left h.le _) (Nat.cast_nonneg n)) p) b

end Branching.Program.Paper
