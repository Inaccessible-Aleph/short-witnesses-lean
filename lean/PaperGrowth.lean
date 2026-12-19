import PaperPrediction
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Coefficients relative to N log₂ N

If the denominator of R grows as N^(θ+o(1)), its logarithm costs a fraction
θ of the leading term. This includes a logarithmic space budget at fixed
advantage and subpolynomial space at advantage 2^(-N^θ).
-/
noncomputable section
namespace Branching.Program.Paper
open Real Filter MeasureTheory Family.Canonical
open scoped Topology

theorem scale_log {n : ℕ} {D a : ℝ} (hn : 0 < n) (hd : 0 < D)
    (cap : D ≤ (n:ℝ)^a) :
    (n:ℝ)^(1-a) ≤ n / D ∧ (1-a)*logb 2 n ≤ logb 2 (n/D) := by
  have p : (0:ℝ) < n := by exact_mod_cast hn
  have h : (n:ℝ)^(1-a) ≤ n / D := by
    rw [rpow_sub p,rpow_one]
    exact div_le_div_of_nonneg_left p.le hd cap
  have g := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) h
  rw [logb_rpow_eq_mul_logb_of_pos p] at g
  exact ⟨h,g⟩

/-- A uniform epsilon bound. The small positive slack in the exponent is
chosen before the threshold on input length and all algorithm parameters. -/
theorem growth_limit {θ ε : ℝ} (lo : 0 ≤ θ) (hi : θ < 1) (he : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ ∃ N : ℕ, ∀ {n s t : ℕ} {δ : ℝ} {J : Type} [MeasurableSpace J]
      {ν : Measure J} [IsProbabilityMeasure ν] {W : J → Type} [∀ i, Fintype (W i)]
      (A : ∀ i, Machine (Fin n) (W i)) (g : ∀ i, W i → ℝ),
      (∀ i q, |g i q| ≤ 1) → N ≤ n → (∀ i, Fintype.card (W i) ≤ 2^s) →
      0 < δ → δ ≤ 1 → δ ≤ |∫ i, score (A i) (quartic n) t (g i) ∂ν| →
      s + logb 2 (2/δ) ≤ (n:ℝ)^(θ+a) →
      (3*(1-θ)/50-ε)*n*logb 2 n ≤ t := by
  let a := min (min (ε/2) ((1-θ)/2)) (1/100)
  have ha : 0 < a := by unfold a; exact lt_min (lt_min (by linarith) (by linarith)) (by norm_num)
  have aa : a ≤ 1/100 := min_le_right _ _
  have ab : a ≤ (1-θ)/2 := (min_le_left _ _).trans (min_le_right _ _)
  have ac : a ≤ ε/2 := (min_le_left _ _).trans (min_le_left _ _)
  obtain ⟨R,hR⟩ := prediction_limit ha
  have div := (tendsto_rpow_atTop (show 0 < 1-(θ+a) by linarith)).comp
    tendsto_natCast_atTop_atTop
  obtain ⟨N,hN⟩ := eventually_atTop.mp (div.eventually (eventually_ge_atTop R))
  refine ⟨a,ha,N+1,?_⟩
  intro n s t δ J ms ν pr W fw A g unit hn cap pos small adv budget
  have h2 : 1 < 2/δ := (lt_div_iff₀ pos).mpr (by linarith)
  have d := add_pos_of_nonneg_of_pos (Nat.cast_nonneg (α:=ℝ) s)
    (logb_pos (by norm_num : (1:ℝ)<2) h2)
  obtain ⟨u,v⟩ := scale_log (by omega : 0 < n) d budget
  have b := hR A g unit (by omega) cap pos small adv ((hN n (by omega)).trans u)
  have pp : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have lg := logb_nonneg (by norm_num : (1:ℝ)<2)
    (show (1:ℝ) ≤ n by exact_mod_cast (show 1 ≤ n by omega))
  have z : 3*(1-θ)/50-ε ≤ (3/50-a)*(1-(θ+a)) := by
    linarith [mul_nonneg ha.le lo,_root_.sq_nonneg a]
  apply le_trans _ b
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right z pp) lg)
  rw [mul_right_comm (3/50-a) (1-(θ+a)),mul_assoc]
  exact mul_le_mul_of_nonneg_left v (mul_nonneg (by linarith) pp)

theorem logarithmic_space (C D : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ x : ℝ in atTop, C*logb 2 x + D ≤ x^a := by
  have u := (isLittleO_log_rpow_atTop ha).tendsto_div_nhds_zero
  have v := (tendsto_rpow_atTop ha).inv_tendsto_atTop
  have w : Tendsto (fun x : ℝ ↦ (C*logb 2 x+D)/x^a) atTop (𝓝 0) := by
    convert (u.const_mul (C/log 2)).add (v.const_mul D) using 1
    · ext x
      rw [logb,Pi.inv_apply]
      ring
    · simp
  filter_upwards [w.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),
    eventually_gt_atTop (0:ℝ)] with x hx px
  simpa using (div_lt_iff₀ (rpow_pos_of_pos px a)).mp hx |>.le

theorem power_advantage {θ a : ℝ} (ht : 0 ≤ θ) (ha : 0 < a) :
    ∀ᶠ x : ℝ in atTop, ∀ S : ℝ, S ≤ x^a →
      S + logb 2 (2/((2:ℝ)^(-(x^θ)))) ≤ x^(θ+2*a) := by
  filter_upwards [(tendsto_rpow_atTop ha).eventually (eventually_ge_atTop 3),
    eventually_ge_atTop (1:ℝ)] with x hx px
  intro S hS
  have pos : 0 < x := by linarith
  have u := one_le_rpow px ht
  rw [logb_div (by norm_num) (by positivity),logb_self_eq_one (by norm_num),
    logb_rpow_eq_mul_logb_of_pos (by norm_num),logb_self_eq_one (by norm_num),
    two_mul,rpow_add pos,rpow_add pos]
  have ab : x^θ ≤ x^θ*x^a := by nlinarith
  have ba : x^a ≤ x^θ*x^a := by nlinarith
  linarith [mul_le_mul_of_nonneg_left hx (show 0 ≤ x^θ*x^a by positivity)]

end Branching.Program.Paper
