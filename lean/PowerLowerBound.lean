import WitnessTimeBounds

noncomputable section
namespace Branching.Program.WitnessTimeBounds
open Family.Canonical Family.Formula TraceBias Witness Real Filter WitnessEvents
open scoped Classical

theorem fifth (y : ℝ) (h : 2^40 ≤ y) : y^((1:ℝ)/5) ≤ √y / log y := by
  have a : 1 < y := by linarith
  have b : 0 < y := by linarith
  have h₁ := sqrt_le_sqrt h
  rw [show (2:ℝ)^40 = ((2:ℝ)^20)^2 by norm_num,sqrt_sq (by positivity)] at h₁
  have h₂ := sqrt_le_sqrt h₁
  rw [show (2:ℝ)^20 = (1024:ℝ)^2 by norm_num,sqrt_sq (by norm_num)] at h₂
  let t := √(√y)
  have pt : 0 < t := by unfold t; positivity
  have t₄ : t^4 = y := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_sqrt (sqrt_nonneg _),sq_sqrt b.le]
  have m : y^((1:ℝ)/5) ≤ t/4 := by
    have u : y ≤ (t/4)^5 := by
      have v : 1024 ≤ t := h₂
      nlinarith only [mul_le_mul_of_nonneg_right v (pow_nonneg pt.le 4), t₄]
    have z := Real.rpow_le_rpow b.le u (by norm_num : (0:ℝ) ≤ 1/5)
    rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ t/4),show (↑(5:ℕ):ℝ)*(1/5) = 1 by norm_num,
      Real.rpow_one] at z
    exact z
  have w := log_le_sub_one_of_pos (sqrt_pos.mpr (sqrt_pos.mpr b))
  rw [log_sqrt (sqrt_nonneg _),log_sqrt b.le] at w
  have l : log y ≤ 4*t := by unfold t; linarith
  apply (le_div_iff₀ (log_pos a)).mpr
  apply le_trans (mul_le_mul m l (log_pos a).le (by positivity))
  rw [show t/4*(4*t) = t^2 by ring,sq_sqrt (sqrt_nonneg _)]

theorem power_lower_bound (η : ℝ) (hη : 0 < η) :
    ∃ R₀ : ℝ, ∀ {N T : ℕ} {Q : Type} [Fintype Q] (G : Graph (Fin N) Q)
      (b : Bool) (S : ℝ), (Fintype.card Q:ℝ) ≤ (2:ℝ)^S →
      count (fun x ↦ within G T x ∧ quartic N x ≠ b) ≤ (2:ℝ)^((1-η)*N) →
      ∀ L : Finset (Input N), L.Nonempty →
      (∀ x ∈ L, quartic N x = b ∧ within G T x) → R₀ ≤ ratio N S L →
      (N:ℝ) * (log (log (ratio N S L)))^((1:ℝ)/5) / (2:ℝ)^45 ≤ T := by
  obtain ⟨r,h⟩ := time_lower_bound η hη
  obtain ⟨s,u⟩ := eventually_atTop.mp (SuperlinearTime.ll_lim.eventually (eventually_ge_atTop ((2:ℝ)^40)))
  refine ⟨max r s,?_⟩
  intro N T Q fq G b S size err L ne good big
  obtain ⟨d,e⟩ := max_le_iff.mp big
  exact le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (fifth _ (u _ e)) (Nat.cast_nonneg N)) (by positivity))
    (h G b S size err L ne good d)

end Branching.Program.WitnessTimeBounds
end
