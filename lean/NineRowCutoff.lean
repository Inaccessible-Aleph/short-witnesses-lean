import ProtectedCoverage

/-! The finite nine-row construction at any diverging scale, including both
    cutoffs for the exception bound. -/
noncomputable section
namespace Branching.Program.Nine
open TraceBias Family Family.Canonical Witness Filter Real SuperlinearTime
open scoped Classical
set_option exponentiation.threshold 400

/-- Either target has polynomial-size exact DAGs with too many fast positives
    at every cutoff at or above the paper's threshold. -/
theorem exclusion {a : ℝ → ℝ} (grow : Tendsto a atTop atTop) {c : ℝ} (hc : 1/5 ≤ c) :
    ∀ᶠ n : ℕ in atTop, ∀ u : ℝ, Protected.atRate a n ≤ u →
      ∀ b : Bool, ∃ (Q : Type) (_inst : Fintype Q) (G : Graph (Fin n) Q) (ρ : Q → ℕ),
        (∀ i l j, G.edge i l j → ρ j < ρ i) ∧ Fintype.card Q ≤ 73728*n^6 + 2 ∧
        (∀ x, G.Accepts x ↔ quartic n x = b) ∧ (fiber n b).Nonempty ∧
        (2:ℝ)^(-(c*n)) < ((Time.exceptions G b u).card:ℝ) / (fiber n b).card := by
  have rate : Tendsto (fun n : ℕ => rootRate (exp (a n))) atTop atTop :=
    rootLimit.comp (tendsto_exp_atTop.comp (grow.comp tendsto_natCast_atTop_atTop))
  filter_upwards [eventually_ge_atTop 20480, rate.eventually (eventually_gt_atTop (2^301))]
    with n hn h
  intro u hu b
  apply endpoint hc (by omega) _ b
  unfold Protected.atRate at hu
  apply lt_of_lt_of_le _ hu
  rw [lt_div_iff₀ (by positivity : 0 < (2:ℝ)^301)]
  unfold rootRate at h
  rw [log_exp] at h
  exact mul_lt_mul_of_pos_left h (by exact_mod_cast (show 0 < n by omega))

end Branching.Program.Nine
end
