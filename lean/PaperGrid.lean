import PaperClock

/-!
# A finite clock grid with an explicit lower envelope

The grid depends only on the initial time, the initial level and the desired
fraction of undisclosed labels. Each error allowance is positive at every
point of this fixed grid.
-/
noncomputable section
namespace Branching.Program.Paper.Clock
open Real

def time (s y : ℝ) : ℕ → ℝ
  | 0 => s
  | n+1 => time s y n + time s y n / (64*(y+n))

variable {s y : ℝ}

theorem time_lower (hs : 0 < s) (hy : 0 < y) (n : ℕ) :
    s + s/64*(log (y+n) - log y) ≤ time s y n := by
  induction n with
  | zero => simp [time]
  | succ n ih =>
    have p : 0 < y+n := by positivity
    have h := log_le_sub_one_of_pos (show 0 < (y+n+1)/(y+n) by positivity)
    rw [Real.log_div (by positivity) p.ne',add_div,div_self p.ne'] at h
    have sm : s ≤ time s y n := le_trans (by
      exact le_add_of_nonneg_right (mul_nonneg (by positivity)
        (sub_nonneg.mpr (log_le_log hy (by simp))))) ih
    rw [time,Nat.cast_succ,← add_assoc]
    have b := div_le_div_of_nonneg_right sm (show 0 ≤ 64*(y+n) by positivity)
    have c := mul_le_mul_of_nonneg_left h (show 0 ≤ s/64 by positivity)
    rw [show s/(64*(y+n)) = s/64*(1/(y+n)) by field_simp] at b
    linarith

theorem stop (hs : 0 < s) (hy : 0 < y) {δ : ℝ} (hd : 0 < δ) :
    ∃ n, 2 * exp (-time s y n) ≤ δ := by
  let goal := log (2/δ)
  obtain ⟨n,hn⟩ := exists_nat_gt (exp (log y + 64*goal/s))
  have h := log_le_log (exp_pos _) (show exp (log y + 64*goal/s) ≤ y+n by linarith)
  rw [log_exp] at h
  have d := (div_le_iff₀ hs).mp (show 64*goal/s ≤ log (y+n)-log y by linarith)
  have v : goal ≤ time s y n := by linarith [time_lower hs hy n]
  have e := exp_le_exp.mpr v
  unfold goal at e
  rw [exp_log (by positivity)] at e
  refine ⟨n,?_⟩
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  exact (div_le_iff₀ hd).mp e |>.trans_eq (mul_comm _ _)

/-- A separate allowance for the uniform error and the heavy-coordinate term. -/
theorem propagate {C : ℝ} {f : ℕ → ℝ} {m : ℕ}
    (initial : exp (-y) ≤ f 0) (budget : 8*C ≤ exp y)
    (step : ∀ i < m, 7/8*f i - C*exp (-2*(y+i)) - exp (-(y+i))/8 ≤ f (i+1)) :
    exp (-(y+m)) ≤ f m := by
  induction m with
  | zero => simpa using initial
  | succ n ih =>
    have low := ih (fun i hi ↦ step i (by omega))
    have c : C*exp (-2*(y+n)) ≤ exp (-(y+n))/8 := by
      have b := budget.trans (exp_le_exp.mpr (show y ≤ y+n by simp))
      have z := mul_le_mul_of_nonneg_right b (exp_pos (-2*(y+n))).le
      rw [← exp_add, show y+n + -2*(y+n) = -(y+n) by ring] at z
      linarith
    have half : exp (-1) ≤ 1/2 := by
      rw [exp_neg,inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp (1:ℝ)])
    rw [Nat.cast_succ,← add_assoc,neg_add,exp_add]
    linarith [step n (by omega),mul_le_mul_of_nonneg_left half (exp_pos (-(y+n))).le,
      exp_pos (-(y+n))]

end Branching.Program.Paper.Clock
