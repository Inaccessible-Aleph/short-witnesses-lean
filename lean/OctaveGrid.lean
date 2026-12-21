import ClockGrid

/- A second clock schedule. All differential and extraction estimates are shared. -/
noncomputable section
namespace Branching.Program.Paper.ClockProof
open Finset Real Ordered History
open scoped Classical
open Clock
theorem log_gain {y : ℝ} (hy : 0 < y) :
    (2/15:ℝ) * (log (y+1) - log y) ≤ log (1 + 2/(15*y)) := by
  let d := 1 + 2/(15*y)
  have hp : 0 < d := by unfold d; positivity
  have h := log_le_sub_one_of_pos (show 0 < ((y+1)/y)/d by positivity)
  have k := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_div (by positivity) hp.ne', log_div (by positivity) hy.ne'] at h
  rw [log_inv] at k
  have c : (2/15:ℝ)*(((y+1)/y)/d-1) + (13/15:ℝ)*(d⁻¹-1) = 0 := by
    field_simp
    unfold d
    field_simp
    ring
  change _ ≤ log d
  linarith

def rapidTime (H : ℝ) : ℕ → ℝ
  | 0 => 1/(20*H)
  | i+1 => rapidTime H i * (1 + 2/(15*(64+i)))

theorem grid_growth {H : ℝ} (h : 0 < H) (k : ℕ) :
    0 < rapidTime H k ∧ log (1/(20*H)) + (2/15:ℝ)*(log (64+k) - log 64) ≤ log (rapidTime H k) := by
  induction k with
  | zero => simp [rapidTime,h]
  | succ i ih =>
    rw [rapidTime,log_mul ih.1.ne' (by positivity),Nat.cast_succ,← add_assoc]
    have hp := ih.1
    exact ⟨by positivity,by linarith [ih.2,log_gain (show (0:ℝ)<64+i by positivity)]⟩

theorem e_lower : (21:ℝ)/8 ≤ exp 1 := by
  have h := add_one_le_exp ((1:ℝ)/16)
  have d := pow_le_pow_left₀ (by norm_num : 0 ≤ (1:ℝ)/16+1) h 16
  rw [← exp_nat_mul, show (↑(16:ℕ):ℝ)*(1/16) = 1 by norm_num] at d
  exact le_trans (by norm_num) d

theorem retain_fast {y f f' : ℝ} (high : 64 ≤ y) (low : exp (-y) ≤ f)
    (step : f - f' ≤ 3/5 * f + 3/log 2 * exp (-(9*y/8)) + exp (-y)/128) :
    exp (-(y+1)) ≤ f' := by
  have hl := Branching.Program.Strong.half_two
  have small : 3/log 2 ≤ 6 := (div_le_iff₀ (by linarith : 0 < log 2)).mpr (by linarith)
  have h8 : (768:ℝ) ≤ exp 8 := by
    have w := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤21/8) e_lower 8
    rw [← exp_nat_mul, show (↑(8:ℕ):ℝ)*1 = 8 by norm_num] at w
    exact le_trans (by norm_num) w
  have x : exp (-(9*y/8)) ≤ exp (-y)/768 := by
    have h := exp_le_exp.mpr (show -(9*y/8) ≤ -y - 8 by linarith)
    rw [exp_sub] at h
    exact h.trans (div_le_div_of_nonneg_left (exp_pos _).le (by norm_num) h8)
  have s := mul_le_mul small x (exp_pos _).le (by norm_num : (0:ℝ) ≤ 6)
  rw [show -(y+1) = -y - 1 by ring,exp_sub]
  have w := div_le_div_of_nonneg_left (exp_pos (-y)).le (by norm_num : (0:ℝ)<21/8) e_lower
  linarith [exp_pos (-y)]

theorem small_start : exp (-64) ≤ 1/2 := by
  rw [exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp (64:ℝ)])

theorem errs8 {g q : ℝ} (hq : 0 < q) (qu : q ≤ 1/2) (hs : g ≤ q^2) :
    (3/5 + (1-q)/(1-(1-q)))*g + 2*(16/log 2*(1-(1-q))) ≤
      (2+32/log 2)*q := by
  rw [show 1-(1-q) = q by ring]
  have a : 0 ≤ 3/5 + (1-q)/q := by
    have : 0 ≤ 1-q := by linarith
    positivity
  have h := mul_le_mul_of_nonneg_left hs a
  have e : (1-q)/q*q^2 = (1-q)*q := by field_simp
  have l : 32/log 2 = 2*(16/log 2) := by ring
  rw [l]
  nlinarith

end Branching.Program.Paper.ClockProof

end
