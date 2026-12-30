import OctaveGrid
import EarlyPowers
import CycleDeletion
import EarlyAcceptance
import PrefixErrorRates

/-! The rate and its inverse are stated on their eventual real domains. -/
noncomputable section
namespace Branching.Program.SuperlinearTime
open Real Filter

def speedup (y : ℝ) := √y / log y
def ll (x : ℝ) := log (log x)
def pace (x : ℝ) := speedup (ll x)

theorem grows : Tendsto speedup atTop atTop := by
  refine tendsto_atTop.2 ?_
  intro b
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop ((4*|b|)^4)] with y h u
  have hy : 0 < y := by linarith
  have m := sqrt_le_sqrt u
  rw [show (4*|b|)^4 = ((4*|b|)^2)^2 by ring, sqrt_sq (by positivity)] at m
  have j := sqrt_le_sqrt m
  rw [sqrt_sq (by positivity)] at j
  have l := log_le_sub_one_of_pos (sqrt_pos.mpr (sqrt_pos.mpr hy))
  rw [log_sqrt (sqrt_nonneg _),log_sqrt hy.le] at l
  apply (le_div_iff₀ (log_pos (by linarith : 1 < y))).mpr
  have a : b ≤ √(√y)/4 := by linarith [le_abs_self b]
  have w : log y ≤ 4*√(√y) := by linarith
  have v := mul_le_mul a w (log_nonneg (by linarith)) (by positivity)
  linarith [sq_sqrt (sqrt_nonneg y)]

theorem ll_lim : Tendsto ll atTop atTop := tendsto_log_atTop.comp tendsto_log_atTop
theorem limit : Tendsto pace atTop atTop := grows.comp ll_lim

theorem compare_rate {z y : ℝ} (h : exp 1 ≤ z) (u : exp 1 ≤ y) (d : z/4 ≤ y) :
    speedup z / 4 ≤ speedup y := by
  have p := lt_of_lt_of_le (exp_pos _) h
  have r := lt_of_lt_of_le (exp_pos _) u
  have l := log_le_log (exp_pos _) h
  have m := log_le_log (exp_pos _) u
  rw [log_exp] at l m
  have a := sqrt_pos.mpr p
  have b := sqrt_pos.mpr r
  have e : √z ≤ 2*√y := by nlinarith [sq_sqrt p.le,sq_sqrt r.le]
  have t := log_le_sub_one_of_pos (div_pos b a)
  rw [log_div b.ne' a.ne',log_sqrt p.le,log_sqrt r.le] at t
  have k := (le_div_iff₀ a).mp (show log y / 2 - log z / 2 + 1 ≤ √y / √z by linarith)
  unfold speedup
  rw [show (√z / log z)/4 = √z/(log z * 4) by ring, div_le_div_iff₀ (by linarith) (by linarith)]
  linarith [mul_le_mul_of_nonneg_right e (by linarith : 0 ≤ log z),
    mul_le_mul_of_nonneg_left l b.le]

end Branching.Program.SuperlinearTime
