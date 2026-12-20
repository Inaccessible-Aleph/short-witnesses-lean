import BitRank

/-! A uniform entropy estimate for any fixed bit budget below one half. -/
noncomputable section
namespace Branching.Program.Paper.Encoded
open Real Finset

theorem generating (M T : ℕ) {z : ℝ} (lo : 0 ≤ z) (hi : z ≤ 1) :
    (monomials M T : ℝ) * z^T ≤ (z+1)^M := by
  rw [monomials,Nat.cast_sum,Finset.sum_mul,add_pow]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.succ_le_succ (min_le_right T M))) (fun _ _ _ ↦ by positivity))
  apply Finset.sum_le_sum
  intro k hk
  have l := (le_min_iff.mp (Nat.le_of_lt_succ (mem_range.mp hk))).1
  rw [one_pow,mul_one]
  calc
    _ ≤ (M.choose k:ℝ) * z^k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one lo hi l) (by positivity)
    _ = _ := by ring


/-- Binary entropy in bits, in the odds-ratio parametrization. -/
def Hbits (b : ℝ) := logb 2 (b/(1-b)+1) - b*logb 2 (b/(1-b))

theorem entropy_eq {b : ℝ} (h : 0 < b) (u : b < 1/2) :
    Hbits b = -b*logb 2 b - (1-b)*logb 2 (1-b) := by
  have p : 0 < 1-b := by linarith
  have e : b/(1-b)+1 = 1/(1-b) := by field_simp; ring
  unfold Hbits logb
  rw [e,log_div one_ne_zero p.ne',log_one,log_div h.ne' p.ne']
  ring

theorem entropy_lt {b : ℝ} (h : 0 < b) (u : b < 1/2) : Hbits b < 1 := by
  have p : 0 < 1-b := by linarith
  have l := log_pos (by norm_num : (1:ℝ)<2)
  have j {x : ℝ} (pos : 0 < x) (ne : 2*x ≠ 1) :
      x*(-log 2-log x) < 1/2-x := by
    have z := log_lt_sub_one_of_pos (by positivity : 0 < 1/(2*x))
      (by intro eq; have v := (div_eq_iff (by positivity : 0 < 2*x).ne').mp eq; apply ne; linarith)
    rw [log_div one_ne_zero (by positivity),log_one,log_mul (by norm_num) pos.ne'] at z
    have r := mul_lt_mul_of_pos_left z pos
    rw [mul_sub,mul_sub,show x*(1/(2*x)) = 1/2 by field_simp] at r
    linarith
  rw [entropy_eq h u]
  unfold logb
  field_simp
  linarith [j h (by linarith),j p (by linarith)]

theorem entropy_bound (M T : ℕ) {b : ℝ} (h : 0 < b) (u : b < 1/2)
    (low : (T:ℝ) ≤ b*M) : (monomials M T:ℝ) ≤ (2:ℝ)^(Hbits b*M) := by
  let z := b/(1-b)
  have p : 0 < 1-b := by linarith
  have a : 0 < z := div_pos h p
  have l : z ≤ 1 := (div_le_iff₀ p).mpr (by linarith)
  have m := generating M T a.le l
  have k := log_nonpos a.le l
  have eq : (z+1)^M / z^T = (2:ℝ)^(logb 2 (z+1)*M-logb 2 z*T) := by
    rw [rpow_sub (by norm_num : (0:ℝ)<2),rpow_mul_natCast (by norm_num),
      rpow_mul_natCast (by norm_num),rpow_logb (by norm_num) (by norm_num) (by positivity),
      rpow_logb (by norm_num) (by norm_num) a]
  apply le_trans ((le_div_iff₀ (pow_pos a T)).mpr m)
  rw [eq]
  apply rpow_le_rpow_of_exponent_le (by norm_num)
  have non : logb 2 z ≤ 0 := div_nonpos_of_nonpos_of_nonneg k (log_nonneg (by norm_num))
  change _ ≤ (logb 2 (z+1) - b*logb 2 z)*M
  linarith [mul_le_mul_of_nonpos_left low non]

end Branching.Program.Paper.Encoded
end
