import TimeScale

/-! The loss in effective space caused by recording a layer number. -/

noncomputable section
namespace Branching.Program.Precision
open Real

/-- Loss in the logarithmic scale when layer tags cost at most three log N bits. -/
theorem layerOverhead {n w b : ℝ} (hn : w ≤ n) (hw : 1 ≤ w) (hb : w ≤ b)
    (tag : b ≤ w + 3 * logb 2 n) :
    logb 2 (n/w) - logb 2 (7 + 3 * logb 2 (n/w)) ≤ logb 2 (n/b) := by
  have wp : 0 < w := by linarith
  have bp : 0 < b := wp.trans_le hb
  have np := wp.trans_le hn
  have lp := log_pos (by norm_num : (1:ℝ)<2)
  have nn : 0 ≤ logb 2 (n/w) := logb_nonneg (by norm_num) ((one_le_div wp).mpr hn)
  have x : logb 2 w ≤ 2*w := by
    have j := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(2:ℝ)⁻¹)
    rw [log_inv] at j
    have l : 1/2 ≤ log 2 := by linarith
    rw [logb,div_le_iff₀ lp]
    linarith only [mul_le_mul_of_nonneg_left l wp.le,log_le_sub_one_of_pos wp]
  have e : logb 2 n = logb 2 (n/w)+logb 2 w := by rw [logb_div np.ne' wp.ne']; ring
  have y : b/w ≤ 7 + 3 * logb 2 (n/w) := by
    rw [div_le_iff₀ wp]
    linarith only [tag,e,x,le_mul_of_one_le_right nn hw]
  have h := div_le_div_of_nonneg_right (log_le_log (div_pos bp wp) y) lp.le
  change logb 2 (b/w) ≤ logb 2 _ at h
  rw [logb_div bp.ne' wp.ne'] at h
  rw [logb_div np.ne' bp.ne']
  linarith only [e,h]
end Branching.Program.Precision
end
