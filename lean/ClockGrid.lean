import ContinuousClock
noncomputable section
namespace Branching.Program.Strong
open Branching.Program ClockEntropy Real
variable {H m D p E N : ℕ}

theorem half_two : (1:ℝ)/2 ≤ log 2 := by
  have h := log_le_sub_one_of_pos (inv_pos.mpr (by norm_num : (0:ℝ)<2))
  rw [log_inv] at h
  linarith

end Branching.Program.Strong
end
