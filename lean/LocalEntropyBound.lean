import EqualMarginal
import VariableClockBounds

noncomputable section
namespace Branching.Program.ClockEntropy
open Finset Witness TraceBias Real Filter
open scoped Classical Topology
open EqualMarginal
set_option maxHeartbeats 1000000

/-- The literal local inequality, with coefficient 66 and no grid restrictions. -/
theorem local_entropy_step {n p : ℕ} {M : Model n p} (μ : Law M) {s h r z : ℝ}
    (hs : 0 ≤ s) (hh : 0 ≤ h) (hr : 0 < r) (cap : 2*h*r ≤ 1)
    (hz : 0 < z) (zu : z ≤ 1/2) (gap : μ.G s ≤ z^2) :
    (1-2*h*r)*μ.F s - ((2+s*r)/log 2)*exp (-(s*r)) - 66*z ≤ μ.F (s+h) := by
  have a := μ.step hs hr.le hh (show 1/2 ≤ 1-z by linarith) (by linarith)
  have c : 2*(h*r) ≤ 1 := by linarith
  have b := slackErrors (by positivity) c hz zu gap
  have low := Strong.half_two
  have l : 32/log 2 ≤ 64 := (div_le_iff₀ (by linarith : 0 < log 2)).mpr (by linarith)
  have d := b.trans (mul_le_mul_of_nonneg_right (by linarith : 2+32/log 2 ≤ 66) hz.le)
  simp only [div_eq_mul_inv] at a d ⊢
  linarith

end Branching.Program.ClockEntropy
end
