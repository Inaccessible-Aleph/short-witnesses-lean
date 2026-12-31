import LocalEntropyBound
import RelativeEntropy

/-!
# Averaging two disclosure estimates

Fix the entire mask first.  The clock estimates have an extensive error
proportional to its size. Averaging therefore requires only the mean size.
In particular no derivative in the mask density is being asserted here.
-/
noncomputable section
namespace Branching.Program.ClockEntropy.EqualMarginal.Law
open Finset Real Witness TraceBias
variable {n p : ℕ} {M : Model n p} (μ : Law M) {s h r ε z : ℝ}

/-- The relative charge for any equal-marginal mask, including masks with
a positive probability of keeping no coordinates. -/
theorem relativeCharge (hs : 0 ≤ s) (hr : 0 ≤ r) (hh : 0 ≤ h)
    (large : 1 ≤ s*r) (ep : 0 < ε) (el : ε ≤ 1) (zp : 0 < z)
    (fit : 32*(s*r)*z ≤ ε) :
    (1-2*(h*r)*(1+ε))*μ.F s - (2*(h*r)*(1+ε)+(1-z)/z)*μ.G s -
      (20+2*(s*r))/log 2*exp (-(s*r)) ≤ μ.F (s+h) := by
  have half : 1/2 ≤ 1-z := by nlinarith
  have top : 1-z < 1 := by linarith
  have ok : 32*(s*r)*(1-(1-z)) ≤ ε := by simpa using fit
  have b := μ.mono fun D ↦
    M.relative_clock_step D.toList D.nodup_toList hs hr hh half top large ep el ok
  simp only [minus',plus',times',length_toList,cardinal] at b
  rw [show 1-(1-z) = z by ring] at b
  change μ.H s - μ.H (s+h) ≤ (1-z)/z*(μ.L s - μ.H s) +
    2*(h*r)*(1+ε)*μ.L s + (2*(1/log 2)*((2+s*r)*exp (-(s*r))) +
    2*(8/log 2*exp (-(s*r))))*μ.size at b
  have hn := μ.sp.ne'
  unfold F G
  apply (mul_le_mul_iff_left₀ μ.sp).mp
  rw [sub_mul,sub_mul,mul_assoc,mul_assoc (2*(h*r)*(1+ε)+(1-z)/z),
      div_mul_cancel₀ _ hn,div_mul_cancel₀ _ hn,div_mul_cancel₀ _ hn]
  simp only [div_eq_mul_inv] at b ⊢
  linarith

/-- The square-root error on the same mask law, prior to bounding the gap. -/
theorem squareRootCharge (hs : 0 ≤ s) (hr : 0 ≤ r) (hh : 0 ≤ h)
    (zp : 0 < z) (zu : z ≤ 1/2) :
    (1-2*(h*r))*μ.F s - (2*(h*r)+(1-z)/z)*μ.G s -
      (3/log 2*exp (-(s*r)/2) + 2*(16/log 2*z)) ≤ μ.F (s+h) := by
  have half : 1/2 ≤ 1-z := by linarith
  have top : 1-z < 1 := by linarith
  have b := μ.mono fun D ↦ M.clock_step D.toList D.nodup_toList hs hr hh half top
  simp only [minus',plus',times',length_toList,cardinal] at b
  rw [show 1-(1-z) = z by ring] at b
  change μ.H s - μ.H (s+h) ≤ (1-z)/z*(μ.L s - μ.H s) +
    2*(h*r)*μ.L s + (3/log 2*exp (-(s*r)/2) + 2*(16/log 2*z))*μ.size at b
  have hn := μ.sp.ne'
  unfold F G
  apply (mul_le_mul_iff_left₀ μ.sp).mp
  rw [sub_mul,sub_mul,mul_assoc,mul_assoc (2*(h*r)+(1-z)/z),
      div_mul_cancel₀ _ hn,div_mul_cancel₀ _ hn,div_mul_cancel₀ _ hn]
  linarith

/-- The square-root alternative with the paper's coefficient, equation (23). -/
theorem squareRootStep (hs : 0 ≤ s) (hh : 0 ≤ h) (hr : 0 < r) (cap : 2*h*r ≤ 1)
    (hz : 0 < z) (zu : z ≤ 1/2) (gap : μ.G s ≤ z^2) :
    (1-2*h*r)*μ.F s - 3/log 2*exp (-(s*r)/2) - 66*z ≤ μ.F (s+h) := by
  have a := μ.squareRootCharge hs hr.le hh hz zu
  have c : 2*(h*r) ≤ 1 := by linarith
  have b := slackErrors (by positivity) c hz zu gap
  have low := Strong.half_two
  have l : 32/log 2 ≤ 64 := (div_le_iff₀ (by linarith : 0 < log 2)).mpr (by linarith)
  have d := b.trans (mul_le_mul_of_nonneg_right (by linarith : 2+32/log 2 ≤ 66) hz.le)
  rw [show 1-(1-z)=z by ring] at d
  simp only [div_eq_mul_inv] at a d ⊢
  linarith

end Branching.Program.ClockEntropy.EqualMarginal.Law
end
