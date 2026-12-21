import OctaveGrid

/-! One step has room for two additive losses of exp(-v²)/v² each. -/
noncomputable section
namespace Branching.Program.Paper.ClockProof
open Real
namespace Slack

theorem heavy {v : ℝ} (h : 4096 ≤ v) :
    (1/log 2)*((2+(v^2+v))*exp (-(v^2+v))) ≤ exp (-(v^2))/v^2 := by
  have p : 0 < v := by linarith
  have hl := Strong.half_two
  have f : 1/log 2 ≤ 2 := (div_le_iff₀ (by linarith : 0 < log 2)).mpr (by linarith)
  have e : 6*v^4 ≤ exp v := by
    have a := pow_le_pow_left₀ (show 0 ≤ v/6 by positivity)
      (show v/6 ≤ exp (v/6) by linarith [add_one_le_exp (v/6)]) 6
    rw [← exp_nat_mul,show ((6:ℕ):ℝ)*(v/6) = v by push_cast; ring] at a
    refine le_trans ?_ a
    have g : 6^7 ≤ v^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_right g (pow_nonneg p.le 4)]
  have b : (1/log 2)*(2+(v^2+v))*v^2 ≤ exp v := by
    apply le_trans _ e
    have z : 1/log 2*(2+(v^2+v)) ≤ 6*v^2 :=
      le_trans (mul_le_mul_of_nonneg_right f (by positivity)) (by nlinarith)
    linarith [mul_le_mul_of_nonneg_right z (sq_nonneg v)]
  rw [show -(v^2+v) = -(v^2)-v by ring,exp_sub,← mul_div_assoc,← mul_div_assoc,
      div_le_div_iff₀ (exp_pos _) (by positivity)]
  linarith [mul_le_mul_of_nonneg_left b (exp_pos (-(v^2))).le]

theorem reserve {v B : ℝ} (h : 4096 ≤ v) (c : v ≤ 2*B) :
    exp (-(8*B^2))/128 ≤ exp (-(v^2))/v^2 := by
  have p : 0 < v := by linarith
  have q : v^2 ≤ 4*B^2 := by nlinarith [pow_le_pow_left₀ p.le c 2]
  have u : v^2 ≤ exp (8*B^2-v^2) := by linarith [add_one_le_exp (8*B^2-v^2)]
  have d := mul_le_mul_of_nonneg_right u (exp_pos (-(8*B^2))).le
  rw [← exp_add, show 8*B^2-v^2 + -(8*B^2) = -(v^2) by ring] at d
  apply (le_div_iff₀ (by positivity : 0 < v^2)).mpr
  linarith [exp_pos (-(v^2))]

def coeff (v : ℝ) := 2*(v+1)/(v*(v+8))

theorem room {v : ℝ} (h : 4096 ≤ v) :
    0 ≤ coeff v ∧ coeff v ≤ 1 ∧ coeff v + 6/v^2 ≤ 2/v := by
  have p : 0 < v := by linarith
  unfold coeff
  refine ⟨by positivity,?_,?_⟩
  · rw [div_le_iff₀ (by positivity)]
    nlinarith
  · field_simp
    linarith

theorem decrease {v : ℝ} (h : 4096 ≤ v) :
    exp (-((v+1/v^2)^2)) ≤ (1-2/v+4/v^2)*exp (-(v^2)) := by
  have p : 0 < v := by linarith
  have a : -((v+1/v^2)^2) ≤ -(v^2)-2/v := by
    rw [add_sq, show 2*v*(1/v^2) = 2/v by field_simp]
    linarith [sq_nonneg (1/v^2)]
  apply (exp_le_exp.mpr a).trans
  rw [exp_sub,div_eq_mul_inv,mul_comm _ (exp (2/v))⁻¹]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  rw [← one_div]
  apply (one_div_le_one_div_of_le (by positivity) (add_one_le_exp (2/v))).trans
  field_simp
  nlinarith

theorem keep {v f f' : ℝ} (h : 4096 ≤ v) (b : exp (-(v^2)) ≤ f)
    (d : f - f' ≤ coeff v*f + exp (-(v^2))/v^2 + exp (-(v^2))/v^2) :
    exp (-((v+1/v^2)^2)) ≤ f' := by
  obtain ⟨_,u,c⟩ := room h
  have a := mul_le_mul_of_nonneg_right c (exp_pos (-(v^2))).le
  have l := mul_le_mul_of_nonneg_left b (sub_nonneg.mpr u)
  apply (decrease h).trans
  simp only [div_eq_mul_inv] at a ⊢ d
  linarith

end Slack
end Branching.Program.Paper.ClockProof
