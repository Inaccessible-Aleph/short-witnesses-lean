import VariableClockGrid

/-! A rational change of clock. The two terms of the step size
    pay for the initial and terminal ends of the time interval. -/
noncomputable section
namespace Branching.Program.ClockEntropy.Ramp
open Real
set_option maxHeartbeats 1400000

variable {v U K : ℝ}

def tol (v U : ℝ) := (1/v + v/U)/128
def jump (v U : ℝ) := tol v U / (4*v^4)
def step (v U : ℝ) := v*(1+jump v U)
def height (v U : ℝ) := (v+1)/(1+v/U)
def time (K v U : ℝ) := (height v U)^2 / (2^40*K)

theorem step_bounds (hv : 65536 ≤ v) (hi : v ≤ U) :
    0 < tol v U ∧ tol v U ≤ 1/64 ∧ 1/128 ≤ tol v U*v ∧
    v/U ≤ 128*tol v U ∧ 0 < jump v U ∧ jump v U ≤ tol v U ∧
    v + 1/(512*U^4) ≤ step v U ∧ step v U ≤ 2*U ∧
    v^4 + tol v U ≤ (step v U)^4 := by
  have p : 0 < v := by linarith
  have q := p.trans_le hi
  have a : 1/v ≤ 1 := (div_le_iff₀ p).mpr (by linarith)
  have b : v/U ≤ 1 := (div_le_iff₀ q).mpr (by linarith)
  have c : 0 < tol v U := by unfold tol; positivity
  have d : tol v U ≤ 1/64 := by unfold tol; linarith
  have e : 1/128 ≤ tol v U*v := by
    unfold tol
    have y := div_mul_cancel₀ (1:ℝ) p.ne'
    linarith [show 0 ≤ v/U*v by positivity]
  have j : 0 < jump v U := by unfold jump; positivity
  have l : jump v U ≤ tol v U := by
    rw [jump,div_le_iff₀ (by positivity)]
    nlinarith [one_le_pow₀ (by linarith : 1 ≤ v) (n:=4)]
  have f : jump v U * (4*v^4) = tol v U := div_mul_cancel₀ _ (by positivity)
  refine ⟨c,d,e,by unfold tol; linarith [show 0 < 1/v by positivity],j,l,?_,?_,?_⟩
  · rw [step,mul_add,mul_one,add_le_add_iff_left,div_le_iff₀ (by positivity)]
    linarith only [e,congrArg (v*·) f,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.le hi 4)
        (show 0 ≤ v*jump v U by positivity)]
  · unfold step
    nlinarith
  · have y := one_add_mul_le_pow (show -2 ≤ jump v U by linarith) 4
    norm_num at y
    rw [step,mul_pow]
    linarith only [f,mul_le_mul_of_nonneg_left y (pow_nonneg p.le 4)]

theorem height_step (hv : 65536 ≤ v) (hi : v ≤ U) :
    height v U ≤ height (step v U) U ∧
    height (step v U) U ≤ height v U*(1+(1-16*tol v U)*jump v U) := by
  obtain ⟨ep,el,_,_,jp,_,_,_,_⟩ := step_bounds hv hi
  have p : 0 < v := by linarith
  have q := p.trans_le hi
  have x : 0 < step v U := by unfold step; positivity
  have a : 1/v ≤ 1 := (div_le_iff₀ p).mpr (by linarith)
  have b : v/U ≤ 1 := (div_le_iff₀ q).mpr (by linarith)
  have pos : 0 ≤ 1-16*tol v U := by linarith
  have ratio : 1 ≤ (1+1/v)*(1+v/U)*(1-16*tol v U) := by
    have h : 1+128*tol v U ≤ (1+1/v)*(1+v/U) := by
      unfold tol
      linarith [show 0 ≤ 1/v*(v/U) by positivity]
    nlinarith only [mul_le_mul_of_nonneg_right h pos,ep,el]
  constructor
  · rw [height,height,div_le_div_iff₀ (by positivity) (by positivity)]
    unfold step
    field_simp
    linarith only [mul_nonneg (show 0 ≤ v*jump v U by positivity)
      (show 0 ≤ U-1 by linarith)]
  · have b : v ≤ (v+1)*(1+step v U/U)*(1-16*tol v U) := by
      have e := mul_le_mul_of_nonneg_left ratio p.le
      rw [← mul_assoc,← mul_assoc,show v*(1+1/v) = v+1 by field_simp,mul_one] at e
      exact e.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl
          (div_le_div_of_nonneg_right (by unfold step; nlinarith) q.le)) (by positivity)) pos)
    rw [height,height,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
    have e : step v U / U = v/U + v/U * jump v U := by unfold step; ring
    have f := mul_le_mul_of_nonneg_right b jp.le
    rw [e] at f ⊢
    rw [step]
    linarith only [f,show 0 ≤ v/U*jump v U by positivity]

theorem tick (hk : 0 < K) (hv : 65536 ≤ v) (hi : v ≤ U) :
    0 < time K v U ∧ time K v U ≤ time K (step v U) U ∧
    (time K (step v U) U - time K v U)*(2*v^4) ≤
      time K v U*((1-10*tol v U)*tol v U) := by
  have p : 0 < v := by linarith
  have q := p.trans_le hi
  obtain ⟨ep,el,_,_,jp,jl,_,_,_⟩ := step_bounds hv hi
  obtain ⟨i,j⟩ := height_step hv hi
  have b : 0 < height v U := by unfold height; positivity
  have t : 0 < time K v U := by unfold time; positivity
  have h : time K (step v U) U ≤ time K v U*(1+(1-16*tol v U)*jump v U)^2 := by
    rw [time,time,div_mul_eq_mul_div,← mul_pow]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (b.le.trans i) j 2) (by positivity)
  refine ⟨t,div_le_div_of_nonneg_right (pow_le_pow_left₀ b.le i 2) (by positivity),?_⟩
  have m : 0 ≤ (1-16*tol v U)*jump v U := mul_nonneg (by linarith) jp.le
  have n : (1-16*tol v U)*jump v U ≤ jump v U := by nlinarith
  have r : (1+(1-16*tol v U)*jump v U)^2 ≤ 1+2*(1-10*tol v U)*jump v U := by
    linarith only [pow_le_pow_left₀ m n 2,mul_le_mul_of_nonneg_right jl jp.le,
      mul_nonneg ep.le jp.le]
  have f : jump v U * (4*v^4) = tol v U := div_mul_cancel₀ _ (by positivity)
  have k := h.trans (mul_le_mul_of_nonneg_left r t.le)
  linarith only [mul_le_mul_of_nonneg_right k (pow_nonneg p.le 4),
    congrArg (time K v U * (1-10*tol v U) * ·) f]

end Branching.Program.ClockEntropy.Ramp
end
