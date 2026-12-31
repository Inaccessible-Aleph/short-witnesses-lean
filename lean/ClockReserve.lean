import RationalClock

/-! Budget for one step at a supporting density. -/
noncomputable section
namespace Branching.Program.ClockEntropy.Ramp
open Real
set_option maxHeartbeats 1600000
variable {v U A s h r ε lam : ℝ}

theorem capacity (hv : 65536 ≤ v) (hi : v ≤ U) (eq : ε = tol v U)
    (cost : A = v^4+v^2) :
    1 ≤ A ∧ A ≤ (1+ε)*v^4 ∧
    (2*(1/log 2))*((2+A)*exp (-A)) + 2*((8/log 2)*exp (-A)) ≤ ε^2*exp (-(v^4)) ∧
    256*v^4 ≤ ε^3*(2^40*U^4) := by
  subst ε A
  have p : 0 < v := by linarith
  have q := p.trans_le hi
  obtain ⟨ep,_,e,l,_⟩ := step_bounds hv hi
  have ge : 4096 ≤ v^2 := by nlinarith
  have m : 1 ≤ tol v U*v^2 := by
    linarith [mul_le_mul_of_nonneg_right e p.le]
  refine ⟨by nlinarith,?_,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right m (_root_.sq_nonneg v)]
  · have b := Slack.heavy ge
    rw [← pow_mul,show 2*2=4 by decide] at b
    have z : 20 ≤ (tol v U)^2*v^4 := by
      have h : 5 ≤ tol v U*v^2 := by linarith [mul_le_mul_of_nonneg_right e p.le]
      linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5) h 2]
    have pp : 0 < 1/log 2 := by have := Strong.half_two; exact one_div_pos.mpr (by linarith)
    have k : 0 ≤ 1/log 2 * (v^4+v^2)*exp (-(v^4+v^2)) := by positivity
    have t : 20*(exp (-(v^4))/v^4) ≤ tol v U ^ 2 * exp (-(v^4)) := by
      rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right z (exp_pos (-(v^4))).le]
    rw [show (8:ℝ)/log 2 = 8*(1/log 2) by ring]
    linarith only [b,k,t,show 0 ≤ 1/log 2 * exp (-(v^4+v^2)) by positivity]
  · have a := (div_le_iff₀ q).mp l
    have b := pow_le_pow_left₀ p.le a 3
    have g := mul_le_mul b hi p.le (by positivity)
    linarith only [g,show 0 ≤ v^3*v by positivity]

theorem coefficient (hv : 65536 ≤ v) (hi : v ≤ U) (eq : ε = tol v U)
    (hs : 0 < s) (_hh : 0 ≤ h) (hr : 0 ≤ r)
    (cost : s*r = v^4+v^2) (dur : h*(2*v^4) ≤ s*((1-10*ε)*ε)) :
    let c := 2*(h*r)*(1+ε)
    let a := 1-ε/(32*(s*r))
    1/2 ≤ a ∧ a < 1 ∧ 32*(s*r)*(1-a) ≤ ε ∧
    c ≤ ε-5*ε^2 ∧ (c+a/(1-a))*(1/(2^40*U^4)) ≤ ε^2 := by
  intro c a
  obtain ⟨large,b,_,pay⟩ := capacity hv hi eq cost
  have p : 0 < v := by linarith
  have q := p.trans_le hi
  obtain ⟨ep,el,_⟩ := step_bounds hv hi
  rw [← eq] at ep el
  have r0 : 0 < s*r := by linarith
  have rpos : 0 < r := by by_contra! bad; nlinarith
  have z : 0 < ε/(32*(s*r)) := by positivity
  have ea : 1-a = ε/(32*(s*r)) := by unfold a; ring
  have l : 1/2 ≤ a := by
    have m : ε/(32*(s*r)) ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith
  have m : a < 1 := by linarith
  have t : 32*(s*r)*(1-a) = ε := by rw [ea]; field_simp
  have b₁ : 2*(h*r) ≤ (1-10*ε)*ε*(1+ε) := by
    apply le_of_mul_le_mul_right _ (show 0 < v^4 by positivity)
    linarith only [mul_le_mul_of_nonneg_right dur hr,
      mul_le_mul_of_nonneg_left b (show 0 ≤ (1-10*ε)*ε from mul_nonneg (by linarith) ep.le)]
  have b₂ : c ≤ ε-5*ε^2 := by
    unfold c
    linarith only [mul_le_mul_of_nonneg_right b₁ (by positivity : 0 ≤ 1+ε),
      pow_nonneg ep.le 2,pow_nonneg ep.le 3,pow_nonneg ep.le 4]
  refine ⟨l,m,t.le,b₂,?_⟩
  have u : c + a/(1-a) ≤ 32*(s*r)/ε := by
    have id : 32*(s*r)/ε = 1/(1-a) := by rw [ea]; field_simp
    rw [id,← le_sub_iff_add_le,← sub_div,div_self (by linarith : 1-a ≠ 0)]
    nlinarith
  apply le_trans (mul_le_mul_of_nonneg_right u (by positivity))
  rw [div_mul_div_comm,div_le_iff₀ (by positivity)]
  linarith only [pay,b,mul_le_mul_of_nonneg_right el (pow_nonneg p.le 4),
    pow_nonneg p.le 4]

theorem retain {c g L F G T E : ℝ}
    (ep : 0 < ε) (el : ε ≤ 1/64) (cb : c ≤ ε-5*ε^2)
    (gp : 0 ≤ g) (gb : g*lam ≤ ε^2) (excess : G ≤ lam*F)
    (p : 0 < L) (q : L ≤ 1) (old : exp (-(v^4)) ≤ L*F)
    (loss : E ≤ ε^2*exp (-(v^4))) (live : (1-c)*F - g*G - E ≤ T) :
    exp (-(v^4+ε)) ≤ L*T := by
  have h : exp (-ε) ≤ 1-ε+ε^2 := by
    have d := add_one_le_exp ε
    rw [exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
    have t : 0 ≤ 1-ε+ε^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left d t,pow_nonneg ep.le 3]
  have e : (1-ε+4*ε^2)*F - E ≤ T := by
    have y : 0 ≤ F := nonneg_of_mul_nonneg_right ((exp_pos _).le.trans old) p
    linarith only [live,mul_le_mul_of_nonneg_left excess gp,
      mul_le_mul_of_nonneg_right cb y,mul_le_mul_of_nonneg_right gb y]
  have r := mul_le_mul_of_nonneg_left old (show 0 ≤ 1-ε+4*ε^2 by nlinarith)
  rw [neg_add,exp_add]
  linarith only [r,mul_le_mul_of_nonneg_left h (exp_pos (-(v^4))).le,
    mul_le_mul_of_nonneg_left e p.le,mul_le_mul_of_nonneg_left loss p.le,
    mul_le_mul_of_nonneg_right q (show 0 ≤ ε^2*exp (-(v^4)) by positivity),
    show 0 ≤ ε^2*exp (-(v^4)) by positivity]

end Branching.Program.ClockEntropy.Ramp
end
