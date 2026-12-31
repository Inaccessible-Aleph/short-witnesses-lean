import EntropyTangent

/-! A relative estimate at the endpoint of the ordered certificate cost. -/
noncomputable section
namespace Branching.Program.Ordered.Relative
open Real Set
set_option maxHeartbeats 900000

private def slopeAt (u t : ℝ) := -(u^t * log u)/(1-u^t)

variable {u t a : ℝ}

private theorem derPow (hu : 0 < u) (t : ℝ) :
    HasDerivAt (fun z : ℝ ↦ u^z) (u^t * log u) t := by
  simp only [Real.rpow_def_of_pos hu]
  simpa using! ((hasDerivAt_id' t).const_mul (log u)).exp

private theorem derLog (hu : 0 < u) (hu' : u < 1) (ht : 0 < t) :
    HasDerivAt (fun z : ℝ ↦ log (1-u^z)) (slopeAt u t) t :=
  ((derPow hu t).const_sub 1).log (sub_pos.mpr (rpow_lt_one hu.le hu' ht)).ne'


theorem ratio (v : ℝ) (ht : 0 < t) (le : t ≤ 1) :
    t * (1-exp (-v)) ≤ 1-exp (-v*t) := by
  have e : exp (-v*t)*(v*t+1) ≤ 1 := by
    have m := mul_le_mul_of_nonneg_left (add_one_le_exp (v*t)) (exp_pos (-v*t)).le
    rwa [← exp_add,show -v*t+v*t=0 by ring,exp_zero] at m
  have f := mul_le_mul_of_nonneg_left (add_one_le_exp (-v+v*t)) (exp_pos (-v*t)).le
  rw [← exp_add,show -v*t+(-v+v*t) = -v by ring] at f
  linarith [mul_le_mul_of_nonneg_left f ht.le,
    mul_le_mul_of_nonneg_left e (sub_nonneg.mpr le)]

theorem control (hu : 0 < u) (h1 : u < 1) {A ε : ℝ} (large : 1 ≤ A)
    (ep : 0 < ε) (el : ε ≤ 1) (ht : 1/2 ≤ t) (tt : t ≤ 1)
    (fit : 32*A*(1-t) ≤ ε) :
    (1-u)*slopeAt u t ≤ (1+ε)*(-(u*log u)) + 8*exp (-A) := by
  let v := -log u
  have pv : 0 < v := neg_pos.mpr (log_neg hu h1)
  have pt : 0 < t := by linarith
  have et : exp (-v*t) = u^t := by rw [rpow_def_of_pos hu]; simp [v]
  have ev : exp (-v) = u := by simp [v,exp_log hu]
  have p : 0 < 1-u^t := sub_pos.mpr (rpow_lt_one hu.le h1 pt)
  have r := ratio v pt tt
  rw [et,ev] at r
  have b : (1-u)*slopeAt u t ≤ (u^t*v)/t := by
    rw [slopeAt,← mul_div_assoc,div_le_div_iff₀ p pt]
    change _ ≤ u^t * -log u * _
    linarith only [mul_le_mul_of_nonneg_right r (show 0 ≤ u^t * -log u from
      mul_nonneg (rpow_nonneg hu.le _) pv.le)]
  apply b.trans
  rw [div_le_iff₀ pt,← et,show -(u*log u) = u*v by unfold v; ring]
  by_cases small : v ≤ 4*A
  · have m : 8*(v*(1-t)) ≤ ε := by nlinarith
    have g : 32*(1-t) ≤ ε := by nlinarith
    have h : exp (v*(1-t)) ≤ (1+ε)*t := by
      let x := v*(1-t)
      have a : 0 ≤ x := mul_nonneg pv.le (sub_nonneg.mpr tt)
      have c : x ≤ 1/2 := by unfold x; linarith
      have j := add_one_le_exp (-x)
      rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _)] at j
      have k : exp x ≤ 1+2*x := by
        apply le_of_mul_le_mul_left _ (show 0 < 1-x by linarith)
        nlinarith
      nlinarith [show 8*x ≤ ε from m]
    have k := mul_le_mul_of_nonneg_left h (mul_nonneg hu.le pv.le)
    rw [mul_right_comm u v,← ev,← exp_add,show -v+v*(1-t)=-v*t by ring,ev] at k
    linarith only [k,mul_nonneg (exp_pos (-A)).le pt.le]
  · have h := add_one_le_exp (v/4)
    have m := mul_le_mul_of_nonneg_left (show v ≤ 4*exp (v/4) by linarith)
      (exp_pos (-v*t)).le
    rw [← mul_assoc,mul_comm _ (4:ℝ),mul_assoc,← exp_add] at m
    have f : exp (-v*t+v/4) ≤ exp (-A) := exp_le_exp.mpr (by nlinarith)
    linarith only [m,f,mul_le_mul_of_nonneg_left ht (exp_pos (-A)).le,
      show 0 ≤ (1+ε)*(u*v)*t by positivity]

theorem relative_cost {A ε : ℝ} (large : 1 ≤ A)
    (ep : 0 < ε) (el : ε ≤ 1) (ha : 1/2 ≤ a) (ha' : a < 1)
    (fit : 32*A*(1-a) ≤ ε) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) :
    q*cost a q ≤ (1+ε)*binary q + 8/log 2*exp (-A) := by
  have l := Real.log_pos (by norm_num : (1:ℝ)<2)
  have p : 0 < a := by linarith
  rcases hq.eq_or_lt with h|h
  · subst q
    simp [binary]
    positivity
  rcases hq'.eq_or_lt with v|v
  · subst q
    simp [binary,cost,zero_rpow p.ne']
    positivity
  let u := 1-q
  have hp : 0 < u := sub_pos.mpr v
  have hu : u < 1 := by unfold u; linarith
  have d (x : ℝ) (hx : x ∈ Icc a 1) := derLog hp hu (show 0 < x by linarith [hx.1])
  obtain ⟨t,ht,m⟩ := exists_hasDerivAt_eq_slope (fun z : ℝ ↦ log (1-u^z)) (slopeAt u)
    ha' (fun y hy ↦ (d y hy).continuousAt.continuousWithinAt)
    (fun y hy ↦ d y (Ioo_subset_Icc_self hy))
  have sub : 1-u = q := by unfold u; ring
  rw [Real.rpow_one,sub] at m
  have z := control hp hu large ep el (ha.trans ht.1.le) ht.2.le
    (by nlinarith [ht.1])
  rw [sub,m] at z
  have f : q*log q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h.le (log_nonpos h.le hq')
  unfold cost binary logb
  unfold u at z
  have r := sub_pos.mpr ha'
  rw [← mul_div_assoc,div_le_iff₀ r] at z
  field_simp
  linarith only [z,
    mul_nonpos_of_nonpos_of_nonneg f (mul_nonneg ep.le r.le)]
end Branching.Program.Ordered.Relative
end
