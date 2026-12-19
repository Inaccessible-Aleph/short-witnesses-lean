import PaperEntropy

/-! # Uniform control of the endpoint in the certificate cost formula -/

noncomputable section
namespace Branching.Program.Paper.Ordered
open Real Set

def binary (q : ℝ) := -q*logb 2 q - (1-q)*logb 2 (1-q)

private def slopeAt (u t : ℝ) := -(u^t * log u)/(1-u^t)
private def rateAt (u t : ℝ) := -(u^t * (log u)^2)/(1-u^t)^2

variable {u t a : ℝ}

private theorem derPow (hu : 0 < u) (t : ℝ) :
    HasDerivAt (fun z : ℝ ↦ u^z) (u^t * log u) t := by
  simp only [Real.rpow_def_of_pos hu]
  simpa using! ((hasDerivAt_id' t).const_mul (log u)).exp

private theorem derLog (hu : 0 < u) (hu' : u < 1) (ht : 0 < t) :
    HasDerivAt (fun z : ℝ ↦ log (1-u^z)) (slopeAt u t) t :=
  ((derPow hu t).const_sub 1).log (sub_pos.mpr (rpow_lt_one hu.le hu' ht)).ne'

private theorem derSlope (hu : 0 < u) (hu' : u < 1) (ht : 0 < t) :
    HasDerivAt (slopeAt u) (rateAt u t) t := by
  have z := (((derPow hu t).mul_const (log u)).neg).div ((derPow hu t).const_sub 1)
    (sub_pos.mpr (rpow_lt_one hu.le hu' ht)).ne'
  convert z using 1
  · rfl
  · simp only [rateAt,Pi.neg_apply]
    ring

/-- The logarithmic singularities are controlled uniformly even near the endpoints. -/
private theorem rate_bound (hu : 0 < u) (hu' : u < 1) (ht : 1/2 ≤ t) :
    |rateAt u t| ≤ 16 := by
  let z := u^t
  have hz : 0 < z := Real.rpow_pos_of_pos hu _
  have hz' : z < 1 := rpow_lt_one hu.le hu' (by linarith)
  have r := Real.sqrt_pos_of_pos hz
  have w := Real.log_le_sub_one_of_pos (inv_pos.mpr r)
  rw [Real.log_inv,Real.log_sqrt hz.le] at w
  have m := mul_le_mul_of_nonneg_right w r.le
  rw [sub_mul,inv_mul_cancel₀ r.ne'] at m
  have b : z ≤ √z := by nlinarith [Real.sq_sqrt hz.le]
  have h : √z * (-log z) ≤ 2*(1-z) := by linarith
  have n : 0 ≤ √z * (-log u) :=
    mul_nonneg r.le (neg_nonneg.mpr (log_nonpos hu.le hu'.le))
  have j : 1/2 * (√z * (-log u)) ≤ √z * (-log z) := by
    rw [show log z = t*log u from Real.log_rpow hu t]
    exact (mul_le_mul_of_nonneg_right ht n).trans (le_of_eq (by ring))
  have e := pow_le_pow_left₀ n (show √z * (-log u) ≤ 4*(1-z) by linarith) 2
  rw [mul_pow,Real.sq_sqrt hz.le,neg_sq,mul_pow] at e
  have pp : 0 < 1-z := by linarith
  change |-(z*(log u)^2)/(1-z)^2| ≤ 16
  rw [abs_div,abs_neg,abs_of_nonneg (by positivity : 0 ≤ z*(log u)^2),
    abs_of_nonneg (sq_nonneg _),div_le_iff₀ (by positivity)]
  linarith

private theorem slope_error (hu : 0 < u) (hu' : u < 1) (ht : 1/2 ≤ t) (ht' : t < 1) :
    |slopeAt u t - slopeAt u 1| ≤ 16*(1-t) := by
  have d (x : ℝ) (hx : x ∈ Icc t 1) := derSlope hu hu' (show 0 < x by linarith [hx.1])
  obtain ⟨x,hx,h⟩ := exists_hasDerivAt_eq_slope (slopeAt u) (rateAt u) ht'
    (fun y hy ↦ (d y hy).continuousAt.continuousWithinAt)
    (fun y hy ↦ d y (Ioo_subset_Icc_self hy))
  have z := rate_bound hu hu' (ht.trans hx.1.le)
  rw [h,abs_div,abs_of_pos (sub_pos.mpr ht'),div_le_iff₀ (sub_pos.mpr ht'),abs_sub_comm] at z
  exact z

/-- A uniform O(1-a) modulus in bits. At zero and one the extension is zero. -/
theorem uniform_cost (ha : 1/2 ≤ a) (ha' : a < 1) {q : ℝ}
    (hq : 0 ≤ q) (hq' : q ≤ 1) :
    |q*cost a q - binary q| ≤ (16 / log 2)*(1-a) := by
  have l := Real.log_pos (by norm_num : (1:ℝ)<2)
  have r := sub_pos.mpr ha'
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
  have z := slope_error hp hu (ha.trans ht.1.le) ht.2
  have id : q*cost a q - binary q = q * (slopeAt u t - slopeAt u 1)/log 2 := by
    rw [m,show slopeAt u 1 = -(u*log u)/q by rw [slopeAt,Real.rpow_one,sub]]
    unfold u cost binary logb
    field_simp
    ring
  rw [id,abs_div,abs_mul,abs_of_pos h,abs_of_pos l,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ l.le
  exact (mul_le_of_le_one_left (abs_nonneg _) hq').trans
    (z.trans (mul_le_mul_of_nonneg_left (by linarith [ht.1]) (by norm_num)))

end Branching.Program.Paper.Ordered
