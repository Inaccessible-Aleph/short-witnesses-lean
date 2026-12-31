import RelativeCost

/-! A tangent bound for one literal and the cost of shifting its likelihood. -/

noncomputable section
namespace Branching.Program.Protection
open Real Ordered Finset

/-- Excess over the endpoint entropy, measured in natural units. -/
def bump (z v : ℝ) : ℝ := v * (exp (z*v)-1)

/-- The excess factor is nonnegative for nonnegative arguments. -/
theorem bump_nn {z v : ℝ} (hz : 0 ≤ z) (hv : 0 ≤ v) : 0 ≤ bump z v :=
  mul_nonneg hv (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity)))

/-- The tilted tail is bounded by twice the complementary mass. -/
theorem cap {v t : ℝ} (hv : 0 ≤ v) (ht : 1/2 ≤ t) :
    v * exp (-(v*t)) ≤ 2*(1-exp (-(v*t))) := by
  rw [exp_neg,← div_eq_mul_inv]
  have h := add_one_le_exp (v*t)
  field_simp
  linarith [mul_le_mul_of_nonneg_left ht hv]

variable {z v q u a A : ℝ}

set_option maxHeartbeats 1200000 in
/-- A logarithmic tangent bounds the price of one literal in natural units. -/
theorem price (hq : 0 < q) (qu : q < 1) (ha : 1/2 ≤ a) (hu : a < 1)
    (ev : v = -log (1-q)) :
    cost a q * log 2 ≤ -log q + v * exp (-(v*a)) / (1-exp (-(v*a))) := by
  have vp : 0 < v := by rw [ev]; exact neg_pos.mpr (log_neg (by linarith) (by linarith))
  have ap : 0 < a := by linarith
  have r : 0 < 1-exp (-(v*a)) := sub_pos.mpr (exp_lt_one_iff.mpr (by nlinarith))
  have x : (1-q)^a = exp (-(v*a)) := by
    rw [rpow_def_of_pos (by linarith : 0 < 1-q),ev,neg_mul,neg_neg]
  have e : exp (-(v*a)) * exp (-(v*(1-a))) = 1-q := by
    rw [← exp_add,show -(v*a) + -(v*(1-a)) = -v by ring,ev,neg_neg,
      exp_log (by linarith : 0 < 1-q)]
  have l := log_le_sub_one_of_pos (div_pos hq r)
  rw [log_div hq.ne' r.ne'] at l
  have d : log q - log (1-exp (-(v*a))) ≤
      (1-a) * (v * exp (-(v*a)) / (1-exp (-(v*a)))) := by
    apply l.trans
    field_simp
    linarith only [e, mul_le_mul_of_nonneg_left (add_one_le_exp (-(v*(1-a))))
      (exp_pos (-(v*a))).le]
  have two : 0 < log 2 := log_pos (by norm_num)
  rw [cost,x,div_mul_eq_mul_div,div_le_iff₀ (by linarith : 0 < 1-a)]
  unfold logb
  rw [sub_mul,mul_assoc,div_mul_cancel₀ _ two.ne',div_mul_cancel₀ _ two.ne']
  linarith only [d]

set_option maxHeartbeats 1200000 in
/-- Both the light charge and the rare-event charge follow from the same slope. -/
theorem charge {p h : ℝ} (hq : 0 < q) (qu : q < 1) (ha : 1/2 ≤ a) (hu : a < 1)
    (hp : 0 ≤ p) (hh : 0 ≤ h) (un : 0 ≤ u) (uq : u ≤ q)
    (hit : p ≤ h*q + u) (A : ℝ) :
    p * cost a q ≤ h * ((1+2*(1-a))*binary q +
        (2/log 2)*((1-q)*bump (1-a) (-log (1-q)))) +
        (1/log 2)*(exp (-A)+(A+2)*u) := by
  let v := -log (1-q)
  let e := exp (-(v*a))
  let b := -log q + v*e/(1-e)
  have two : 0 < log 2 := log_pos (by norm_num)
  have vp : 0 < v := neg_pos.mpr (log_neg (by linarith) (by linarith))
  have ap : 0 < a := by linarith
  have el : 0 < 1-e := sub_pos.mpr (exp_lt_one_iff.mpr (by nlinarith))
  have ep : 0 < e := exp_pos _
  have ql : log q ≤ 0 := log_nonpos hq.le qu.le
  have bn : 0 ≤ b := add_nonneg (neg_nonneg.mpr ql) (by positivity)
  have vq : exp (-v) = 1-q := by rw [show -v = log (1-q) by unfold v; ring,
    exp_log (by linarith : 0 < 1-q)]
  have eq : (1-q) * exp ((1-a)*v) = e := by
    rw [← vq,← exp_add]; unfold e; congr 1; ring
  have r := Relative.ratio v ap hu.le
  rw [vq,neg_mul] at r
  have k : a*q ≤ 1-e := by unfold e; linarith only [r]
  have g : q*(v*e/(1-e)) ≤ (1+2*(1-a)) * (1-q) * v +
      2*((1-q)*bump (1-a) v) := by
    have ge : 0 ≤ 1-a := by linarith
    have h1 : q*(v*e/(1-e)) ≤ v*e/a := by
      field_simp
      linarith only [k]
    have id : v*e = (1-q)*v+(1-q)*bump (1-a) v := by
      unfold bump
      linarith only [congrArg (v*·) eq]
    have ab : 1 ≤ (1+2*(1-a))*a := by nlinarith
    have up : 0 ≤ 1-q := by linarith
    apply h1.trans
    rw [div_le_iff₀ ap,id]
    linarith only [mul_le_mul_of_nonneg_right ab (show 0 ≤ (1-q)*v by positivity),
      mul_le_mul_of_nonneg_right ha (mul_nonneg up (bump_nn ge vp.le))]
  have x : q*b ≤ ((1+2*(1-a))*binary q +
      (2/log 2)*((1-q)*bump (1-a) v))*log 2 := by
    have z : binary q*log 2 = -q*log q + (1-q)*v := by
      unfold binary logb v; field_simp; ring
    rw [add_mul,mul_assoc _ (binary q),z, mul_right_comm (2/log 2),div_mul_cancel₀ _ two.ne']
    unfold b
    linarith only [g,mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ (1-a)*q by apply mul_nonneg <;> linarith) ql]
  have y : u*b ≤ exp (-A)+(A+2)*u := by
    have w : v*e/(1-e) ≤ 2 := (div_le_iff₀ el).mpr (cap vp.le ha)
    have d := log_le_sub_one_of_pos (div_pos (exp_pos (-A)) hq)
    rw [log_div (exp_pos _).ne' hq.ne',log_exp] at d
    have l : -log q ≤ exp (-A)/q + A := by linarith
    have m := mul_le_mul_of_nonneg_right uq (div_pos (exp_pos (-A)) hq).le
    rw [mul_div_cancel₀ _ hq.ne'] at m
    unfold b
    linarith only [m,mul_le_mul_of_nonneg_left l un,mul_le_mul_of_nonneg_left w un]
  apply (mul_le_mul_iff_left₀ two).mp
  rw [mul_assoc,add_mul,mul_assoc h,mul_right_comm (1/log 2),div_mul_cancel₀ _ two.ne',one_mul]
  have c : cost a q * log 2 ≤ b := price hq qu ha hu rfl
  exact (mul_le_mul_of_nonneg_left c hp).trans ((mul_le_mul_of_nonneg_right hit bn).trans
    (by rw [add_mul,mul_assoc]; exact add_le_add (mul_le_mul_of_nonneg_left x hh) y))

end Branching.Program.Protection
end

/-! Propagate the surplus to a neighboring likelihood level. -/
noncomputable section
namespace Branching.Program.Protection
open Real Finset

/-- Natural information of a symbol with unnormalized masses x and y. -/
def loss (x y : ℝ) := -log (x/(x+y))

/-- Contribution of the first mass to the entropy in natural units. -/
def info (x y : ℝ) := x * loss x y

/-- Contribution of the first mass to the surplus. -/
def extra (z x y : ℝ) := x * bump z (loss x y)

variable {z L d x y v u : ℝ}

/-- A symbol has nonnegative information. -/
theorem loss_nn (px : 0 < x) (py : 0 < y) : 0 ≤ loss x y :=
  neg_nonneg.mpr (log_nonpos (by positivity)
    ((div_le_one (by positivity : 0 < x+y)).mpr (by linarith)))

/-- A positive mass contributes nonnegative entropy. -/
theorem info_nn (px : 0 < x) (py : 0 < y) : 0 ≤ info x y :=
  mul_nonneg px.le (loss_nn px py)

/-- The surplus is nonnegative for a nonnegative tilt. -/
theorem extra_nn (hz : 0 ≤ z) (px : 0 < x) (py : 0 < y) : 0 ≤ extra z x y :=
  mul_nonneg px.le (bump_nn hz (loss_nn px py))

set_option maxHeartbeats 1000000 in
/-- Twice the opposite mass pays for the terminal surplus. -/
theorem extra_cap (zp : 0 ≤ z) (hz : z ≤ 1/2) (px : 0 < x) (py : 0 < y) : extra z x y ≤ 2*y := by
  let t := loss x y
  have b : 0 ≤ t := loss_nn px py
  have e : exp t = (x+y)/x := by
    unfold t loss
    rw [exp_neg,exp_log (by positivity),inv_div]
  have r : t * exp (z*t) ≤ 2*(exp t - 1) := by
    have l := cap b (show 1/2 ≤ 1-z by linarith)
    have h := mul_le_mul_of_nonneg_left l (exp_pos t).le
    rw [mul_left_comm,← exp_add,show t+ -(t*(1-z))=z*t by ring] at h
    rw [mul_left_comm (exp t) 2, mul_sub, mul_one, ← exp_add,show t+ -(t*(1-z))=z*t by ring] at h
    have w := Real.one_le_exp_iff.mpr (by positivity : 0 ≤ z*t)
    linarith only [h,show 1 ≤ exp (z*t) from w]
  rw [e] at r
  unfold extra bump
  change x*(t*(exp (z*t)-1)) ≤ _
  field_simp at r
  rw [mul_comm t z] at r
  linarith only [r,mul_nonneg px.le b]

/-- Step size, tolerance and tilt for neighboring likelihood levels. -/
structure Ladder (d L z : ℝ) : Prop where
  dp : 0 < d
  large : 1024 ≤ L
  small : d ≤ 1/16
  zp : 0 < z
  fit : z*L ≤ d

namespace Ladder
variable (c : Ladder d L z)
include c

/-- The tilt is at most the tolerance. -/
theorem zl : z ≤ d := by
  have := c.zp
  nlinarith [c.large,c.fit]

set_option maxHeartbeats 1000000 in
/-- A shift of at most one level costs a small linear term and a scaled surplus. -/
theorem shift (hv : 0 ≤ v) (hu : 0 ≤ u) (diff : v ≤ u+L) :
    bump z v ≤ 4*d*v + 8*bump z u := by
  have h := c.fit
  have l := c.large
  have p := c.zp
  have t := c.small
  have r := c.dp
  by_cases b : v ≤ 2*L
  · have e := exp_bound_div_one_sub_of_interval (by positivity : 0 ≤ z*v) (by nlinarith)
    have w : exp (z*v) ≤ 1+4*d := by
      apply e.trans
      rw [div_le_iff₀ (by nlinarith : 0 < 1-z*v)]
      have m : z*v ≤ 2*d := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left m r.le]
    have k : bump z v ≤ 4*d*v := by unfold bump; nlinarith
    linarith [bump_nn p.le hu]
  · have a : exp (z*L) ≤ 2 := by
      apply (exp_bound_div_one_sub_of_interval (by nlinarith : 0 ≤ z*L) (by linarith)).trans
      rw [div_le_iff₀ (by linarith : 0 < 1-z*L)]
      linarith
    have e : exp (z*v) ≤ exp (z*u)*exp (z*L) := by
      rw [← exp_add,exp_le_exp]; nlinarith
    have f : exp (z*L) ≤ exp (z*u) := by rw [exp_le_exp]; nlinarith
    have m : 0 ≤ exp (z*u)-1 := sub_nonneg.mpr (one_le_exp_iff.mpr (by positivity))
    have n : exp (z*v)-1 ≤ 3*(exp (z*u)-1) := by
      nlinarith [mul_le_mul_of_nonneg_left a m]
    have k : bump z v ≤ 8*bump z u := by
      unfold bump
      nlinarith [mul_le_mul_of_nonneg_left n hv,
        mul_le_mul_of_nonneg_right (show v ≤ 2*u by linarith) m,mul_nonneg hu m]
    exact k.trans (le_add_of_nonneg_left (by positivity))

set_option maxHeartbeats 1000000 in
/-- A neighboring report with enough mass absorbs the surplus geometrically. -/
theorem move (px : 0 < x) (py : 0 < y) {a b : ℝ} (pa : 0 < a) (pb : 0 < b)
    (big : 32*x ≤ a) (ratio : a*y ≤ exp L*(b*x)) :
    extra z x y ≤ 4*d*info x y + extra z a b / 4 := by
  have v : loss x y ≤ loss a b+L := by
    rw [loss,loss,← log_inv,← log_inv,inv_div,inv_div,log_le_iff_le_exp (by positivity),
        exp_add,exp_log (by positivity)]
    have m := one_le_exp_iff.mpr (by linarith [c.large] : 0 ≤ L)
    field_simp
    nlinarith only [ratio,mul_le_mul_of_nonneg_left m (by positivity : 0 ≤ a*x)]
  have h := c.shift (loss_nn px py) (loss_nn pa pb) v
  unfold extra info
  linarith only [mul_le_mul_of_nonneg_left h px.le,
    mul_le_mul_of_nonneg_right big (bump_nn c.zp.le (loss_nn pa pb))]

end Ladder
end Branching.Program.Protection
end
