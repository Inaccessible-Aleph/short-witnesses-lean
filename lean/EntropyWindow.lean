import ProtectionReports

/-! A cubic loss bound and its increments over a single time doubling. -/

noncomputable section
namespace Branching.Program.Protection
open Real Finset

/-- Tolerance and initial loss sufficient for one doubling. -/
structure Window (d y : ℝ) : Prop where
  pos : 0 < d
  small : d ≤ 1/2^24
  base : 0 < y
  room : 2^20 ≤ d^4*y

namespace Window
variable {d y u w : ℝ} (a : Window d y)

/-- Last index used by the report channel in this interval. -/
def levels (d y : ℝ) : ℕ := ⌈32*d*y⌉₊

/-- Upper bound on the negative logarithm of supported entropy at relative time u. -/
def barrier (d y u : ℝ) := y*u^2*(1+4096*d*u)

/-- Principal term in half the increase of the loss bound during one step. -/
def slope (d y u w : ℝ) := y*w*u*(1+4096*d*u)
include a

/-- The chosen likelihood spacing and tilt satisfy the shift inequalities. -/
theorem ladder : Ladder d (1/d) (d^2) := by
  have t := a.pos
  exact ⟨t,by rw [le_div_iff₀ t]; linarith [a.small],by linarith [a.small],
    by positivity,by field_simp; exact le_rfl⟩

/-- The tolerance times the starting loss is at least one. -/
theorem wide : 1 ≤ d*y := by
  have := a.pos
  have e := pow_le_of_le_one (by positivity : 0 ≤ d) (by linarith [a.small]) (by decide : 4 ≠ 0)
  linarith only [a.room,mul_le_mul_of_nonneg_right e a.base.le]

/-- The starting loss is at least one. -/
theorem ylarge : 1 ≤ y := by
  linarith [a.wide,mul_le_mul_of_nonneg_right a.small a.base.le]

set_option maxHeartbeats 1200000 in
/-- Bound the logarithmic cost of moving to the reported density. -/
theorem scale : log (Z (1/d) (levels d y)) ≤ 1024*d*y := by
  have t := a.pos
  have p := a.base
  have el : 1 ≤ exp (1/d) := one_le_exp_iff.mpr (by positivity)
  have z (m) : Z (1/d) m ≤ 32^(m+1) := by
    have e (i) : S (1/d) i ≤ R i :=
      pow_le_pow_left₀ (by positivity) (div_le_self (by norm_num) el) _
    induction m with
    | zero => norm_num [Z,R,S]
    | succ m ih =>
      change (∑ i ∈ range (m+1+1), (R i + S (1/d) i)) ≤ _
      rw [sum_range_succ,pow_succ _ (m+1)]
      change Z (1/d) m + (R (m+1)+_) ≤ _
      have k := e (m+1)
      have j := rp (m+1)
      unfold R at k j ⊢
      linarith
  have e := log_le_log (Zpos _ _) (z (levels d y))
  rw [log_pow,Nat.cast_add,Nat.cast_one] at e
  have b : log 32 ≤ 5 := by
    rw [show (32:ℝ) = 2^5 by norm_num,log_pow]; norm_num
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have g : (levels d y:ℝ) < 32*d*y+1 := Nat.ceil_lt_add_one (by positivity)
  linarith only [e,g,a.wide,mul_le_mul_of_nonneg_left b
    (by positivity : 0 ≤ (levels d y:ℝ)+1)]

set_option maxHeartbeats 1200000 in
/-- The unfavorable mass at the last level is exponentially small. -/
theorem cutoff : S (1/d) (levels d y) ≤ exp (-(16*y)) := by
  have t := a.pos
  have q : 32 ≤ exp (1/d/2) := by
    linarith [a.ladder.large,add_one_le_exp (1/d/2)]
  have e : 32/exp (1/d) ≤ exp (-(1/d/2)) := by
    rw [div_le_iff₀ (exp_pos _),← exp_add,show -(1/d/2)+1/d=1/d/2 by ring]
    exact q
  apply le_trans (pow_le_pow_left₀ (by positivity) e (levels d y))
  rw [← exp_nat_mul,exp_le_exp]
  have c : 32*d*y ≤ (levels d y:ℝ) := Nat.le_ceil _
  field_simp
  linarith only [c]

set_option maxHeartbeats 1200000 in
/-- The absolute remainder fits into a quadratic fraction of the entropy target. -/
theorem tail_bound {x h : ℝ} (lo : y ≤ x) (hi : x ≤ 8*y) (hp : 0 ≤ h) (ht : h ≤ 1) :
    (1/log 2)*(16*h*S (1/d) (levels d y)+((1+d)*x+4)*exp (-((1+d)*x))) ≤
      d^2*exp (-x) := by
  have t := a.pos
  have b := a.base
  have j := a.ylarge
  have s := a.small
  have e : 256*y ≤ d^2*exp (d*y) := by
    have l : (d*y/2)^2 ≤ exp (d*y) := by
      have h0 : d*y/2 ≤ exp (d*y/2) := by linarith [add_one_le_exp (d*y/2)]
      have g := pow_le_pow_left₀ (by positivity : 0 ≤ d*y/2) h0 2
      rw [sq (exp _),← exp_add,show d*y/2+d*y/2=d*y by ring] at g
      linarith
    linarith only [mul_le_mul_of_nonneg_left a.room b.le,
      mul_le_mul_of_nonneg_left l (sq_nonneg d),b]
  have q : (1+d)*x ≤ 16*y := by nlinarith
  have v : exp (-((1+d)*x)) ≤ exp (-(x+d*y)) := exp_le_exp.mpr (by nlinarith)
  have w : S (1/d) (levels d y) ≤ exp (-(x+d*y)) := a.cutoff.trans (exp_le_exp.mpr (by nlinarith))
  have w' : 16*h*S (1/d) (levels d y)+((1+d)*x+4)*exp (-((1+d)*x)) ≤
      64*y*exp (-(x+d*y)) := by
    have v' := mul_le_mul_of_nonneg_left v (show 0 ≤ (1+d)*x+4 by nlinarith)
    have l := mul_le_mul_of_nonneg_left w (show 0 ≤ 16*h by positivity)
    linarith only [l,v',mul_le_mul_of_nonneg_right
      (show 16*h+((1+d)*x+4) ≤ 64*y by linarith) (exp_pos (-(x+d*y))).le]
  have lg : 1/2 ≤ log 2 := by
    have v := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(2:ℝ)⁻¹)
    rw [log_inv] at v
    linarith
  have pl : 0 < log 2 := by linarith
  apply (mul_le_mul_of_nonneg_left w' (by positivity : 0 ≤ 1/log 2)).trans
  rw [neg_add,exp_add,exp_neg (d*y)]
  field_simp
  rw [mul_comm y d]
  linarith only [e,b,mul_le_mul_of_nonneg_right lg (show 0 ≤ d^2*exp (d*y) by positivity)]
end Window
end Branching.Program.Protection
end

noncomputable section
namespace Branching.Program.Protection.Window
open Real Finset

variable {d y u w : ℝ} (a : Window d y)
include a

set_option maxHeartbeats 1800000 in
/-- The loss bound stays between y and eight times y. -/
theorem ranges (lo : 1 ≤ u) (hi : u ≤ 2) :
    y ≤ barrier d y u ∧ barrier d y u ≤ 8*y := by
  have q := a.pos
  have v := a.base
  have p : 0 < u := by linarith
  have l : 1 ≤ u^2 := one_le_pow₀ lo
  have b : 1+4096*d*u ≤ 2 := by nlinarith [a.small]
  unfold barrier
  constructor
  · exact (le_mul_of_one_le_right v.le l).trans
      (le_mul_of_one_le_right (by positivity) (by nlinarith))
  exact (mul_le_mul_of_nonneg_left b (by positivity)).trans
    (by linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.le hi 2) v.le])

set_option maxHeartbeats 1800000 in
/-- The cubic increment pays for the main charge and a quadratic reserve. -/
theorem slopes (lo : 1 ≤ u) (hi : u ≤ 2) (wp : 0 ≤ w) (wl : d/2 ≤ y*w) (wh : y*w ≤ d) :
    0 ≤ slope d y u w ∧ slope d y u w ≤ 4*d ∧
      2*slope d y u w + 2048*d^2 ≤ barrier d y (u+w)-barrier d y u := by
  have t := a.pos
  have s := a.small
  have b := a.base
  have p : 0 < u := by linarith
  have q : 1+4096*d*u ≤ 2 := by nlinarith
  unfold slope barrier
  refine ⟨by positivity,?_,?_⟩
  · calc
      _ ≤ d*2*2 := by gcongr
      _ = _ := by ring
  have r : d/2 ≤ y*w*u^2 :=
    wl.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ lo))
  linarith only [mul_le_mul_of_nonneg_left r t.le,show 0 ≤ y*w^2 by positivity,
    show 0 ≤ y*w^2*d*u by positivity,show 0 ≤ y*w^3*d by positivity]

set_option maxHeartbeats 1800000 in
/-- Bound the relative charge in terms of the principal increment. -/
theorem fraction {q : ℝ} (qp : 0 ≤ q) (qb : q ≤ 4*d) :
    0 ≤ (1+d)*q ∧ (1+d)*q ≤ 1 ∧
    2*((1+d)*q)*(1+2*d^2+16*d) ≤ 2*q+320*d^2 := by
  have t := a.pos
  have b := a.small
  have e : (1+d)*(1+2*d^2+16*d) ≤ 1+40*d := by
    have g : d^2 ≤ d := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left g t.le]
  refine ⟨by positivity,by nlinarith,?_⟩
  linarith only [mul_le_mul_of_nonneg_left e qp,mul_le_mul_of_nonneg_right qb t.le]

set_option maxHeartbeats 1800000 in
/-- The one-step inequalities preserve the support bound at the next grid point. -/
theorem retain {x y' q f g h C B p : ℝ}
    (qp : 0 ≤ q) (qb : q ≤ 4*d) (inc : 2*q+2048*d^2 ≤ y'-x)
    (cn : 0 ≤ C) (cb : C ≤ 2*q+320*d^2) (cost : B ≤ d^2*exp (-x))
    (pp : 0 < p) (pl : p ≤ 1) (old : exp (-x) ≤ p*f)
    (gap : g ≤ d^4*f) (step : (1-C)*f - (C+(1-d^2)/d^2)*g-B ≤ h) :
    exp (-y') ≤ p*h := by
  have t := a.pos
  have s := a.small
  have l : 0 < f := pos_of_mul_pos_right ((exp_pos _).trans_le old) pp.le
  have k : C ≤ 1 := by nlinarith
  have g0 : 0 ≤ C+(1-d^2)/d^2 := by
    have v : 0 ≤ 1-d^2 := by nlinarith
    positivity
  have g1 : (C+(1-d^2)/d^2)*d^4 ≤ d^2 := by
    field_simp
    first | exact k | linarith only [mul_le_mul_of_nonneg_right k (by positivity : 0 ≤ d^2)]
  have e : (1-C-d^2)*f - d^2*exp (-x) ≤ h := by
    linarith only [step,cost,mul_le_mul_of_nonneg_left gap g0,mul_le_mul_of_nonneg_right g1 l.le]
  have a₁ : (1-2*q-322*d^2)*exp (-x) ≤ p*h := by
    have u : 0 ≤ 1-2*q-321*d^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left e pp.le,
      mul_le_mul_of_nonneg_right cb (mul_pos pp l).le,mul_le_mul_of_nonneg_left old u,
      mul_le_mul_of_nonneg_right pl (show 0 ≤ d^2*exp (-x) by positivity)]
  let v := 2*q+2048*d^2
  have vp : 0 ≤ v := by unfold v; positivity
  have vs : v ≤ 9*d := by unfold v; nlinarith
  have b : exp (-v) ≤ 1-v+v^2 := by
    rw [exp_neg,← one_div]
    apply le_trans (one_div_le_one_div_of_le (by positivity : 0 < v+1) (add_one_le_exp v))
    rw [div_le_iff₀ (by positivity : 0 < v+1)]
    linarith only [show 0 ≤ v^3 by positivity]
  have j : exp (-v) ≤ 1-2*q-322*d^2 := by
    have w := pow_le_pow_left₀ vp vs 2
    unfold v at b w
    linarith only [b,w,sq_nonneg d]
  apply le_trans _ a₁
  apply le_trans _ (mul_le_mul_of_nonneg_right j (exp_pos _).le)
  rw [← exp_add,exp_le_exp]
  unfold v
  linarith only [inc]

end Branching.Program.Protection.Window
end
