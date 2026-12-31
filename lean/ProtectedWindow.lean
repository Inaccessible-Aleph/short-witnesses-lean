import ReportExcess
import ProtectionComparison
import EntropyWindow

/-! Choosing a density at each step while keeping one batch of reports. -/

noncomputable section
namespace Branching.Program.Protection
open Real Set ClockEntropy
open scoped Classical
namespace Window
variable {n p : ℕ} (M : Model n p) {d y s u w a b : ℝ}
variable (c : Window d y)
include c

set_option maxHeartbeats 1600000 in
/-- The supported entropy estimate advances by one relative time step. -/
theorem advance (nU : 0 < M.U.card) (hs : 0 < s) (lo : 1 ≤ u) (hi : u ≤ 2)
    (wp : 0 ≤ w) (wl : d/2 ≤ y*w) (wh : y*w ≤ d)
    (top : b ≤ 0) (room : 8*y < d^4*(b-a))
    (old : Supports M (1/d) (levels d y) (s*u) a b (d^4) (barrier d y u)) :
    Supports M (1/d) (levels d y) (s*(u+w)) a b (d^4) (barrier d y (u+w)) := by
  have t := c.pos
  have yp := c.base
  have up : 0 < u := by linarith
  obtain ⟨l,h⟩ := c.ranges lo hi
  obtain ⟨q0,q1,inc⟩ := c.slopes lo hi wp wl wh
  obtain ⟨pos,one,cb⟩ := c.fraction q0 q1
  obtain ⟨x,hx,g,gap⟩ := support M (1/d) (levels d y) nU (by positivity : 0 ≤ s*u)
    top (h.trans_lt room) old
  let r := (1+d)*barrier d y u/(s*u)
  have rp : 0 < r := div_pos (mul_pos (by positivity) (yp.trans_le l)) (by positivity)
  have e : s*u*r = (1+d)*barrier d y u := mul_div_cancel₀ _ (by positivity : s*u ≠ 0)
  have f : s*w*r = (1+d)*slope d y u w := by unfold r slope barrier; field_simp
  have cost : tail (s*u*r) (s*w) r (1/d) (levels d y) ≤ d^2*exp (-barrier d y u) := by
    rw [tail,e,f]
    exact c.tail_bound l h pos one
  have bnd : factor (s*w) r d (d^2) ≤ 2*slope d y u w+320*d^2 := by
    rw [factor,f]; exact cb
  have h₀ := step M (levels d y) c.ladder (by positivity : 0 ≤ s*u) rp.le
    (by positivity : 0 ≤ s*w) (exp_pos x) (exp_le_one_iff.mpr (hx.2.trans top)) nU
  rw [← mul_add] at h₀
  have p : exp (-(d^4)*(x-a)) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (by positivity)) (sub_nonneg.mpr hx.1))
  exact ⟨x,hx,c.retain q0 q1 inc (by unfold factor; positivity) bnd cost
    (exp_pos _) p g gap h₀⟩

set_option maxHeartbeats 1600000 in
/-- A uniform subdivision realizes the required bounds on the step length. -/
theorem grid : ∃ k : ℕ, 0 < k ∧ d/2 ≤ y*(1/k) ∧ y*(1/k) ≤ d := by
  have t := c.pos
  have u := c.base
  let k := ⌈y/d⌉₊
  have v : y/d ≤ (k:ℝ) := Nat.le_ceil _
  have kp := lt_of_lt_of_le (by positivity : 0 < y/d) v
  have q : (k:ℝ) < y/d+1 := Nat.ceil_lt_add_one (by positivity)
  have b : (k:ℝ)*d < y+d := by
    have a := mul_lt_mul_of_pos_right q t
    rwa [add_mul,div_mul_cancel₀ _ t.ne',one_mul] at a
  rw [div_le_iff₀ t] at v
  refine ⟨k,by exact_mod_cast kp,?_,?_⟩ <;> field_simp <;>
    linarith [c.ylarge,c.small]

set_option maxHeartbeats 1600000 in
/-- Doubling time costs a linear interval of log densities at fixed tolerance. -/
theorem doubling (nU : 0 < M.U.card) (hs : 0 < s) (room : a+32*y/d^4 ≤ 0)
    (old : exp (-y) ≤ M.F s (exp a)) :
    ∃ x ∈ Icc a (a+32*y/d^4), exp (-(4*y*(1+8192*d))) ≤ M.F (2*s) (exp x) := by
  have t := c.pos
  have yp := c.base
  let m := levels d y
  let L := 1/d
  let A := a+log (Z L m)
  let b := a+32*y/d^4
  have la : a ≤ A := le_add_of_nonneg_right (log_nonneg (zp' _ _))
  have v : log (Z L m) ≤ y := by
    linarith only [show log (Z L m) ≤ 1024*d*y from c.scale,
      mul_le_mul_of_nonneg_right c.small yp.le,yp]
  have wide : 8*y < d^4*(b-A) := by
    unfold b A
    have l : d^4 ≤ 1 := pow_le_one₀ t.le (by linarith [c.small])
    have q := mul_le_mul_of_nonneg_left v (show 0 ≤ d^4 by positivity)
    have e : d^4*(32*y/d^4) = 32*y := mul_div_cancel₀ _ (by positivity)
    linarith only [q,e,yp,mul_le_mul_of_nonneg_right l yp.le]
  have ab : A ≤ b := by
    by_contra! h
    linarith only [wide,yp,mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ d^4 by positivity)
      (sub_nonpos.mpr h.le)]
  have ini : Supports M L m s A b (d^4) (barrier d y 1) := by
    refine ⟨A,⟨le_rfl,ab⟩,?_⟩
    rw [sub_self,mul_zero,exp_zero,one_mul]
    have p := fromPlain M L m hs.le (exp_pos A) (exp_le_one_iff.mpr (ab.trans room))
    have j := Zpos L m
    have q : exp A / Z L m = exp a := by
      rw [show A = a+log (Z L m) by rfl,exp_add,exp_log j,mul_div_cancel_right₀ _ j.ne']
    rw [q] at p
    apply le_trans _ ((mul_le_mul_of_nonneg_left old (by positivity : 0 ≤ 1/Z L m)).trans p)
    rw [one_div,← exp_log j,← exp_neg,← exp_add,exp_le_exp]
    unfold barrier
    linarith only [show log (Z L m) ≤ 1024*d*y from c.scale,mul_pos t yp]
  obtain ⟨k,kp,wl,wh⟩ := c.grid
  have kn : 0 < (k:ℝ) := by exact_mod_cast kp
  let w : ℝ := 1/k
  have wp : 0 < w := by unfold w; positivity
  have all (i : ℕ) (le : i ≤ k) :
      Supports M L m (s*(1+i*w)) A b (d^4) (barrier d y (1+i*w)) := by
    induction i with
    | zero => simpa using ini
    | succ i ih =>
      have w1 : (i:ℝ)*w ≤ 1 := by
        unfold w
        rw [← mul_div_assoc,mul_one,div_le_one kn]
        exact_mod_cast (show i ≤ k by omega)
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
      exact advance M c nU hs (by linarith [show 0 ≤ (i:ℝ)*w by positivity])
        (by linarith) wp.le wl wh room wide (ih (by omega))
  have f := all k le_rfl
  rw [show (k:ℝ)*w = 1 from mul_div_cancel₀ _ kn.ne',show (1:ℝ)+1=2 by norm_num,
    mul_comm s,show barrier d y 2 = 4*y*(1+8192*d) by unfold barrier; ring] at f
  obtain ⟨x,hx,z⟩ := f
  have e : exp (-(d^4)*(x-A)) ≤ 1 := exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sub_nonneg.mpr hx.1))
  have l : 0 < F M L m (2*s) (exp x) :=
    pos_of_mul_pos_right ((exp_pos _).trans_le z) (exp_pos _).le
  refine ⟨x,⟨la.trans hx.1,hx.2⟩,?_⟩
  exact (z.trans (mul_le_of_le_one_left l.le e)).trans
    (toPlain M L m (by positivity) (exp_pos x) (exp_le_one_iff.mpr (hx.2.trans room)))
end Window
end Branching.Program.Protection
end
