import DoublingSchedule
import ProtectedWindow

/-! Entropy propagation from a mean certificate load on the active coordinates. -/

noncomputable section
namespace Branching.Program.Protection.Schedule
open Real Set ClockEntropy
set_option exponentiation.threshold 600
set_option maxRecDepth 4000
variable {n p : ℕ} (M : Model n p)

set_option maxHeartbeats 1500000 in
/-- Iterate the doubling estimate within a common interval of log densities. -/
theorem iterate {v a b : ℝ} {k : ℕ} (nU : 0 < M.U.card)
    (vp : 0 < v) (neg : b ≤ 0) (room : a+2^264*4^k ≤ b)
    (ini : 1/2 ≤ M.F v (exp a)) :
    ∃ x ∈ Icc a b, exp (-(2^145*4^k)) ≤ M.F (2^k*v) (exp x) := by
  have le (i : ℕ) (hi : i ≤ k) : width i k ≤ width k k := by
    induction hi using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ i hi ih =>
      have j := window i k
      have y := j.base
      have d := j.pos
      exact (le_add_of_nonneg_right (div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 32) y.le)
        (pow_nonneg d.le 4))).trans ((space i k hi).trans ih)
  have all (i : ℕ) (hi : i ≤ k) :
      ∃ x ∈ Icc a (a+width i k), exp (-lossBudget i k) ≤ M.F (2^i*v) (exp x) := by
    induction i with
    | zero =>
      refine ⟨a,⟨le_rfl,le_add_of_nonneg_right (width_pos _ _).le⟩,?_⟩
      rw [pow_zero,one_mul]
      apply le_trans _ ini
      rw [exp_neg,← one_div,div_le_div_iff₀ (exp_pos _) (by norm_num)]
      linarith only [add_one_le_exp (lossBudget 0 k),(limits 0 k).1]
    | succ i ih =>
      obtain ⟨x,hx,g⟩ := ih (by omega)
      have v₀ : x + 32*lossBudget i k / (tol i k)^4 ≤ a+width (i+1) k := by
        linarith only [hx.2,space i k hi]
      have q := le (i+1) hi
      rw [finish] at q
      obtain ⟨z,hz,r⟩ := Window.doubling M (window i k) nU
        (by positivity : 0 < 2^i*v)
        (show x + 32*lossBudget i k / (tol i k)^4 ≤ 0 by linarith only [v₀,q,room,neg]) g
      rw [pow_succ',mul_assoc]
      exact ⟨z,⟨hx.1.trans hz.1,hz.2.trans v₀⟩,
        (exp_le_exp.mpr (neg_le_neg (progress i k hi))).trans r⟩
  obtain ⟨x,hx,g⟩ := all k le_rfl
  rw [finish] at hx
  exact ⟨x,⟨hx.1,hx.2.trans room⟩,(exp_le_exp.mpr (neg_le_neg (limits k k).2)).trans g⟩

set_option maxHeartbeats 1500000 in
/-- Only the average load on active coordinates enters the starting estimate. -/
theorem meanStart {K s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : t ≤ 1)
    (bu : av M.X (fun x ↦ ∑ k ∈ M.U, M.degree x k) ≤ K*M.U.card) :
    M.size t - 2*M.delta - 3*s*K*M.size t ≤ M.H s t := by
  have a := monoE ht hu M.U.toList fun D hd ↦ M.start_mask hs D (hd.nodup M.U.nodup_toList)
  rw [minus,minus,lengthE,con,eav,Finset.length_toList] at a
  have b : av M.X (fun x ↦ E t M.U.toList
      fun D ↦ 3*s*∑ k ∈ D.toFinset, M.degree x k) ≤ 3*s*K*M.size t := by
    simp only [times,restrictSum _ _ M.U.nodup_toList,Finset.toList_toFinset,av_mul]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bu ht)
      (show 0 ≤ 3*s by positivity)).trans_eq
    unfold Model.size
    ring
  exact (sub_le_sub_left b _).trans a

set_option maxHeartbeats 1500000 in
/-- A mean load bound suffices for propagation to the prescribed horizon. -/
theorem propagateMean {K a b T : ℝ} (nU : 0 < M.U.card) (hk : 0 < K)
    (big : 1 ≤ 16*K*T) (neg : b ≤ 0) (room : a+2^274*(K*T)^2 ≤ b)
    (bu : av M.X (fun x ↦ ∑ k ∈ M.U, M.degree x k) ≤ K*M.U.card)
    (init : 8*M.delta ≤ M.size (exp a)) :
    ∃ x ∈ Icc a b, ∃ s : ℝ, T ≤ s ∧ exp (-(2^155*(K*T)^2)) ≤ M.F s (exp x) := by
  obtain ⟨k,lo,hi⟩ := choose big
  have l : (4:ℝ)^k ≤ 1024*(K*T)^2 := by
    have e := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 2^k) hi 2
    rw [← pow_mul,mul_comm k,pow_mul,show (2:ℝ)^2=4 by norm_num] at e
    linarith only [e]
  have a₀ : a ≤ 0 := by linarith [sq_nonneg (K*T)]
  have v : 0 < 1/(16*K) := by positivity
  have m : 0 < M.size (exp a) := by unfold Model.size; positivity
  have i : 1/2 ≤ M.F (1/(16*K)) (exp a) := by
    have j := meanStart M v.le (exp_pos a).le (exp_le_one_iff.mpr a₀) bu
    rw [show 3*(1/(16*K))*K=3/16 by field_simp] at j
    rw [Model.F,le_div_iff₀ m]
    linarith only [j,init,m]
  obtain ⟨x,hx,f⟩ := iterate M (k:=k) nU v neg (show a+2^264*4^k ≤ b by linarith only [room,l]) i
  refine ⟨x,hx,_,?_,(exp_le_exp.mpr (by linarith only [l])).trans f⟩
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [lo]

/-- The per-input budget in the branching-program application suffices. -/
theorem propagate {K a b T : ℝ} (nU : 0 < M.U.card) (hk : 0 < K)
    (big : 1 ≤ 16*K*T) (neg : b ≤ 0) (room : a+2^274*(K*T)^2 ≤ b)
    (bu : M.Budget K) (init : 8*M.delta ≤ M.size (exp a)) :
    ∃ x ∈ Icc a b, ∃ s : ℝ, T ≤ s ∧ exp (-(2^155*(K*T)^2)) ≤ M.F s (exp x) := by
  apply propagateMean M nU hk big neg room _ init
  exact av_bound M.ne fun x hx ↦ (M.load_le x).trans (bu x hx)

end Branching.Program.Protection.Schedule
end

noncomputable section
namespace Branching.Program.Protection
open Real Set ClockEntropy History
open scoped Classical
variable {n p : ℕ} (M : Model n p) {L z d h r s t A : ℝ} (m : ℕ)

/-- Indicator that the degree of a given coordinate at this input exceeds the cutoff. -/
def loadTail (r : ℝ) (x : W n) (v : Fin n) : ℝ :=
  if r < M.degree x v then 1 else 0

/-- The exponential moment is unnormalized. Its upper bounds are used only
    after both the random mask and the index set have been averaged. -/
def residual (r s : ℝ) := av M.X fun x ↦ ∑ v ∈ M.U,
  loadTail M r x v * exp (-(s*M.degree x v))

/-- Averaging over masks and clocks gives the Laplace transform of the tail. -/
theorem residual_eq :
    E t M.U.toList (fun D ↦ E (exp (-s)) (allL p) fun B ↦ M.totalDue D B r) =
      t * residual M r s := by
  have e (x : W n) (v : Fin n) :
      E (exp (-s)) (allL p) (fun B ↦ M.due r B x v) =
        loadTail M r x v * exp (-(s*M.degree x v)) := by
    by_cases a : r < M.degree x v
    · simp only [loadTail,Model.due,a,true_and,ite_not,ite_true,one_mul]
      exact M.miss_prob _ _ _
    simp only [loadTail,Model.due,a,false_and,ite_false,zero_mul,con]
  unfold Model.totalDue residual
  simp only [eav,liftSum,e,restrictSum _ _ M.U.nodup_toList,Finset.toList_toFinset,av_mul]

set_option maxHeartbeats 2600000 in
/-- Separate the log tangent from the actual clock, retaining the full load profile. -/
theorem profile_step (c : Ladder d L z) (hs : 0 ≤ s) (hr : 0 ≤ r) (hh : 0 ≤ h)
    (ht : 0 < t) (tu : t ≤ 1) (u : 0 < M.U.card) (ha : 0 ≤ A) :
    (1-factor h r d z)*F M L m s t - (factor h r d z+(1-z)/z)*G M L m s t -
      expense A h r L m 1 (residual M r s / M.U.card) ≤ F M L m (s+h) t := by
  have b := monoE ht.le tu M.U.toList fun D hd ↦
    monoE (exp_pos _).le (surv_le hs) (allL p) fun B _ ↦ lift_charge M m c D hd B hr hh ha
  have q (D : List (Fin n)) (hd : D.Sublist M.U.toList) :
      (D.toFinset.card:ℝ) = D.length := by
    rw [List.toFinset_card_of_nodup (hd.nodup M.U.nodup_toList)]
  have v : E t M.U.toList (fun D ↦ (D.toFinset.card:ℝ)) = M.size t := by
    rw [eqE _ _ q,lengthE,Finset.length_toList]
    unfold Model.size
    ring
  simp only [expense,minus,plus,times,con,compose _ _ _ (allND p),v,residual_eq] at b
  have aux : H M L m s t - H M L m (s+h) t ≤
      (1-z)/z*(J M L m s t - H M L m s t) + factor h r d z * J M L m s t +
      expense A h r L m 1 (residual M r s / M.U.card)*M.size t := by
    unfold H J clockH clockSum
    rw [neg_add,exp_add]
    refine b.trans (le_of_eq ?_)
    unfold expense Model.size
    have pos : 0 < (M.U.card:ℝ) := by positivity
    field_simp
  have hz : 0 < M.size t := by unfold Model.size; positivity
  unfold F G
  apply (mul_le_mul_iff_left₀ hz).mp
  rw [sub_mul,sub_mul,mul_assoc,mul_assoc (factor h r d z+(1-z)/z),
    div_mul_cancel₀ _ hz.ne',div_mul_cancel₀ _ hz.ne',div_mul_cancel₀ _ hz.ne']
  linarith only [aux]

/-- A virtual head start in the clock is valid under a tail estimate on the
    original experiment. No conditioning on the current labels is needed. -/
theorem virtual_step (c : Ladder d L z) (hs : 0 ≤ s) (hr : 0 ≤ r) (hh : 0 ≤ h)
    (ht : 0 < t) (tu : t ≤ 1) (u : 0 < M.U.card) {v K : ℝ}
    (ha : 0 ≤ v) (le : K ≤ r) (loss : v*r ≤ A)
    (mass : av M.X (fun x ↦ ∑ k ∈ M.U, loadTail M K x k) ≤ M.U.card * exp (-A)) :
    (1-factor h r d z)*F M L m s t - (factor h r d z+(1-z)/z)*G M L m s t -
      tail (v*r) h r L m ≤ F M L m (s+h) t := by
  refine le_trans (sub_le_sub_left ?_ _) (profile_step M m c hs hr hh ht tu u (mul_nonneg ha hr))
  suffices b : residual M r s ≤ M.U.card * exp (-(v*r)) by
    have q : residual M r s / M.U.card ≤ exp (-(v*r)) :=
      (div_le_iff₀ (by positivity)).mpr (by rwa [mul_comm])
    unfold expense tail
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_left q (show 0 ≤ v*r+2 by positivity)]
  refine le_trans ?_ (mass.trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (neg_le_neg loss)) (Nat.cast_nonneg _)))
  apply av_le
  intro x _
  apply Finset.sum_le_sum
  intro k _
  by_cases h : r < M.degree x k
  · simp only [loadTail,h,le.trans_lt h,ite_true,one_mul]
    exact exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs (hr.trans h.le)))
  simp only [loadTail,h,ite_false,zero_mul]
  split <;> norm_num

end Branching.Program.Protection
end

noncomputable section
namespace Branching.Program.Protection
open Real Set ClockEntropy History
open scoped Classical
namespace Window
variable {n p : ℕ} (M : Model n p) {d y s u w a b : ℝ}
variable (c : Window d y)
include c

set_option maxHeartbeats 1600000 in
/-- Run the clock from zero while pricing the load as if the time were s later. -/
theorem advance_from_zero (nU : 0 < M.U.card) (hs : 0 < s) (lo : 1 ≤ u) (hi : u ≤ 2)
    (wp : 0 ≤ w) (wl : d/2 ≤ y*w) (wh : y*w ≤ d)
    (top : b ≤ 0) (room : 8*y < d^4*(b-a))
    (rare : av M.X (fun x ↦ ∑ v ∈ M.U, loadTail M (y/s) x v) ≤
      M.U.card * exp (-(16*y)))
    (old : Supports M (1/d) (levels d y) (s*u-s) a b (d^4) (barrier d y u)) :
    Supports M (1/d) (levels d y) (s*(u+w)-s) a b (d^4) (barrier d y (u+w)) := by
  have t := c.pos
  have yp := c.base
  have up : 0 < u := by linarith
  obtain ⟨l,h⟩ := c.ranges lo hi
  obtain ⟨q0,q1,inc⟩ := c.slopes lo hi wp wl wh
  obtain ⟨pos,one,cb⟩ := c.fraction q0 q1
  obtain ⟨x,hx,g,gap⟩ := support M (1/d) (levels d y) nU
    (sub_nonneg.mpr (le_mul_of_one_le_right hs.le lo))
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
  have small : y/s ≤ r := by
    unfold r
    rw [div_le_div_iff₀ hs (by positivity)]
    unfold barrier
    have b : 1 ≤ u*(1+4096*d*u) := one_le_mul_of_one_le_of_one_le lo
      (le_add_of_nonneg_right (by positivity))
    have c' := one_le_mul_of_one_le_of_one_le (show 1 ≤ 1+d by linarith) b
    linarith only [mul_le_mul_of_nonneg_left c' (show 0 ≤ y*s*u by positivity)]
  have loss : s*u*r ≤ 16*y := by
    rw [e]
    nlinarith [c.small]
  have h₀ := virtual_step M (levels d y) c.ladder
    (sub_nonneg.mpr (le_mul_of_one_le_right hs.le lo)) rp.le (by positivity : 0 ≤ s*w)
    (exp_pos x) (exp_le_one_iff.mpr (hx.2.trans top)) nU (by positivity) small loss rare
  rw [show s*u-s+s*w=s*(u+w)-s by ring] at h₀
  have p : exp (-(d^4)*(x-a)) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (by positivity)) (sub_nonneg.mpr hx.1))
  exact ⟨x,hx,c.retain q0 q1 inc (by unfold factor; positivity) bnd cost
    (exp_pos _) p g gap h₀⟩

set_option maxHeartbeats 1600000 in
/-- A tail condition on a uniform input and a uniform active position suffices. -/
theorem light_tail (nU : 0 < M.U.card) (hs : 0 < s) (room : a+32*y/d^4 ≤ 0)
    (init : 8*M.delta ≤ M.size (exp a))
    (rare : av M.X (fun x ↦ ∑ v ∈ M.U, loadTail M (y/s) x v) ≤
      M.U.card * exp (-(16*y))) :
    ∃ x ∈ Icc a (a+32*y/d^4), exp (-(4*y*(1+8192*d))) ≤ M.F s (exp x) := by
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
  have old : exp (-y) ≤ M.F 0 (exp a) := by
    have h : av M.X (fun x ↦ ∑ k ∈ M.U, M.degree x k) ≤
        (av M.X (fun x ↦ ∑ k ∈ M.U, M.degree x k)/M.U.card)*M.U.card := by
      rw [div_mul_cancel₀ _ (by positivity)]
    have v := Schedule.meanStart M (le_refl (0:ℝ)) (exp_pos a).le
      (exp_le_one_iff.mpr (la.trans (ab.trans room))) h
    have j : 0 < M.size (exp a) := by unfold Model.size; positivity
    rw [exp_neg,← one_div,Model.F]
    refine le_trans (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2)
      (show 2 ≤ exp y by linarith [add_one_le_exp y,c.ylarge])) ?_
    rw [le_div_iff₀ j]
    linarith only [v,init,j]
  have ini : Supports M L m 0 A b (d^4) (barrier d y 1) := by
    refine ⟨A,⟨le_rfl,ab⟩,?_⟩
    rw [sub_self,mul_zero,exp_zero,one_mul]
    have p := fromPlain M L m (le_refl (0:ℝ)) (exp_pos A) (exp_le_one_iff.mpr (ab.trans room))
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
      Supports M L m (s*(1+i*w)-s) A b (d^4) (barrier d y (1+i*w)) := by
    induction i with
    | zero => simpa using ini
    | succ i ih =>
      have w1 : (i:ℝ)*w ≤ 1 := by
        unfold w
        rw [← mul_div_assoc,mul_one,div_le_one kn]
        exact_mod_cast (show i ≤ k by omega)
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
      exact advance_from_zero M c nU hs (by linarith [show 0 ≤ (i:ℝ)*w by positivity])
        (by linarith) wp.le wl wh room wide rare (ih (by omega))
  have f := all k le_rfl
  rw [show (k:ℝ)*w = 1 from mul_div_cancel₀ _ kn.ne',show (1:ℝ)+1=2 by norm_num,
    show s*2-s=s by ring,show barrier d y 2 = 4*y*(1+8192*d) by unfold barrier; ring] at f
  obtain ⟨x,hx,z⟩ := f
  have e : exp (-(d^4)*(x-A)) ≤ 1 := exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sub_nonneg.mpr hx.1))
  have l : 0 < F M L m s (exp x) :=
    pos_of_mul_pos_right ((exp_pos _).trans_le z) (exp_pos _).le
  refine ⟨x,⟨la.trans hx.1,hx.2⟩,?_⟩
  exact (z.trans (mul_le_of_le_one_left l.le e)).trans
    (toPlain M L m (by positivity) (exp_pos x) (exp_le_one_iff.mpr (hx.2.trans room)))
end Window
end Branching.Program.Protection
end
