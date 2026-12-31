import EntropyEnvelope
import ClockReserve
import RelativeEntropy

/-! Propagation under an aggregate, inputwise budget. The optimizing
    density may depend on the time. Only its terminal value is used. -/
noncomputable section
namespace Branching.Program.ClockEntropy.Model
open Real Set Ramp
set_option maxHeartbeats 1400000
variable {n p : ℕ} (M : Model n p) {K v U a b : ℝ}

theorem advanceSupport (u : 0 < M.U.card) (hk : 0 < K)
    (hv : 65536 ≤ v) (hi : v ≤ U) (neg : b ≤ 0)
    (room : U^4 < 1/(2^40*U^4)*(b-a))
    (old : M.Supports (time K v U) a b (1/(2^40*U^4)) (v^4)) :
    M.Supports (time K (Ramp.step v U) U) a b (1/(2^40*U^4)) ((Ramp.step v U)^4) := by
  have vp : 0 < v := by linarith
  have up := vp.trans_le hi
  obtain ⟨ep,el,_,_,_,_,_,_,dy⟩ := step_bounds hv hi
  obtain ⟨hs,le,dh⟩ := tick hk hv hi
  let s := time K v U
  let h := time K (Ramp.step v U) U - s
  let r := (v^4+v^2)/s
  let c := 2*(h*r)*(1+tol v U)
  let t := 1-tol v U/(32*(s*r))
  have sp : 0 < s := hs
  have hp : 0 ≤ h := sub_nonneg.mpr le
  have rp : 0 < r := by unfold r; positivity
  have sr : s*r = v^4+v^2 := mul_div_cancel₀ _ hs.ne'
  have sum : s+h = time K (Ramp.step v U) U := by unfold h; ring
  obtain ⟨large,_,cost,_⟩ := capacity hv hi rfl sr
  obtain ⟨lo,top,fit,cb,gb⟩ := coefficient hv hi rfl sp hp rp.le sr dh
  obtain ⟨x,hx,g,dx⟩ := M.support u hs.le neg ((pow_le_pow_left₀ vp.le hi 4).trans_lt room) old
  have ht := exp_le_one_iff.mpr (hx.2.trans neg)
  have l : exp (-(1/(2^40*U^4))*(x-a)) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by
      exact neg_nonpos.mpr (by positivity)) (sub_nonneg.mpr hx.1))
  refine ⟨x,hx,(exp_le_exp.mpr (neg_le_neg dy)).trans ?_⟩
  have gp : 0 ≤ c + t/(1-t) := by
    have a₁ : 0 < t := by change 1/2 ≤ t at lo; linarith
    have a₂ : 0 < 1-t := sub_pos.mpr top
    unfold c
    positivity
  have z := M.relative_step sp.le rp.le hp lo top large ep (by linarith) fit (exp_pos x) ht u
  rw [sum] at z
  exact retain ep el cb gp gb dx (exp_pos _) l g cost (by linarith only [z])

theorem sweep (u : 0 < M.U.card) (hk : 0 < K) (hi : 65536 ≤ U)
    (ab : a ≤ b) (neg : b ≤ 0) (room : U^4 < 1/(2^40*U^4)*(b-a))
    (bu : M.Budget K) (initial : 8*M.delta ≤ M.size (exp a)) :
    ∃ x ∈ Icc a b, ∃ s : ℝ, 0 ≤ s ∧ U^2/(2^44*K) ≤ s ∧
      exp (-(16*U^4)) ≤ M.F s (exp x) := by
  have up : 0 < U := by linarith
  have p : 0 < time K 65536 U := (tick hk le_rfl hi).1
  have m : 0 < M.size (exp a) := by unfold size; positivity
  have ini : M.Supports (time K 65536 U) a b (1/(2^40*U^4)) (65536^4) := by
    refine ⟨a,⟨le_rfl,ab⟩,?_⟩
    rw [sub_self,mul_zero,exp_zero,one_mul]
    have cheap : 3*time K 65536 U*K ≤ 1/4 := by
      have small : height 65536 U ≤ 65537 := by
        rw [height,div_le_iff₀ (by positivity)]
        linarith [show 0 < 65536/U by positivity]
      have g : 0 < height 65536 U := by unfold height; positivity
      rw [time]
      field_simp
      linarith only [pow_le_pow_left₀ g.le small 2]
    have low : exp (-(65536^4)) ≤ 1/2 := by
      rw [exp_neg,← one_div,div_le_div_iff₀ (exp_pos _) (by norm_num)]
      linarith [add_one_le_exp ((65536:ℝ)^4)]
    apply low.trans
    rw [F,le_div_iff₀ m]
    linarith only [M.start p.le (exp_pos a).le (exp_le_one_iff.mpr (ab.trans neg)) bu,
      initial,mul_le_mul_of_nonneg_right cheap m.le]
  have pass : ∃ v, U ≤ v ∧ v ≤ 2*U ∧
      M.Supports (time K v U) a b (1/(2^40*U^4)) (v^4) := by
    by_contra bad
    have all (k : ℕ) : ∃ v, 65536 ≤ v ∧ (k:ℝ)*(1/(512*U^4)) ≤ v ∧ v ≤ 2*U ∧
        M.Supports (time K v U) a b (1/(2^40*U^4)) (v^4) := by
      induction k with
      | zero => exact ⟨65536,le_rfl,by norm_num,by linarith,ini⟩
      | succ k ih =>
        obtain ⟨v,hv,z,h,old⟩ := ih
        have lo : v ≤ U := le_of_not_gt fun e ↦ bad ⟨_,e.le,h,old⟩
        obtain ⟨_,_,_,_,_,_,d,e,_⟩ := step_bounds hv lo
        refine ⟨Ramp.step v U,by linarith [show 0 < 1/(512*U^4) by positivity],
          ?_,e,M.advanceSupport u hk hv lo neg room old⟩
        rw [Nat.cast_succ]
        linarith
    obtain ⟨k,hk'⟩ := exists_nat_gt (2*U/(1/(512*U^4)))
    obtain ⟨v,_,h,e,_⟩ := all k
    exact (not_lt_of_ge (h.trans e)) ((div_lt_iff₀ (by positivity)).mp hk')
  obtain ⟨v,hv,le,x,hx,h⟩ := pass
  have vp := up.trans_le hv
  have l : U/4 ≤ height v U := by
    have q : v/U ≤ 2 := (div_le_iff₀ up).mpr le
    rw [height,le_div_iff₀ (by positivity)]
    nlinarith
  have z : exp (-(1/(2^40*U^4))*(x-a)) ≤ 1 := exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sub_nonneg.mpr hx.1))
  have s : 0 ≤ time K v U := by unfold time; positivity
  refine ⟨x,hx,_,s,?_,?_⟩
  · rw [time,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity : 0 ≤ U/4) l 2) hk.le]
  · have t := (M.bounds s (exp_pos x) (exp_le_one_iff.mpr (hx.2.trans neg)) u).1
    have small : v^4 ≤ 16*U^4 := by linarith only [pow_le_pow_left₀ vp.le le 4]
    exact (exp_le_exp.mpr (neg_le_neg small)).trans
      (h.trans (mul_le_of_le_one_left t z))

end Branching.Program.ClockEntropy.Model
end
