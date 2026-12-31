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
