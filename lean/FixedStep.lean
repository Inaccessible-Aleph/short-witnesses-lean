import FixedLaw

/-! Conditional entropy on a single uniform layer. -/
noncomputable section
namespace Branching.Program.Paper.ClockProof.Model
open Finset Real Ordered History
open scoped Classical
variable {n p i : ℕ} (M : Model n p) {K s h r a : ℝ}

def layerH (i : ℕ) (s : ℝ) := av (powersetCard i M.U) fun D ↦ M.clockH D.toList s
def layerL (i : ℕ) (s : ℝ) := av (powersetCard i M.U) fun D ↦ M.clockSum D.toList s
def layerF (i : ℕ) (s : ℝ) := M.layerH i s / i
def layerG (i : ℕ) (s : ℝ) := (M.layerL i s - M.layerH i s) / i

theorem layer_bounds (hs : 0 ≤ s) (lo : 0 < i) (hi : i ≤ M.U.card) :
    0 ≤ M.layerF i s ∧ M.layerF i s ≤ 1 ∧ 0 ≤ M.layerG i s := by
  have ip : 0 < (i:ℝ) := by exact_mod_cast lo
  have b : 0 ≤ M.layerH i s := by
    refine av_nonneg _ _ (fun D _ ↦ ?_)
    exact (con _ (allL p) 0).symm.le.trans
      (monoE (exp_pos _).le (surv_le hs) _ fun B _ ↦ M.entropy_nn _ B)
  have c : M.layerH i s ≤ i := by
    apply av_bound (Fixed.exists_layer M.U i hi)
    intro D hd
    have e : M.clockH D.toList s ≤ D.toList.length := by
      refine le_trans ?_ (con (exp (-s)) (allL p) _).le
      exact monoE (exp_pos _).le (surv_le hs) _ fun B _ ↦ entropy_cap _ M.ne (M.tag B) _
    rwa [length_toList,(mem_powersetCard.mp hd).2] at e
  have v : M.layerH i s ≤ M.layerL i s :=
    av_le fun _ _ ↦ monoE (exp_pos _).le (surv_le hs) _ fun B _ ↦ M.excessH _ B
  exact ⟨div_nonneg b ip.le,(div_le_one ip).mpr c,div_nonneg (sub_nonneg.mpr v) ip.le⟩

theorem layer_start (hs : 0 ≤ s) (lo : 0 < i) (hi : i ≤ M.U.card) (bu : M.Budget K) :
    (i:ℝ) - 2*M.delta - 3*s*K*i ≤ M.layerH i s := by
  let R := powersetCard i M.U
  have ne := Fixed.exists_layer M.U i hi
  have a : av R (fun D ↦ (i:ℝ)-2*M.delta -
      3*s*(∑ k ∈ D, av M.X (fun x ↦ M.degree x k))) ≤ M.layerH i s := by
    apply av_le
    intro D hd
    have h := M.start_mask hs D.toList D.nodup_toList
    rw [length_toList,(mem_powersetCard.mp hd).2,toList_toFinset,av_mul,av_sum] at h
    exact h
  rw [av_sub,av_const ne,av_mul] at a
  apply le_trans _ a
  apply sub_le_sub_left
  rw [mul_assoc (3*s) K]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have up : (0:ℝ) < M.U.card := by exact_mod_cast lo.trans_le hi
  apply (mul_le_mul_iff_left₀ up).mp
  rw [Fixed.retained M.U i hi,← av_sum]
  have y : av M.X (fun x ↦ ∑ k ∈ M.U, M.degree x k) ≤ K*M.U.card :=
    av_bound M.ne fun x hx ↦ (M.load_le x).trans (bu x hx)
  linarith [mul_le_mul_of_nonneg_left y (Nat.cast_nonneg (α:=ℝ) i)]

theorem layer_step (hs : 0 ≤ s) (hr : 0 ≤ r) (hh : 0 ≤ h) (ha : 1/2 ≤ a)
    (hu : a < 1) (lo : 0 < i) (hi : i ≤ M.U.card) :
    (1-2*(h*r))*M.layerF i s - 3/log 2*exp (-(s*r)/2) -
      (2*(h*r)+a/(1-a))*M.layerG i s - 2*((16/log 2)*(1-a)) ≤ M.layerF i (s+h) := by
  have z := av_le (X:=powersetCard i M.U) fun D _ ↦
    M.clock_step D.toList D.nodup_toList hs hr hh ha hu
  have e : av (powersetCard i M.U) (fun D ↦ (D.toList.length:ℝ)) = (i:ℝ) := by
    refine (av_eq ?_).trans (av_const (Fixed.exists_layer M.U i hi) _)
    intro D hd
    rw [length_toList,(mem_powersetCard.mp hd).2]
  simp only [av_sub,av_add,av_mul,e] at z
  change M.layerH i s - M.layerH i (s+h) ≤ a/(1-a)*(M.layerL i s - M.layerH i s) +
    2*(h*r)*M.layerL i s + (3/log 2*exp (-(s*r)/2) + 2*((16/log 2)*(1-a)))*i at z
  have hz : 0 < (i:ℝ) := by exact_mod_cast lo
  unfold layerF layerG
  apply (mul_le_mul_iff_left₀ hz).mp
  rw [sub_mul,sub_mul,sub_mul,mul_assoc,mul_assoc (2*(h*r)+a/(1-a)),div_mul_cancel₀ _ hz.ne',
      div_mul_cancel₀ _ hz.ne',div_mul_cancel₀ _ hz.ne']
  linarith

end Branching.Program.Paper.ClockProof.Model
end
