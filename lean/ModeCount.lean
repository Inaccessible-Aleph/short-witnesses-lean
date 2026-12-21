import LogRoom
/-! The maximal term in the tilted binomial expansion. -/
noncomputable section
namespace Branching.Program.Paper.Encoded.Coding
open Finset Witness TraceBias Real Filter
open scoped Classical Topology

theorem lower_mode {b : ℝ} (bl : 0 < b) (bu : b < 1/2) (m : ℕ) :
    ∃ k ≤ m, (k:ℝ) ≤ b*m+1 ∧
      Hbits b*m + logb 2 (b/(1-b)) - logb 2 (m+1) ≤ logb 2 (m.choose k) := by
  let z := b/(1-b)
  have p : 0 < 1-b := by linarith
  have a : 0 < z := div_pos bl p
  have l : z ≤ 1 := (div_le_iff₀ p).mpr (by linarith)
  let f (j : ℕ) := (m.choose j:ℝ)*z^j
  obtain ⟨k,hk,u⟩ := exists_max_image (range (m+1)) f (by simp)
  have km : k ≤ m := by simpa using hk
  have d (j : ℕ) (hj : j ≤ m) :
      f (j+1) * (j+1) * (1-b) = f j * ((m:ℝ)-j) * b := by
    have e : (m.choose (j+1):ℝ)*(j+1) = (m.choose j:ℝ)*((m:ℝ)-j) := by
      rw [← Nat.cast_sub hj]
      exact_mod_cast Nat.choose_succ_right_eq m j
    have zz : z*(1-b) = b := div_mul_cancel₀ _ p.ne'
    unfold f
    rw [pow_succ]
    linear_combination z^j * (z*(1-b)) * e + (m.choose j:ℝ)*((m:ℝ)-j)*z^j * zz
  have posf (j : ℕ) (hj : j ≤ m) : 0 < f j :=
    mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hj)) (pow_pos a _)
  have upper : (k:ℝ) ≤ b*m+1 := by
    cases k with
    | zero => simp; positivity
    | succ j =>
      have h := u j (by simp; omega)
      have e := d j (by omega)
      have r := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ ((j:ℝ)+1)*(1-b))
      have t : (j:ℝ)+1 ≤ b*m + b := by
        apply le_of_mul_le_mul_left _ (posf j (by omega))
        linarith
      push_cast
      linarith
  have lower : b*m-1 ≤ (k:ℝ) := by
    by_cases v : k = m
    · subst k
      nlinarith [Nat.cast_nonneg (α:=ℝ) m]
    have h := u (k+1) (mem_range.mpr (by omega))
    have r := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ ((k:ℝ)+1)*(1-b))
    have t : b*m+b ≤ (k:ℝ)+1 := by
      apply le_of_mul_le_mul_left _ (posf k km)
      linarith [d k km]
    linarith
  have big : (z+1)^m ≤ ((m:ℝ)+1)*f k := by
    have e := sum_le_card_nsmul _ f _ u
    rw [card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at e
    rw [add_pow]
    simpa only [f,one_pow,mul_one,one_mul,mul_comm] using e
  have g := (logb_le_logb (by norm_num : (1:ℝ)<2) (by positivity)
    (mul_pos (by positivity) (posf k km))).mpr big
  have ck : 0 < (m.choose k:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos km)
  unfold f at g
  rw [logb_pow,logb_mul (by positivity) (by positivity),logb_mul ck.ne' (by positivity),logb_pow] at g
  have non : logb 2 z ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (log_nonpos a.le l) (log_nonneg (by norm_num))
  refine ⟨k,km,upper,?_⟩
  change (logb 2 (z+1) - b*logb 2 z)*m + logb 2 z - _ ≤ _
  linarith [mul_le_mul_of_nonpos_right lower non]

theorem interior {δ a : ℝ} (dl : 0 < δ) (du : δ ≤ 1/2) (ap : 0 < a) :
    ∃ b, 0 < b ∧ b < δ ∧ Hbits δ < Hbits b + a := by
  have p : 0 < 1-δ := by linarith
  have cont : ContinuousAt Hbits δ := by
    have f : ContinuousAt (fun x : ℝ ↦ x/(1-x)) δ :=
      continuousAt_id.div (continuousAt_const.sub continuousAt_id) p.ne'
    have g : ContinuousAt (fun x : ℝ ↦ x/(1-x)+1) δ := f.add continuousAt_const
    have u := (continuousAt_logb (b:=2) (by positivity : δ/(1-δ)+1 ≠ 0)).comp
      (f:=fun x : ℝ ↦ x/(1-x)+1) (x:=δ) g
    have v := (continuousAt_logb (b:=2) (by positivity : δ/(1-δ) ≠ 0)).comp
      (f:=fun x : ℝ ↦ x/(1-x)) (x:=δ) f
    exact u.sub (continuousAt_id.mul v)
  have h : ∀ᶠ x in 𝓝[<] δ, Hbits δ - a < Hbits x :=
    (cont.continuousWithinAt (s:=Set.Iio δ)).eventually (lt_mem_nhds (by linarith))
  obtain ⟨b,hb,l,r⟩ := (h.and (((lt_mem_nhds dl).filter_mono nhdsWithin_le_nhds).and
    self_mem_nhdsWithin)).exists
  exact ⟨b,l,r,by linarith⟩

end Branching.Program.Paper.Encoded.Coding
end
