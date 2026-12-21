import PrefixCubes

noncomputable section
namespace Branching.Program.Paper.Encoded.HarmonicBound.Separation
open Finset Witness TraceBias Real Filter Coding Reconstruction
open scoped Classical Topology

set_option maxHeartbeats 1300000

/-- Exponential weight of the number of bits saved at a symbol. -/
def moment (w q : ℕ) (b : ℕ → ℕ) (s : ℝ) :=
  ∑ x ∈ range q, (2:ℝ)^(s*((w:ℝ)-b x))

theorem moment_join (w q : ℕ) (b : ℕ → ℕ) (s : ℝ) :
    moment (w+1) (2^w+q) (join w b) s = (2:ℝ)^w * 2^s + moment w q b s := by
  unfold moment
  rw [sum_range_add]
  congr 1
  · calc
      _ = ∑ _x ∈ range (2^w), (2:ℝ)^s := by
        apply sum_congr rfl
        intro i hi
        rw [join,ite_eq_left (mem_range.mp hi)]
        congr 1
        push_cast
        ring
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; push_cast; rfl
  · apply sum_congr rfl
    intro i _
    rw [join,ite_eq_right (by omega : ¬ 2^w+i < 2^w),Nat.add_sub_cancel_left]
    congr 1
    push_cast
    ring

theorem moment_shift (w q : ℕ) (b : ℕ → ℕ) :
    moment (w+1) q b 1 = 2*moment w q b 1 := by
  unfold moment
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [show (1:ℝ)*(((w+1:ℕ):ℝ)-b i)=1+1*((w:ℝ)-b i) by push_cast; ring,
    rpow_add (by norm_num : (0:ℝ)<2),rpow_one]

theorem two_power_le (s : ℝ) (su : s ≤ 2) : (2:ℝ)^s ≤ 4 := by
  exact (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) su).trans (by norm_num)

/-- If the omitted suffix is at least half the interval, the first moment
already gives the required estimate at higher exponents. -/
theorem shallow {w q : ℕ} {b : ℕ → ℕ} (one : moment w q b 1 ≤ 2 * (2:ℝ)^w)
    (s t : ℝ) (sl : 1 ≤ s) (su : s ≤ 2) (h : (w:ℝ) ≤ t+1) :
    moment w q b s ≤ 4*(2:ℝ)^w + 8*(2:ℝ)^(s*t) := by
  let a := (2:ℝ)^((s-1)*(w:ℝ))
  have v : moment w q b s ≤ a * moment w q b 1 := by
    unfold moment
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    unfold a
    rw [← rpow_add (by norm_num : (0:ℝ)<2)]
    apply rpow_le_rpow_of_exponent_le (by norm_num)
    nlinarith [Nat.cast_nonneg (α:=ℝ) (b i)]
  have y : a*(2:ℝ)^w = (2:ℝ)^(s*w) := by
    unfold a
    rw [← rpow_natCast,← rpow_add (by norm_num : (0:ℝ)<2)]
    congr 1
    ring
  have z : (2:ℝ)^(s*w) ≤ 4*(2:ℝ)^(s*t) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (two_power_le s su) (by positivity))
    rw [← rpow_add (by norm_num : (0:ℝ)<2)]
    apply rpow_le_rpow_of_exponent_le (by norm_num)
    nlinarith
  have k := v.trans (mul_le_mul_of_nonneg_left one (by unfold a; positivity))
  rw [mul_left_comm, y] at k
  linarith [show 0 < (2:ℝ)^w by positivity]

def Profile (w q : ℕ) (b : ℕ → ℕ) : Prop :=
  FitsBits q b ∧ moment w q b 1 ≤ 2 * (2:ℝ)^w ∧
    ∀ s t : ℝ, 1 ≤ s → s ≤ 2 → (2:ℝ)^w ≤ q + 2^t →
      moment w q b s ≤ 4*(2:ℝ)^w + 8*(2:ℝ)^(s*t)

/-- Repeatedly split the legal interval at its top bit. The old suffix
at width w reappears with exactly the same deficit w-b and the same gap. -/
theorem profile (w q : ℕ) (cap : q ≤ 2^w) : ∃ b, Profile w q b := by
  induction w generalizing q with
  | zero =>
    refine ⟨fun _ ↦ 0,?_,?_,?_⟩
    · intro x hx S
      have h : x ∈ cylinder q x S := mem_filter.mpr ⟨mem_range.mpr hx,fun _ _ ↦ rfl⟩
      rw [pow_zero]
      exact (show 0 < 2^S.card*(cylinder q x S).card from
        Nat.mul_pos (by positivity) (card_pos.mpr ⟨_,h⟩))
    · simp [moment]
      exact_mod_cast (show q ≤ 2 by simp at cap; omega)
    · intro s t _ _ _
      have v : (q:ℝ) ≤ 1 := by exact_mod_cast (show q ≤ 1 by simpa using cap)
      simp [moment]
      linarith [show 0 < (2:ℝ)^(s*t) by positivity]
  | succ w ih =>
    rw [pow_succ] at cap
    by_cases sm : q ≤ 2^w
    · obtain ⟨b,fit,one,_⟩ := ih q sm
      have y : moment (w+1) q b 1 ≤ 2 * (2:ℝ)^(w+1) := by
        rw [moment_shift,pow_succ]
        linarith
      refine ⟨b,fit,y,?_⟩
      intro s t sl su gap
      apply shallow y s t sl su
      have h : (2:ℝ)^(w:ℝ) ≤ (2:ℝ)^t := by
        rw [pow_succ] at gap
        rw [rpow_natCast]
        linarith [show (q:ℝ) ≤ 2^w by exact_mod_cast sm]
      push_cast
      by_contra! bad
      exact h.not_gt (rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith))
    let g := q-2^w
    have ge : g ≤ 2^w := by unfold g; omega
    obtain ⟨b,fit,one,more⟩ := ih g ge
    rw [show q=2^w+g by unfold g; omega]
    refine ⟨join w b,join_fits ge fit,?_,?_⟩
    · rw [moment_join,rpow_one,pow_succ]
      linarith
    · intro s t sl su gap
      have g0 : (2:ℝ)^w ≤ g + 2^t := by
        rw [pow_succ] at gap
        push_cast at gap
        linarith
      rw [moment_join,pow_succ]
      linarith [more s t sl su g0,
        mul_le_mul_of_nonneg_left (two_power_le s su) (show 0 ≤ (2:ℝ)^w by positivity)]

end Branching.Program.Paper.Encoded.HarmonicBound.Separation
end
