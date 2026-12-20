import EncodedCount

noncomputable section
namespace Branching.Program.Paper.Encoded
open Real Finset

theorem polynomial (M T : ℕ) {z : ℝ} (lo : 0 ≤ z) (hi : z ≤ 1) :
    (patterns M T : ℝ) * z^T ≤ (2*z+1)^M := by
  rw [patterns,Nat.cast_sum,Finset.sum_mul,add_pow]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.succ_le_succ (min_le_right T M))) (fun _ _ _ ↦ by positivity))
  apply Finset.sum_le_sum
  intro k hk
  have l := (le_min_iff.mp (Nat.le_of_lt_succ (mem_range.mp hk))).1
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,one_pow,mul_one,mul_pow]
  calc
    _ ≤ (M.choose k:ℝ) * 2^k * z^k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one lo hi l) (by positivity)
    _ = _ := by ring

theorem estimate (M T k : ℕ) :
    (patterns M T:ℝ) ≤ (2:ℝ)^(4*(2:ℝ)^(-(k:ℝ))*M + k*(T:ℝ)) := by
  let z := (2:ℝ)^(-(k:ℝ))
  have p : 0 < z := by unfold z; positivity
  have b : z ≤ 1 := rpow_le_one_of_one_le_of_nonpos (by norm_num) (by simp)
  have a : 2*z+1 ≤ (2:ℝ)^(4*z) := by
    rw [rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [mul_le_mul_of_nonneg_right Strong.half_two p.le,add_one_le_exp (log 2*(4*z))]
  have m := (polynomial M T p.le b).trans (pow_le_pow_left₀ (by positivity) a M)
  rw [← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2) (4*z) M] at m
  have i : z^T = ((2:ℝ)^(k*(T:ℝ)))⁻¹ := by
    unfold z
    rw [← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),neg_mul,rpow_neg (by norm_num)]
  rw [i,← div_eq_mul_inv] at m
  rw [rpow_add (by norm_num : (0:ℝ)<2)]
  exact (div_le_iff₀ (by positivity)).mp m

theorem sparse (ε : ℝ) (ep : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ M T : ℕ, (T:ℝ) ≤ δ*M →
      (patterns M T:ℝ) ≤ (2:ℝ)^(ε*M) := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (8/ε) (by norm_num : (1:ℝ)<2)
  refine ⟨ε/(2*(k+1:ℝ)),by positivity,?_⟩
  intro M T t
  refine (estimate M T k).trans (rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  have e : 4*(2:ℝ)^(-(k:ℝ)) ≤ ε/2 := by
    rw [rpow_neg (by norm_num),rpow_natCast,← div_eq_mul_inv]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith [(div_lt_iff₀ ep).mp hk]
  rw [div_mul_eq_mul_div] at t
  have x := (le_div_iff₀ (by positivity : 0 < 2*(k+1:ℝ))).mp t
  linarith [mul_le_mul_of_nonneg_right e (Nat.cast_nonneg (α:=ℝ) M),Nat.cast_nonneg (α:=ℝ) T]

end Branching.Program.Paper.Encoded
end
