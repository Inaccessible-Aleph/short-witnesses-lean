import LinearBits

noncomputable section
namespace Branching.Program.Paper.Encoded.Coding
open Finset Witness TraceBias Real Filter
open scoped Classical Topology

theorem overhead {a : ℝ} (ha : 0 < a) :
    ∀ᶠ k : ℕ in atTop, logb 2 (k+1) ≤ a*k := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 1 (one_lt_rpow (by norm_num : (1:ℝ)<2) ha)
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),eventually_ge_atTop 1] with k b v
  simp only [pow_one] at b
  apply (logb_le_iff_le_rpow (by norm_num) (by positivity)).mpr
  rw [rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  have g : (1:ℝ) ≤ k := by exact_mod_cast v
  linarith [(div_lt_iff₀ (by positivity : (0:ℝ) < ((2:ℝ)^a)^k)).mp b]

theorem eventual_cost {a c : ℝ} (ha : 0 < a) :
    ∀ᶠ k : ℕ in atTop, c ≤ a*k := by
  filter_upwards [eventually_ge_atTop ⌈c/a⌉₊] with k hk
  rw [mul_comm]
  exact (div_le_iff₀ ha).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hk))

end Branching.Program.Paper.Encoded.Coding
end
