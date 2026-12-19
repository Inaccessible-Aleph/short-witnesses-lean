import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Precision rounding and the limiting coefficient

This file treats the ratio in the paper as a real number, including the change
from the denominator S + log₂(2/δ) to the integer denominator S + B.
-/

open Filter Real
open scoped Topology

noncomputable section
namespace Branching.Program.Paper

def precision (δ : ℝ) := ⌈logb 2 (20 / δ)⌉₊
def ratioReal (N S : ℕ) (δ : ℝ) := N / ((S : ℝ) + logb 2 (2 / δ))
def level (N S : ℕ) (δ : ℝ) := (N / (S + precision δ)).log2

private theorem two : (1 : ℝ) < 2 := by norm_num

theorem precision_bounds {δ : ℝ} (pos : 0 < δ) (unit : δ ≤ 1) :
    0 < precision δ ∧ 10 * ((2 : ℝ) ^ precision δ)⁻¹ ≤ δ / 2 ∧
    logb 2 (2 / δ) ≤ precision δ ∧ (precision δ : ℝ) ≤ 6 * logb 2 (2 / δ) := by
  have u : 2 ≤ 2 / δ := (le_div_iff₀ pos).2 (by linarith)
  have a : 1 ≤ logb 2 (2 / δ) := by
    simpa [logb_self_eq_one two] using logb_le_logb_of_le two (by norm_num : (0 : ℝ)<2) u
  have b := logb_le_logb_of_le two (by positivity : 0 < 2 / δ)
    (show 2 / δ ≤ 20 / δ from div_le_div_of_nonneg_right (by norm_num) pos.le)
  have c : logb 2 (20 / δ) ≤ 4 + logb 2 (2 / δ) := by
    have z := logb_le_logb_of_le two (by positivity : 0 < 20 / δ)
      (show 20 / δ ≤ 2^4 * (2 / δ) by field_simp; norm_num)
    rw [logb_mul (by norm_num) (by positivity),logb_pow,logb_self_eq_one two] at z
    norm_num at z
    exact z
  have v : logb 2 (20 / δ) ≤ (precision δ : ℝ) := Nat.le_ceil _
  have q := (logb_le_iff_le_rpow two (by positivity : 0 < 20 / δ)).mp v
  rw [Real.rpow_natCast] at q
  refine ⟨Nat.ceil_pos.mpr (by linarith), ?_, b.trans v, ?_⟩
  · rw [← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [(div_le_iff₀ pos).mp q]
  · have w : (precision δ : ℝ) < logb 2 (20 / δ) + 1 :=
      Nat.ceil_lt_add_one (by linarith)
    linarith

theorem level_bounds {N S : ℕ} {δ : ℝ} (pos : 0 < δ) (unit : δ ≤ 1)
    (r : 2 ≤ ratioReal N S δ) :
    (level N S δ : ℝ) ≤ logb 2 (ratioReal N S δ) ∧
    logb 2 (ratioReal N S δ) ≤ (level N S δ : ℝ) + 4 := by
  let L := level N S δ
  let D := (S : ℝ) + logb 2 (2 / δ)
  have ⟨hb,_,lo,hi⟩ := precision_bounds pos unit
  have u : 2 ≤ 2 / δ := (le_div_iff₀ pos).2 (by linarith)
  have hp : 0 < D := add_pos_of_nonneg_of_pos (by positivity)
    (logb_pos two (lt_of_lt_of_le two u))
  have d : 0 < S + precision δ := by omega
  have low : D ≤ ((S + precision δ : ℕ) : ℝ) := by
    push_cast
    exact add_le_add_right lo _
  have high : ((S + precision δ : ℕ) : ℝ) ≤ 8 * D := by
    unfold D
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) S, Nat.cast_nonneg (α:=ℝ) (precision δ)]
  have pr : 0 < ratioReal N S δ := by linarith
  constructor
  · by_cases h : N / (S + precision δ) = 0
    · simpa [level,h] using logb_nonneg two (show 1 ≤ ratioReal N S δ by linarith)
    have z : 2^L * (S + precision δ) ≤ N :=
      (Nat.le_div_iff_mul_le d).mp (Nat.log2_self_le h)
    have y : (2:ℝ)^L * ((S + precision δ : ℕ) : ℝ) ≤ N := by exact_mod_cast z
    rw [le_logb_iff_rpow_le two pr, Real.rpow_natCast]
    exact (le_div_iff₀ hp).2 ((mul_le_mul_of_nonneg_left low (by positivity : (0:ℝ) ≤ 2^L)).trans y)
  · have z : N < 2^(L+1) * (S + precision δ) :=
      (Nat.div_lt_iff_lt_mul d).mp Nat.lt_log2_self
    have y : (N : ℝ) < 2^(L+1) * ((S + precision δ : ℕ) : ℝ) := by exact_mod_cast z
    rw [logb_le_iff_le_rpow two pr, Real.rpow_add (by norm_num : (0:ℝ) < 2),
      Real.rpow_natCast, show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    refine (div_le_iff₀ hp).2 (y.le.trans ?_)
    exact (mul_le_mul_of_nonneg_left high (by positivity : (0:ℝ) ≤ 2^(L+1))).trans
      (by unfold L; rw [pow_succ]; exact le_of_eq (by ring))

theorem log_index {m : ℕ} {x : ℝ} (h : (m:ℝ) ≤ x) (hx : 1 ≤ x) :
    (m.log2 : ℝ) ≤ logb 2 x := by
  by_cases hm : m = 0
  · simpa [hm] using logb_nonneg two hx
  rw [le_logb_iff_rpow_le two (by linarith),Real.rpow_natCast]
  exact le_trans (by exact_mod_cast Nat.log2_self_le hm : (2:ℝ)^m.log2 ≤ m) h

/-- An explicit common lower-order term, with both logarithms to base two. -/
def overhead (R : ℝ) :=
  (3/50) * ((516 + 7 * logb 2 (logb 2 R)) / logb 2 R)

theorem overhead_zero : Tendsto overhead atTop (𝓝 0) := by
  have h := Real.tendsto_logb_atTop two
  have a : Tendsto (fun x : ℝ ↦ 1 / x) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero (𝕜 := ℝ)
  have b : Tendsto (fun x : ℝ ↦ logb 2 x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_logb_div_mul_add_atTop (b:=2) 1 0 1 one_ne_zero
  have z := (((a.const_mul 516).add (b.const_mul 7)).const_mul (3/50 : ℝ)).comp h
  convert z using 1
  · ext x
    simp only [overhead,Function.comp_apply]
    ring
  · norm_num

theorem leading {N S T : ℕ} {δ : ℝ} (pos : 0 < δ) (unit : δ ≤ 1)
    (r : 2 ≤ ratioReal N S δ)
    (lower : 3*N*level N S δ < 50*T + 3*N*(512+7*(level N S δ).log2)) :
    (3/50 - overhead (ratioReal N S δ)) * N * logb 2 (ratioReal N S δ) ≤ T := by
  let x := logb 2 (ratioReal N S δ)
  have hx : 1 ≤ x := by
    simpa [logb_self_eq_one two] using logb_le_logb_of_le two (by norm_num : (0:ℝ)<2) r
  have hp : 0 < x := by linarith
  obtain ⟨a,b⟩ := level_bounds pos unit r
  have c := log_index a hx
  have low : 3*(N:ℝ)*level N S δ <
      50*(T:ℝ)+3*N*(512+7*((level N S δ).log2:ℝ)) := by exact_mod_cast lower
  have h : (3/50 - overhead (ratioReal N S δ)) * N * x =
      (3/50) * N * (x - (516 + 7 * logb 2 x)) := by
    change (3/50 - 3/50 * ((516+7*logb 2 x)/x)) * N * x = _
    field_simp
  rw [show logb 2 (ratioReal N S δ) = x from rfl,h]
  have e : x - (516+7*logb 2 x) ≤ (level N S δ:ℝ) - (512+7*((level N S δ).log2:ℝ)) := by
    unfold x at *
    linarith
  linarith [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) N)]

end Branching.Program.Paper
