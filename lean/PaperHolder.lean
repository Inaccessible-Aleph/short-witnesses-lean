import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Finite product laws and the read-bounded Hölder inequality in Appendix A.2. -/
noncomputable section
namespace Branching.Program.Paper.Read
open Finset Real
open scoped Classical

variable {A I K : Type} [Fintype A] {M : ℕ}

structure Law (A : Type) [Fintype A] where
  w : A → ℝ
  nn : ∀ a, 0 ≤ w a
  norm : ∑ a, w a = 1

def Law.avg (p : Law A) (f : A → ℝ) := ∑ a, p.w a * f a

theorem Law.const (p : Law A) (c : ℝ) : p.avg (fun _ ↦ c) = c := by
  rw [avg, ← sum_mul, p.norm, one_mul]

theorem Law.nn_avg (p : Law A) {f : A → ℝ} (hf : ∀ a, 0 ≤ f a) : 0 ≤ p.avg f :=
  sum_nonneg fun a _ ↦ mul_nonneg (p.nn a) (hf a)

theorem padded (s : Finset I) (z : I → ℝ) (hz : ∀ i ∈ s, 0 ≤ z i)
    {r : ℝ} (hr : 0 ≤ r) (cap : (s.card:ℝ)*r ≤ 1) :
    ∏ i ∈ s, (z i)^r ≤ 1 - s.card*r + ∑ i ∈ s, r * z i := by
  let u : Option I → ℝ := fun i ↦ i.elim (1 - s.card*r) (fun _ ↦ r)
  let v : Option I → ℝ := fun i ↦ i.elim 1 z
  have h := Real.geom_mean_le_arith_mean_weighted (s.insertNone) u v
    (by rintro (_ | i) hi; exact sub_nonneg.mpr cap; exact hr)
    (by simp [sum_insertNone,u])
    (by rintro (_ | i) hi; exact zero_le_one; exact hz i (by simpa using hi))
  simpa [prod_insertNone,sum_insertNone,u,v] using h

/-- One integration. The estimate also works for atoms with zero mass. -/
theorem single (p : Law A) (s : Finset I) (f : I → A → ℝ)
    (hf : ∀ i ∈ s, ∀ a, 0 ≤ f i a) {r : ℝ} (hr : 0 < r)
    (cap : (s.card:ℝ)*r ≤ 1) :
    p.avg (fun a ↦ ∏ i ∈ s, (f i a)^r) ≤ ∏ i ∈ s, (p.avg (f i))^r := by
  by_cases h : ∀ i ∈ s, 0 < p.avg (f i)
  · let C := ∏ i ∈ s, (p.avg (f i))^r
    have cp : 0 < C := prod_pos fun i hi ↦ rpow_pos_of_pos (h i hi) _
    have u (a : A) : (∏ i ∈ s, (f i a)^r) / C ≤
        1 - s.card*r + ∑ i ∈ s, r * (f i a / p.avg (f i)) := by
      refine le_trans (le_of_eq ?_) (padded s (fun i ↦ f i a / p.avg (f i))
        (fun i hi ↦ div_nonneg (hf i hi a) (h i hi).le) hr.le cap)
      unfold C
      rw [← prod_div_distrib]
      exact prod_congr rfl fun i hi ↦ (Real.div_rpow (hf i hi a) (h i hi).le r).symm
    apply (div_le_one cp).mp
    rw [Law.avg, sum_div]
    simp_rw [mul_div_assoc]
    refine le_trans (sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (u a) (p.nn a)) ?_
    simp only [mul_add, mul_sum, sum_add_distrib]
    rw [← sum_mul, p.norm, one_mul,sum_comm]
    have term (i : I) (hi : i ∈ s) :
        ∑ a, p.w a * (r * (f i a / p.avg (f i))) = r := by
      simp_rw [mul_left_comm (p.w _) r, ← mul_div_assoc]
      rw [← sum_div,← mul_sum,mul_div_assoc]
      change r * (p.avg (f i) / p.avg (f i)) = r
      rw [div_self (h i hi).ne',mul_one]
    rw [sum_congr rfl term,sum_const,nsmul_eq_mul]
    linarith
  · push Not at h
    obtain ⟨i,hi,zero⟩ := h
    refine le_trans (b:=0) ?_ (prod_nonneg fun j hj ↦ rpow_nonneg (p.nn_avg (hf j hj)) _)
    apply sum_nonpos
    intro a _
    rcases (p.nn a).eq_or_lt with z|z
    · rw [← z,zero_mul]
    have b := single_le_sum (f:=fun b ↦ p.w b * f i b)
      (fun b _ ↦ mul_nonneg (p.nn b) (hf i hi b)) (mem_univ a)
    have q : f i a = 0 := le_antisymm
      (nonpos_of_mul_nonpos_right (b.trans zero) z) (hf i hi a)
    change p.w a * (∏ j ∈ s, (f j a)^r) ≤ 0
    rw [prod_eq_zero (f:=fun j ↦ (f j a)^r) hi (by simp [q,Real.zero_rpow hr.ne']),mul_zero]

end Branching.Program.Paper.Read
