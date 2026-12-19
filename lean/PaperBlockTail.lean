import PaperSurvivors

noncomputable section
namespace Branching.Program.Paper.Read
open Finset Real
open scoped Classical
variable {I K : Type} {M n l k e : ℕ}

/-- One color per segment. False is red. -/
def paint : Law Bool where
  w a := if a then 1/4 else 3/4
  nn a := by cases a <;> norm_num
  norm := by simp; norm_num

theorem weight (b : Bool) (r : ℕ) :
    ((2:ℝ)^(if b then 2*r else 5*r))⁻¹ ≤
      paint.w b ^ (if b then r else 12*r) := by
  cases b
  · simp only [Bool.false_eq_true,ite_false,paint,pow_mul,← inv_pow]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  · simp only [ite_true,paint,pow_mul,← inv_pow]
    norm_num

theorem ratio (hm : 0 < M) (hl : 0 < l)
    (slack : e+k ≤ 2*l+18) (budget : M*2^(2*l) ≤ 4*l*n)
    {μ : ℝ} (lo : n * ((2:ℝ)^e)⁻¹ ≤ μ) :
    (2:ℝ)^k/2^20/l ≤ μ/M := by
  have a : (M:ℝ)*2^(2*l) ≤ 4*l*n := by exact_mod_cast budget
  have b := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) slack
  rw [pow_add,pow_add] at b
  have c : (M:ℝ)*2^e*2^k ≤ (4*l*n:ℝ)*2^18 := by
    rw [mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg _))
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right a (by positivity))
  apply le_trans _ (div_le_div_of_nonneg_right lo (Nat.cast_nonneg _))
  field_simp
  nlinarith

/-- A.2 with the floor in the high threshold. d records distinct visits per segment.
Only the number of segments, their length bound and the total charge enter. -/
theorem block_tail (s : Finset I) (segs : List K) (nd : segs.Nodup)
    (d : K → Finset I) (b : Bool) (r : ℕ)
    (hm : 0 < M) (hl : 0 < l)
    (size : n ≤ s.card) (cap : ∀ j ∈ segs, (d j).card ≤ M)
    (reads : ∑ j ∈ segs.toFinset, (d j).card ≤ s.card*(if b then r else 12*r))
    (exponent : e = if b then 2*r else 5*r)
    (slack : e+k ≤ 2*l+18) (budget : M*2^(2*l) ≤ 4*l*n) :
    let H := total s (survives b d segs)
    let law := E (fun _ ↦ paint) segs (fun _ ↦ false)
    let μ := law H
    s.card * ((2:ℝ)^e)⁻¹ ≤ μ ∧ (2:ℝ)^k/2^20/l ≤ μ/M ∧
    law (fun y ↦ if H y < ((s.card / 2^(e+2) : ℕ):ℝ) then 1 else 0) ≤
      exp (-(1/2-exp (-1))*((2:ℝ)^k/2^20/l)) := by
  intro H law μ
  have lo : s.card * ((2:ℝ)^e)⁻¹ ≤ μ := by
    apply le_trans _ (mean_lower paint b d s segs nd (fun _ ↦ false)
      (by cases b <;> norm_num [paint]) _ reads)
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [exponent]
    exact weight b r
  have rate := ratio hm hl slack budget ((mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr size) (by positivity : 0 ≤ ((2:ℝ)^e)⁻¹)).trans lo)
  refine ⟨lo,rate,?_⟩
  have lim : ((s.card / 2^(e+2) : ℕ):ℝ) ≤ μ/2 := by
    have h : ((s.card / 2^(e+2) : ℕ):ℝ) * 2^(e+2) ≤ s.card := by
      exact_mod_cast Nat.div_mul_le_self s.card (2^(e+2))
    rw [pow_add (2:ℝ)] at h
    refine le_trans ?_ (div_le_div_of_nonneg_right lo (by norm_num))
    field_simp
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (s.card/2^(e+2))) (by positivity : (0:ℝ) ≤ 2^e)]
  refine le_trans ?_ ((color_tail paint b d hm s segs cap (fun _ ↦ false)).trans ?_)
  · apply mono
    intro y
    change (if H y < _ then (1:ℝ) else 0) ≤ (if H y < μ/2 then 1 else 0)
    split_ifs <;> linarith
  · have c : 0 ≤ 1/2-exp (-1) := by
      rw [exp_neg,← one_div]
      exact sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num)
        (by linarith [add_one_le_exp 1]))
    change exp (-(1/2-exp (-1))*μ/M) ≤ _
    rw [mul_div_assoc]
    exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left rate (neg_nonpos.mpr c))

end Branching.Program.Paper.Read
