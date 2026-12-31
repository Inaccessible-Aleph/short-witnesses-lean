import LiteralSurplus

/-! Geometric summation in the two directions of the binary report channel. -/

noncomputable section
namespace Branching.Program.Protection
open Real Finset

/-- Likelihood weight of a report favoring the true symbol. -/
def R (i : ℕ) : ℝ := 32^i

/-- Likelihood weight of a report favoring the opposite symbol. -/
def S (L : ℝ) (i : ℕ) := (32/exp L)^i

/-- Sum a function of both likelihoods over signs and levels. -/
def mix (L : ℝ) (m : ℕ) (f : ℝ → ℝ → ℝ) :=
  ∑ j ∈ range (m+1), (f (R j) (S L j)+f (S L j) (R j))

/-- Normalizer of the finite report distribution. -/
def Z (L : ℝ) (m : ℕ) := ∑ j ∈ range (m+1), (R j + S L j)

/-- A favorable report has positive weight. -/
theorem rp (i : ℕ) : 0 < R i := by unfold R; positivity

/-- An unfavorable report has positive weight. -/
theorem sp' (L : ℝ) (i : ℕ) : 0 < S L i := by unfold S; positivity

set_option maxHeartbeats 1200000 in
/-- The neutral level alone gives at least unit normalizing mass. -/
theorem zp' (L : ℝ) (m : ℕ) : 1 ≤ Z L m := by
  unfold Z
  rw [sum_range_succ']
  have := sum_nonneg (s:=range m) (f:=fun i ↦ R (i+1)+S L (i+1))
    (fun i _ ↦ add_nonneg (rp _).le (sp' _ _).le)
  simp only [R,S,pow_zero] at *
  linarith

variable {d L z : ℝ}
namespace Ladder
variable (c : Ladder d L z)
include c

/-- The likelihood ratio between successive levels exceeds the required threshold. -/
theorem big : 1024 ≤ exp L := by linarith [c.large,add_one_le_exp L]

set_option maxHeartbeats 1200000 in
/-- Bound the total surplus for one symbol by its information and a boundary term. -/
theorem excess {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (m : ℕ) :
    mix L m (fun r s ↦ extra z (r*x) (s*y)) ≤
      16*d*mix L m (fun r s ↦ info (r*x) (s*y)) + 8*S L m*y := by
  let P := fun i ↦ extra z (R i*x) (S L i*y)
  let Q := fun i ↦ extra z (S L i*x) (R i*y)
  let I := fun i ↦ info (R i*x) (S L i*y)
  let J := fun i ↦ info (S L i*x) (R i*y)
  have h := c.dp
  have hI (i) : 0 ≤ I i := info_nn (mul_pos (rp i) hx) (mul_pos (sp' L i) hy)
  have hJ (i) : 0 ≤ J i := info_nn (mul_pos (sp' L i) hx) (mul_pos (rp i) hy)
  have hP (i) : 0 ≤ P i := extra_nn c.zp.le (mul_pos (rp i) hx) (mul_pos (sp' L i) hy)
  have hQ (i) : 0 ≤ Q i := extra_nn c.zp.le (mul_pos (sp' L i) hx) (mul_pos (rp i) hy)
  have up (i) : P i ≤ 4*d*I i + P (i+1)/4 := by
    apply c.move (mul_pos (rp i) hx) (mul_pos (sp' L i) hy)
      (mul_pos (rp _) hx) (mul_pos (sp' L _) hy)
    · rw [R,R,pow_succ]; exact le_of_eq (by ring)
    · rw [R,R,S,S,pow_succ,pow_succ]; apply le_of_eq; field_simp
  have down (i) : Q (i+1) ≤ 4*d*J (i+1) + Q i/4 := by
    apply c.move (mul_pos (sp' L _) hx) (mul_pos (rp _) hy)
      (mul_pos (sp' L i) hx) (mul_pos (rp _) hy)
    · have g := mul_le_mul_of_nonneg_left c.big (mul_pos (sp' L i) hx).le
      unfold S at *
      rw [pow_succ]
      field_simp
      first | exact c.big | linarith only [c.big,g]
    · rw [R,R,S,S,pow_succ,pow_succ]; apply le_of_eq; field_simp
  have u := sum_le_sum (s:=range m) (fun i _ ↦ up i)
  have b := sum_le_sum (s:=range m) (fun i _ ↦ down i)
  simp only [sum_add_distrib,← mul_sum,← sum_div] at u b
  have tail : P m ≤ 2*(S L m*y) :=
    extra_cap c.zp.le (by linarith [c.zl,c.small]) (mul_pos (rp _) hx) (mul_pos (sp' L _) hy)
  have e : Q 0 = P 0 := by simp [Q,P,R,S]
  have f : (∑ i ∈ range (m+1), P i) ≤
      4*d*(∑ i ∈ range (m+1), I i) + ((∑ i ∈ range (m+1), P i)-P 0)/4 + 2*S L m*y := by
    linarith only [sum_range_succ P m,sum_range_succ' P m,
      congrArg (fun a : ℝ ↦ d*a) (sum_range_succ I m),u,tail,mul_nonneg h.le (hI m)]
  have g : (∑ i ∈ range (m+1), Q i) ≤
      4*d*(∑ i ∈ range (m+1), J i) + (∑ i ∈ range (m+1), Q i)/4 + P 0 := by
    linarith only [sum_range_succ Q m,sum_range_succ' Q m,
      congrArg (fun a : ℝ ↦ d*a) (sum_range_succ' J m),b,e,mul_nonneg h.le (hJ 0),hQ m]
  have a : P 0 ≤ ∑ i ∈ range (m+1), P i :=
    single_le_sum (fun i _ ↦ hP i) (mem_range.mpr (Nat.succ_pos m))
  unfold mix
  rw [sum_add_distrib,sum_add_distrib]
  change (∑ i ∈ range (m+1), P i) + (∑ i ∈ range (m+1), Q i) ≤
    16*d*((∑ i ∈ range (m+1), I i)+(∑ i ∈ range (m+1), J i))+_
  linarith only [a,f,g,hP 0,mul_nonneg h.le (sum_nonneg (s:=range (m+1))
    (fun i _ ↦ hI i)),mul_nonneg h.le (sum_nonneg (s:=range (m+1))
    (fun i _ ↦ hJ i)),(mul_pos (sp' L m) hy).le]

end Ladder
end Branching.Program.Protection
end
