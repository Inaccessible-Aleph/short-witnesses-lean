import ContinuousClock

/-! The distance penalty can be logarithmic in the inverse entropy rate. -/
noncomputable section
namespace Disclosure
open Real Finset

theorem logDistance {u : ℕ} {t lam : ℝ} {C : ℝ} (pos : 0 < C) (p : exp (-C) ≤ lam/4) (ht : 0 ≤ t) (hl : 0 < lam)
    (large : 4 ≤ lam*(u*t)) (J : Finset ℕ) (P : ℕ → ℝ)
    (cut : ∀ j ∈ J, (j:ℝ) ≤ 2*(u*t)) (cap : ∀ j ∈ J, P j ≤ 1)
    (lower : exp (lam*(u*t)) - 1 ≤
      ∑ j ∈ J, (u.choose j : ℝ)*t^j*P j) :
    ∃ j ∈ J, (lam/(4*C))*(u*t) ≤ (j:ℝ) ∧ (j:ℝ) ≤ 2*(u*t) ∧
      exp (-C*j) ≤ P j := by
  let a := lam*(u*t)/4
  have aa : 1 ≤ a := by unfold a; linarith
  by_contra bad
  have point (j : ℕ) (hj : j ∈ J) : P j ≤ exp (a + -C*j) := by
    by_cases wt : (lam/(4*C))*(u*t) ≤ (j:ℝ)
    · have small : P j < exp (-C*j) := lt_of_not_ge fun h ↦
        bad ⟨j,hj,wt,cut j hj,h⟩
      exact small.le.trans (exp_le_exp.mpr (by linarith))
    · have b := mul_lt_mul_of_pos_left (lt_of_not_ge wt) pos
      rw [show C*(lam/(4*C)*(u*t)) = a by unfold a; field_simp] at b
      exact (cap j hj).trans (one_le_exp_iff.mpr (by linarith))
  let f := fun j : ℕ ↦ (t*exp (-C))^j * 1^(u-j) * (u.choose j : ℝ)
  have single : ∀ j ∈ J, (u.choose j : ℝ)*t^j*P j ≤ exp a*f j := by
    intro j hj
    have h := point j hj
    rw [exp_add,mul_comm (-C),exp_nat_mul] at h
    have e := mul_le_mul_of_nonneg_left h (show 0 ≤ (u.choose j : ℝ)*t^j by positivity)
    unfold f
    rw [mul_pow,one_pow]
    linarith
  have rest : ∑ j ∈ J, f j ≤ (t*exp (-C)+1)^u := by
    rw [add_pow]
    have h : ∑ j ∈ J, f j = ∑ j ∈ J ∩ range (u+1), f j := by
      apply (sum_subset inter_subset_left ?_).symm
      intro j hj n
      have v : u < j := by
        simp [hj] at n
        omega
      simp [f,Nat.choose_eq_zero_of_lt v]
    rw [h]
    exact sum_le_sum_of_subset_of_nonneg inter_subset_right (fun i _ _ ↦ by positivity)
  have y := pow_le_pow_left₀ (show 0 ≤ t*exp (-C)+1 by positivity)
    (add_one_le_exp (t*exp (-C))) u
  rw [← exp_nat_mul] at y
  have e : (u:ℝ)*(t*exp (-C)) ≤ a := by
    unfold a
    linarith [mul_le_mul_of_nonneg_left p (show 0 ≤ (u:ℝ)*t by positivity)]
  have top := rest.trans (y.trans (exp_le_exp.mpr e))
  have mass := lower.trans (sum_le_sum single)
  rw [← mul_sum] at mass
  have eq : exp (lam*(u*t)) = exp (2*a)*exp (2*a) := by
    rw [← exp_add]; congr 1; unfold a; ring
  have b := mass.trans (mul_le_mul_of_nonneg_left top (exp_pos a).le)
  rw [eq,← exp_add a a,← two_mul] at b
  nlinarith [add_one_le_exp (2*a)]


end Disclosure
namespace Branching.Program.ClockEntropy.Model
open Finset Real Ordered History
open scoped Classical
variable {n p : ℕ} (M : Model n p) {t w δ s : ℝ}

theorem logExtraction {C : ℝ} (pos : 0 < C) (penalty : exp (-C) ≤ rate w/4) (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : t ≤ 1) (hd : 0 < δ)
    (m : 0 < M.size t) (hw : 0 < w)
    (large : 8 ≤ M.size t*w) (big : 4 ≤ rate w*M.size t)
    (many : 16 ≤ δ^2*p*w)
    (endtime : 2*exp (-s) ≤ δ) (ent : w ≤ M.F s t) :
    ∃ (B : List (Fin p)) (j : ℕ), (B.toFinset.card:ℝ) ≤ δ*p ∧
      j ≤ M.U.card ∧ rate w/(4*C)*M.size t ≤ j ∧ (j:ℝ) ≤ 2*M.size t ∧
      exp (-C*j) ≤ M.probability B j := by
  obtain ⟨B,b,low⟩ := M.truncate hs ht hu hd m large many endtime ent
  have a := (M.cutoff_jensen ht hu B low).trans (M.class_count B ht hu)
  have l := Real.log_pos (show (1:ℝ)<2 by norm_num)
  have r : 0 < rate w := by unfold rate; positivity
  have le (j) (hj : j ∈ M.J t) : j ≤ M.U.card :=
    Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hj).1)
  have h := Disclosure.logDistance (u:=M.U.card) pos penalty ht r big (M.J t) (M.probability B)
    (fun _ h ↦ (mem_filter.mp h).2) (fun j h ↦ M.prob_cap B (le j h))
    (by rw [sub_le_iff_le_add,add_comm]; exact a)
  obtain ⟨j,hj,c,d,e⟩ := h
  exact ⟨B,j,b,le j hj,c,d,e⟩

end Branching.Program.ClockEntropy.Model

end
