import ChargeRecovery
import CellAPI

noncomputable section
namespace Branching.Program.Paper.Encoded.HarmonicBound
open Finset Witness TraceBias Real Filter Coding Reconstruction
open scoped Classical Topology

/-- Minimum number of unordered two-coordinate changes in the large-cell case. -/
def gain (q : ℕ) : ℝ := min ((logb 2 q)^2/4) (√(q:ℝ)-1)

theorem gain_pos {q : ℕ} (h : 1 < q) : 0 < gain q := by
  have h' : (1:ℝ) < q := by exact_mod_cast h
  have l : 0 < logb 2 q := logb_pos (by norm_num) h'
  exact lt_min (by positivity) (sub_pos.mpr (by nlinarith [sq_sqrt (show (0:ℝ) ≤ q by positivity),sqrt_nonneg (q:ℝ)]))

variable {I : Type} [Fintype I]
omit [Fintype I] in
theorem bits_le (m : I → ℕ) (hm : ∀ i, 0 < m i) (s : Finset I) :
    logb 2 (∏ i ∈ s, (m i : ℝ)) ≤ ∑ i ∈ s, ((m i - 1 : ℕ) : ℝ) := by
  rw [logb_prod _ _ (fun i _ ↦ by exact_mod_cast (hm i).ne')]
  apply sum_le_sum
  intro i _
  have d : m i ≤ 2^(m i-1) := by
    have := hm i
    have z : m i-1 < 2^(m i-1) := Nat.lt_two_pow_self
    omega
  have r := (logb_le_logb (b:=2) (by norm_num) (Nat.cast_pos.mpr (hm i))
    (by positivity : (0:ℝ) < 2^(m i-1))).mpr (by exact_mod_cast d)
  rwa [logb_pow,show logb 2 2 = 1 from div_self (log_pos (by norm_num)).ne',mul_one] at r

theorem pair_weight {q : ℕ} (hq : 1 < q) (m : I → ℕ)
    (hm : ∀ i, 0 < m i) (cap : ∀ i, m i ≤ q) (large : q < ∏ i, m i) :
    2 * gain q ≤ ∑ i, ∑ j ∈ univ.erase i, (((m i - 1 : ℕ) : ℝ) * (m j - 1 : ℕ)) := by
  let a := fun i ↦ ((m i - 1 : ℕ) : ℝ)
  let b := fun i ↦ ∑ j ∈ univ.erase i, a j
  have an : ∀ i, 0 ≤ a i := fun _ ↦ Nat.cast_nonneg _
  have bn : ∀ i, 0 ≤ b i := fun _ ↦ sum_nonneg (fun j _ ↦ an j)
  change _ ≤ ∑ i, ∑ j ∈ univ.erase i, a i * a j
  simp_rw [← mul_sum]
  change _ ≤ ∑ i, a i * b i
  have qr : (1:ℝ) < q := by exact_mod_cast hq
  have lg := logb_pos (by norm_num : (1:ℝ) < 2) qr
  have lt : (q:ℝ) < ∏ i, (m i:ℝ) := by exact_mod_cast large
  have q0 : (0:ℝ) < q := by linarith
  by_cases small : ∀ i, (m i:ℝ) ≤ √(q:ℝ)
  · have t := ((logb_le_logb (b:=2) (by norm_num) q0 (q0.trans lt)).mpr lt.le).trans
      (bits_le m hm univ)
    have r (i : I) : logb 2 q / 2 ≤ b i := by
      have l : √(q:ℝ) ≤ ∏ j ∈ univ.erase i, (m j:ℝ) := by
        rw [← mul_prod_erase _ _ (mem_univ i)] at lt
        by_contra! z
        have y := mul_le_mul (small i) z.le (by positivity) (sqrt_nonneg _)
        rw [mul_self_sqrt q0.le] at y
        linarith
      have e := ((logb_le_logb (b:=2) (by norm_num) (sqrt_pos.mpr q0)
        ((sqrt_pos.mpr q0).trans_le l)).mpr l).trans (bits_le m hm (univ.erase i))
      rwa [logb,log_sqrt q0.le,div_right_comm,← logb] at e
    refine le_trans ?_ (sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (r i) (an i)))
    rw [← sum_mul]
    have h : logb 2 q ≤ ∑ i, a i := t
    nlinarith [min_le_left ((logb 2 q)^2/4) (√(q:ℝ)-1),show gain q ≤ (logb 2 q)^2/4 from min_le_left _ _]
  · push Not at small
    obtain ⟨i,h⟩ := small
    obtain ⟨j,hj,v⟩ : ∃ j ∈ univ.erase i, 1 < m j := by
      by_contra! z
      rw [← mul_prod_erase _ _ (mem_univ i)] at large
      have y : ∏ j ∈ univ.erase i, m j ≤ 1 := prod_le_one z
      exact large.not_ge ((Nat.mul_le_mul (cap i) y).trans (by simp))
    have ne := (mem_erase.mp hj).1
    have u : 1 ≤ a j := by unfold a; exact_mod_cast (show 1 ≤ m j - 1 by omega)
    have w : gain q ≤ a i := by
      apply (min_le_right _ _).trans
      unfold a
      rw [Nat.cast_sub (hm i),Nat.cast_one]
      exact sub_le_sub_right h.le _
    have ij : a j ≤ b i := single_le_sum (f:=a) (fun k _ ↦ an k) hj
    have ji : a i ≤ b j := single_le_sum (f:=a) (fun k _ ↦ an k) (mem_erase.mpr ⟨ne.symm,mem_univ _⟩)
    rw [← sum_erase_add _ _ (mem_univ i)]
    have r := single_le_sum (f:=fun k ↦ a k * b k) (fun k _ ↦ mul_nonneg (an k) (bn k)) hj
    nlinarith [mul_le_mul_of_nonneg_left (u.trans ij) (an i),mul_le_mul u ji (an i) (an j)]

end Branching.Program.Paper.Encoded.HarmonicBound
end
