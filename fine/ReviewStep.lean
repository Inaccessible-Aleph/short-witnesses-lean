import OctaveGrid

/- Numerical stress test of the grid in Section 8.3. No graph theorem is
   asserted in this file. Logarithms and costs are as in OctaveGrid. -/
noncomputable section
namespace RefereeSchedule
open Real Branching.Program Branching.Program.Paper.ClockProof

theorem log_step {y : ℝ} (p : 0 < y) :
    (2/9:ℝ)*(log (y+1/8)-log y) ≤ log (1+1/(36*y)) := by
  let d := 1+1/(36*y)
  have pd : 0 < d := by unfold d; positivity
  have a := log_le_sub_one_of_pos (show 0 < ((y+1/8)/y)/d by positivity)
  have b := log_le_sub_one_of_pos (inv_pos.mpr pd)
  rw [log_div (by positivity) pd.ne',log_div (by positivity) p.ne'] at a
  rw [log_inv] at b
  have z : (2/9:ℝ)*(((y+1/8)/y)/d-1) + (7/9:ℝ)*(d⁻¹-1) = 0 := by
    field_simp
    unfold d
    field_simp
    ring
  change _ ≤ log d
  linarith

theorem budget {s y : ℝ} (p : 0 < s) (q : 0 < y) :
    2 * (s/(36*y) * (33*y/(16*s))) = 11/96 ∧
      -(s*(33*y/(16*s)))/2 = -(33*y/32) := by
  constructor <;> field_simp <;> ring

theorem propagate {y f g : ℝ} (p : 320 ≤ y) (q : exp (-y) ≤ f)
    (cost : f-g ≤ 11/96*f + 3/log 2*exp (-(33*y/32)) + exp (-y)/1024) :
    exp (-(y + 1/8)) ≤ g := by
  have hl := Strong.half_two
  have le6 : 3/log 2 ≤ 6 := (div_le_iff₀ (by linarith : 0 < log 2)).mpr (by linarith)
  have big : (6144:ℝ) ≤ exp 10 := by
    have a := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤21/8) e_lower 10
    rw [← exp_nat_mul, show (↑(10:ℕ):ℝ)*1 = 10 by norm_num] at a
    exact le_trans (by norm_num) a
  have heavy := exp_le_exp.mpr (show -(33*y/32) ≤ -y-10 by linarith)
  rw [exp_sub] at heavy
  have h := mul_le_mul le6
    (heavy.trans (div_le_div_of_nonneg_left (exp_pos _).le (by norm_num) big))
    (exp_pos _).le (by norm_num : (0:ℝ) ≤ 6)
  have e := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/64 + 1)
    (add_one_le_exp ((1:ℝ)/64)) 8
  rw [← exp_nat_mul,show (↑(8:ℕ):ℝ)*(1/64) = 1/8 by norm_num] at e
  have u := div_le_div_of_nonneg_left (exp_pos (-y)).le (by norm_num :
    (0:ℝ) < (1/64+1)^8) e
  rw [show -(y+1/8) = -y - 1/8 by ring,exp_sub]
  have v : exp (-y) / exp (1/8) ≤ 8834/10000 * exp (-y) := by
    apply u.trans
    rw [div_eq_mul_inv, mul_comm]
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    norm_num
  linarith only [v, h, cost, q, exp_pos (-y)]

def fast (H : ℝ) : ℕ → ℝ
  | 0 => 1/(20*H)
  | i+1 => fast H i * (1+1/(36*(320+(i:ℝ)/8)))

theorem progress {H : ℝ} (hp : 0 < H) (k : ℕ) :
    0 < fast H k ∧ log (1/(20*H)) + 2/9*(log (320+k/8) - log 320) ≤ log (fast H k) := by
  induction k with
  | zero => simp [fast,hp]
  | succ i ih =>
    rw [fast,log_mul ih.1.ne' (by positivity),Nat.cast_succ,
        show (320:ℝ)+(i+1)/8 = 320+i/8+1/8 by ring]
    have pp := ih.1
    exact ⟨by positivity,by linarith [ih.2,log_step (show (0:ℝ)<320+(i:ℝ)/8 by positivity)]⟩

theorem finish {H : ℝ} (large : 2^360 ≤ H) {m : ℕ} (count : (m:ℝ) = H^5) :
    log (2*H) ≤ fast H m := by
  have hp : 0 < H := lt_of_lt_of_le (by positivity) large
  have high := log_le_log (by positivity) large
  rw [log_pow] at high
  have hl := Strong.half_two
  have ub := log_le_log (show (0:ℝ)<320 by norm_num) (show (320:ℝ) ≤ 2^9 by norm_num)
  have lb := log_le_log (show 0 < H^5 / 2^3 by positivity)
    (show H^5 / 2^3 ≤ (320:ℝ)+m/8 by rw [count]; linarith)
  rw [log_div (by positivity) (by positivity),log_pow,log_pow] at lb
  rw [log_pow] at ub
  have le := log_le_log (show (0:ℝ)<20 by norm_num) (show (20:ℝ) ≤ 2^5 by norm_num)
  rw [log_pow] at le
  have lh : log (2*H) = log 2 + log H := log_mul (by norm_num) hp.ne'
  norm_num at high lb ub le
  have v : 0 < log (2*H) := by linarith
  have a := log_le_sub_one_of_pos (show 0 < log (2*H)/20 by positivity)
  rw [log_div v.ne' (by norm_num)] at a
  obtain ⟨pos,b⟩ := progress hp m
  rw [one_div,log_inv,log_mul (by norm_num) hp.ne'] at b
  exact (log_le_log_iff v pos).mp (by linarith)

#print axioms log_step
#print axioms budget
#print axioms propagate
#print axioms progress
#print axioms finish
end RefereeSchedule
end
