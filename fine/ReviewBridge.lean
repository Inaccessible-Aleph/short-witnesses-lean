import OctaveGrid

/- Referee checks for the older fixed-size-mask argument.
   These are the numerical bridge and the finite induction. The entropy
   inequality on the slice is a hypothesis here, as in Section 9.3. -/
noncomputable section
namespace RefereeBridge
open Real Branching.Program Branching.Program.Paper.ClockProof

theorem any_grid {m : ℕ} (F : ℕ → ℝ) (init : 1/2 ≤ F 0)
    (step : ∀ i, i < m → F i - F (i+1) ≤
      3/5 * F i + 3/log 2 * exp (-(9*(64+(i:ℝ))/8)) + exp (-(64+(i:ℝ)))/128) :
    ∀ i, i ≤ m → exp (-(64+(i:ℝ))) ≤ F i := by
  intro i bound
  induction i with
  | zero => simpa using small_start.trans init
  | succ i ih =>
    rw [Nat.cast_succ,← add_assoc]
    exact retain_fast (y:=64+(i:ℝ)) (by simp) (ih (by omega)) (step i bound)

theorem old_stop {H : ℝ} (large : 2^20 ≤ H) {m : ℕ} (count : (m:ℝ) = H^150) :
    2*exp (-rapidTime H m) ≤ 1/H := by
  have hp : 0 < H := lt_of_lt_of_le (by positivity) large
  have high := log_le_log (by positivity) large
  rw [log_pow] at high
  have hl := Strong.half_two
  have lb := log_le_log (pow_pos hp 150) (show H^150 ≤ (64:ℝ)+m by rw [count]; linarith)
  rw [log_pow] at lb
  have le := log_le_log (show (0:ℝ)<20 by norm_num) (show (20:ℝ) ≤ 2^5 by norm_num)
  rw [log_pow] at le
  have u : log 64 = 6*log 2 := by
    rw [show (64:ℝ) = 2^6 by norm_num,log_pow]; norm_num
  have lh : log (2*H) = log 2 + log H := log_mul (by norm_num) hp.ne'
  norm_num at high lb le
  have v : 0 < log (2*H) := by linarith
  have a := log_le_sub_one_of_pos v
  obtain ⟨pos,b⟩ := grid_growth hp m
  rw [one_div,log_inv,log_mul (by norm_num) hp.ne'] at b
  have stop : log (2*H) ≤ rapidTime H m := (log_le_log_iff v pos).mp (by linarith)
  rw [exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) hp,one_mul]
  exact (log_le_iff_le_exp (by positivity)).mp stop

theorem old_slack {p w : ℝ} (slots : 64 ≤ p) (weight : (2:ℝ)^(-p/8) ≤ w) :
    66*(2:ℝ)^(-p/2) ≤ w/128 := by
  have power : (66:ℝ)*128 ≤ (2:ℝ)^(3*p/8) := by
    have h := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
      (show ((14:ℕ):ℝ) ≤ 3*p/8 by norm_num;linarith)
    rw [rpow_natCast] at h
    exact le_trans (by norm_num) h
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<128)).mpr
  calc
    _ = (66*128) * (2:ℝ)^(-p/2) := by ring
    _ ≤ (2:ℝ)^(3*p/8) * 2^(-p/2) := mul_le_mul_of_nonneg_right power (by positivity)
    _ = (2:ℝ)^(-p/8) := by rw [← rpow_add (by norm_num : (0:ℝ)<2)]; ring_nf
    _ ≤ w := weight
#print axioms any_grid
#print axioms old_stop
#print axioms old_slack
end RefereeBridge
end
