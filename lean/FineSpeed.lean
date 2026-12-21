import OctaveGrid

/-! Time increases additively in v. Its cube counts the steps. -/
noncomputable section
namespace Branching.Program.Paper.ClockProof
open Real

def speed : ℕ → ℝ
  | 0 => 4096
  | i+1 => speed i + 1/(speed i)^2

def instant (K : ℝ) (i : ℕ) := (speed i + 8)/(131072*K)

theorem speed_hi (i : ℕ) : 4096 ≤ speed i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [speed]
    exact ih.trans (le_add_of_nonneg_right (by positivity))

theorem speed_bounds (i : ℕ) :
    3*(i:ℝ) ≤ (speed i)^3 ∧ (speed i)^3 ≤ 4096^3 + 7*(i:ℝ) := by
  induction i with
  | zero => norm_num [speed]
  | succ i ih =>
    let v := speed i
    have p : 1 ≤ v := by unfold v; linarith [speed_hi i]
    have h : 0 < v := by linarith
    have u : 1/v ≤ 1 := by rw [div_le_iff₀ h]; linarith
    have w : 0 ≤ 1/v := by positivity
    have e : (speed (i+1))^3 = (speed i)^3 + 3 + 3*(1/v)^3 + (1/v)^6 := by
      rw [speed]
      change (v + 1/v^2)^3 = v^3 + 3 + 3*(1/v)^3 + (1/v)^6
      field_simp
      ring
    rw [e,Nat.cast_succ]
    constructor
    · linarith [ih.1,pow_nonneg w 3,pow_nonneg w 6]
    · linarith [ih.2,pow_le_pow_left₀ w u 3,pow_le_pow_left₀ w u 6]

theorem speed_cap {B : ℕ} (h : 4096 ≤ B) {i : ℕ} (hi : i ≤ B^3) :
    speed i ≤ 2*(B:ℝ) := by
  have bb : (4096:ℝ) ≤ B := by exact_mod_cast h
  have ii : (i:ℝ) ≤ (B:ℝ)^3 := by exact_mod_cast hi
  by_contra! bad
  have e := pow_lt_pow_left₀ bad (by positivity) (by decide : 3 ≠ 0)
  linarith [(speed_bounds i).2,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4096) bb 3]

def distance (H : ℕ) := 131072*H*⌈log (2*(H:ℝ))⌉₊

theorem distance_ge {H : ℕ} (hh : 2^360 ≤ H) : H ≤ distance H := by
  have le : (1:ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H by omega)
  have hl : 0 < log (2*(H:ℝ)) := log_pos (by linarith)
  have hu : 1 ≤ ⌈log (2*(H:ℝ))⌉₊ := Nat.ceil_pos.mpr hl
  unfold distance
  exact le_trans (by omega : H ≤ 131072*H) (Nat.le_mul_of_pos_right _ hu)

theorem instant_finish {H B : ℕ} (hh : 2^360 ≤ H) (hb : B = distance H) :
    2*exp (-instant H (B^3)) ≤ 1/(H:ℝ) := by
  have hp : 0 < (H:ℝ) := by exact_mod_cast (show 0 < H by omega)
  have v : (B:ℝ) ≤ speed (B^3) := by
    by_contra! bad
    have y := (speed_bounds (B^3)).1
    rw [Nat.cast_pow] at y
    linarith [pow_lt_pow_left₀ bad (by linarith [speed_hi (B^3)]) (by decide : 3 ≠ 0),
      show (0:ℝ) ≤ (B:ℝ)^3 by positivity]
  have e : log (2*(H:ℝ)) ≤ instant H (B^3) := by
    apply (le_div_iff₀ (by positivity : 0 < 131072*(H:ℝ))).mpr
    apply le_trans _ (v.trans (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 8)))
    rw [hb,distance,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)
  rw [exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) hp,one_mul]
  exact (log_le_iff_le_exp (by positivity)).mp e

end Branching.Program.Paper.ClockProof
