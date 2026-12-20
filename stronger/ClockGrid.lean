import PaperContinuous
noncomputable section
namespace Branching.Program.Strong
open Paper Paper.ClockProof Real
variable {H m D p E N : ℕ}

theorem half_two : (1:ℝ)/2 ≤ log 2 := by
  have h := log_le_sub_one_of_pos (inv_pos.mpr (by norm_num : (0:ℝ)<2))
  rw [log_inv] at h
  linarith

theorem double_step {u : ℝ} (h : 1 ≤ u) :
    (log (u+1)-log u)/65 ≤ log (1+1/(64*u)) := by
  have hu : 0 < u := by linarith
  have e := log_le_sub_one_of_pos (show 0 < (u+1)/u by positivity)
  rw [log_div (by positivity) hu.ne'] at e
  have v := log_le_sub_one_of_pos (show 0 < (1+1/(64*u))⁻¹ by positivity)
  rw [log_inv] at v
  have z : ((u+1)/u-1)/65 ≤ 1-(1+1/(64*u))⁻¹ := by
    field_simp
    linarith
  linarith

theorem time_grid {s : ℝ} (hs : 0 < s) (k : ℕ) :
    0 < Clock.time s 64 k ∧
    log s + (log (64+k)-log 64)/65 ≤ log (Clock.time s 64 k) := by
  induction k with
  | zero => simp [Clock.time,hs]
  | succ k ih =>
    have pos := ih.1
    have eq : Clock.time s 64 (k+1) =
        Clock.time s 64 k*(1+1/(64*(64+k))) := by rw [Clock.time]; ring
    rw [eq,log_mul pos.ne' (by positivity),Nat.cast_succ,← add_assoc]
    exact ⟨by positivity,by linarith [ih.2,double_step (show (1:ℝ) ≤ 64+k by linarith [Nat.cast_nonneg (α:=ℝ) k])]⟩

theorem finish_grid (hH : 2^20 ≤ H) (hm : m = H^150) :
    2*exp (-Clock.time (1/(20*H)) 64 m) ≤ 1/(H:ℝ) := by
  have hh : (2:ℝ)^20 ≤ H := by exact_mod_cast hH
  have pos : 0 < (H:ℝ) := lt_of_lt_of_le (by positivity) hh
  have mp : 0 < (m:ℝ) := by rw [hm,Nat.cast_pow]; positivity
  have x := log_le_log (by positivity) hh
  have y := log_le_log (by norm_num : (0:ℝ)<20) (by norm_num : (20:ℝ) ≤ 2^5)
  have z := log_le_log mp (show (m:ℝ) ≤ 64+m by linarith)
  rw [show (m:ℝ)=(H:ℝ)^150 by rw [hm,Nat.cast_pow],log_pow] at z
  rw [log_pow] at x y
  have t := time_grid (show (0:ℝ) < 1/(20*H) by positivity) m
  have b : 2*H ≤ Clock.time (1/(20*H)) 64 m := by
    apply (log_le_log_iff (by positivity) t.1).mp
    rw [log_mul (by norm_num) pos.ne']
    have g := t.2
    rw [log_div one_ne_zero (by positivity),log_one,log_mul (by norm_num) pos.ne',
      show (64:ℝ) = 2^6 by norm_num,log_pow] at g
    norm_num only [Nat.cast_ofNat] at x y z g
    rw [hm,Nat.cast_pow] at g
    rw [hm]
    linarith [half_two]
  have e := add_one_le_exp (Clock.time (1/(20*H)) 64 m)
  rw [exp_neg,← div_eq_mul_inv]
  apply (div_le_div_iff₀ (exp_pos _) pos).mpr
  linarith

def gridPlan (hH : 2^20 ≤ H) (hm : m = H^150) :
    ClockProof.Plan H (1/(H:ℝ)) where
  s := 1/(20*H)
  y := 64
  m := m
  hs := by
    have : 0 < H := by omega
    positivity
  hy := by norm_num
  initial := by
    have : 0 < H := by omega
    field_simp
    norm_num
  half := by
    rw [exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 64])
  budget := by
    have z : 3/log 2 ≤ 6 := (div_le_iff₀ (by linarith [half_two])).mpr (by linarith [half_two])
    linarith [add_one_le_exp 64]
  last := finish_grid hH hm

/-- All powers are held as variables so no large numeral has to be evaluated. -/
structure Scales (H m D p E : ℕ) : Prop where
  hh : 2^20 ≤ H
  hm : m = H^150
  hd : D = H^160
  hp : p = 2^D
  he : E = 2^(p^4)

namespace Scales
variable (c : Scales H m D p E)
include c

theorem scales : H ≤ m ∧ m+1 ≤ D ∧ D ≤ p ∧ p ≤ E ∧ 8*(64+m) ≤ D := by
  have hh := c.hh
  have z : H ≤ m := by rw [c.hm]; exact Nat.le_self_pow (by decide) H
  have a : m*H ≤ D := by
    rw [c.hd,c.hm,← pow_succ]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  have b := Nat.mul_le_mul_left m (show 1024 ≤ H by omega)
  have d : D ≤ p := by rw [c.hp]; exact Nat.lt_two_pow_self.le
  have e : p ≤ E := by
    rw [c.he]
    exact (Nat.le_self_pow (by decide : 4 ≠ 0) p).trans Nat.lt_two_pow_self.le
  exact ⟨z,by omega,d,e,by omega⟩

theorem enough : 1024 ≤ H ∧ H ≤ p ∧ p ≤ E ∧ m+1 ≤ p := by
  have h := c.hh
  obtain ⟨a,b,d,e,_⟩ := c.scales
  omega

theorem logp : (D:ℝ)*log 2 = log p := by rw [c.hp,Nat.cast_pow,Nat.cast_ofNat,log_pow]
theorem logE : (p:ℝ)^4*log 2 = log E := by
  rw [c.he,Nat.cast_pow,Nat.cast_ofNat,log_pow,Nat.cast_pow]

theorem weight : 16*(H:ℝ)^2 ≤ p*(gridPlan c.hh c.hm).w := by
  let r := exp (64+(m:ℝ))
  have hh : (1024:ℝ) ≤ H := by exact_mod_cast c.enough.1
  have hm : (H:ℝ) ≤ m := by exact_mod_cast c.scales.1
  have h : (H:ℝ) ≤ r := by unfold r; linarith [add_one_le_exp (64+(m:ℝ))]
  have z : (8:ℝ)*(64+m) ≤ D := by exact_mod_cast c.scales.2.2.2.2
  have pp : 0 < (p:ℝ) := by
    have e := c.enough
    exact_mod_cast (show 0 < p by omega)
  have y : r^4 ≤ p := by
    apply (log_le_log_iff (by unfold r; positivity) pp).mp
    rw [log_pow,← c.logp]
    unfold r
    rw [log_exp]
    norm_num
    linarith [mul_le_mul_of_nonneg_left half_two (Nat.cast_nonneg (α:=ℝ) D)]
  change 16*(H:ℝ)^2 ≤ p*exp (-(64+(m:ℝ)))
  rw [exp_neg,← div_eq_mul_inv]
  apply (le_div_iff₀ (exp_pos _)).mpr
  calc
    _ ≤ r*r^2*r := by change 16*(H:ℝ)^2*r ≤ _; gcongr; linarith
    _ = r^4 := by ring
    _ ≤ _ := y

theorem prepared {b : ℝ} (root : p ≤ √(N:ℝ)) (tail : (p:ℝ)^4 ≤ -b)
    (sml : exp b * E^2 ≤ (1:ℝ)) :
    Ready (gridPlan c.hh c.hm) N p b ∧
    4/Model.rate (gridPlan c.hh c.hm).w ≤ p*log 2 ∧
    exp b ≤ Model.lower (gridPlan c.hh c.hm).w := by
  let P := gridPlan c.hh c.hm
  obtain ⟨a,c₁,e,f⟩ := c.enough
  have h : (1024:ℝ) ≤ H := by exact_mod_cast a
  have hp : (H:ℝ) ≤ p := by exact_mod_cast c₁
  have pe : (p:ℝ) ≤ E := by exact_mod_cast e
  have pos : 0 < (p:ℝ) := by linarith
  have hh : 0 < (H:ℝ) := by linarith
  have neg : b < 0 := by linarith [show 0 < (p:ℝ)^4 by positivity]
  have w : 16*(H:ℝ)^2 ≤ p*P.w := c.weight
  have pw : 1024 ≤ p*P.w := by nlinarith [_root_.sq_nonneg ((H:ℝ)-1024)]
  have pr : 256 ≤ Model.rate P.w*p := by
    unfold Model.rate
    linarith [mul_le_mul_of_nonneg_right half_two (mul_pos pos P.wp).le]
  have q : P.q b ≤ 1/p := by
    rw [ClockProof.Plan.q,sqrt_le_iff]
    refine ⟨by positivity,(div_le_iff₀ (by linarith : 0 < -b)).mpr ?_⟩
    have qg : P.grid.card = m+1 := by simp [ClockProof.Plan.grid,P,gridPlan]
    have le : (m:ℝ)+1 ≤ p := by exact_mod_cast f
    rw [qg,Nat.cast_add,Nat.cast_one]
    calc
      _ ≤ (p:ℝ)^2 := by nlinarith
      _ = (1/(p:ℝ))^2*p^4 := by field_simp
      _ ≤ _ := by gcongr
  have rp := P.rp
  have v : 0 < log 2 := by linarith [half_two]
  refine ⟨⟨neg,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · have y : (8:ℝ) ≤ (E:ℝ)^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left y (exp_pos b).le]
  · exact q.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  · have z : 32/log 2 ≤ 64 := (div_le_iff₀ v).mpr (by linarith [half_two])
    apply le_trans (mul_le_mul_of_nonneg_left q (show 0 ≤ 2+32/log 2 by positivity))
    change _ ≤ P.w/8
    rw [← div_eq_mul_one_div]
    apply (div_le_iff₀ pos).mpr
    linarith
  · change 16 ≤ (1/(H:ℝ))^2*p*P.w
    field_simp
    linarith
  · exact le_trans (by linarith : 8 ≤ p*P.w) (mul_le_mul_of_nonneg_right root P.wp.le)
  · exact le_trans (by linarith : 4 ≤ Model.rate P.w*p) (mul_le_mul_of_nonneg_left root rp.le)
  · apply (div_le_iff₀ rp).mpr
    linarith [mul_le_mul_of_nonneg_right half_two (mul_pos rp pos).le]
  · have er : 256 ≤ Model.rate P.w*E := pr.trans (mul_le_mul_of_nonneg_left pe rp.le)
    have ep : 0 < (E:ℝ) := by linarith
    have lo : 1 ≤ Model.lower P.w*E^2 := by
      unfold Model.lower
      field_simp
      nlinarith only [er,_root_.sq_nonneg (Model.rate P.w*E-256)]
    exact le_of_mul_le_mul_right (sml.trans lo) (by positivity : 0 < (E:ℝ)^2)

end Scales
end Branching.Program.Strong
end
