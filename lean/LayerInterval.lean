import FixedSizeMasks

/-! Instantiate the fixed-layer calculation at the old slot count.
No asymptotic or individual coordinate hypothesis appears here. -/
noncomputable section
namespace Branching.Program.ClockEntropy.Model
open Real Finset
open scoped Classical

variable {n p h m : ℕ}

theorem fixed_slots (hh : 2^18 ≤ h) (hp : p = 1024*h^2*2^(4*(1024*h^2)))
    (hm : m = (4*h)^150) : 16*h*(66+m) ≤ p := by
  have h0 : 1 ≤ h := by omega
  have f : 4*h ≤ 2^(2+h) := by
    rw [pow_add]
    exact Nat.mul_le_mul_left 4 Nat.lt_two_pow_self.le
  have g : m ≤ 2^((2+h)*150) := by rw [hm,pow_mul]; exact Nat.pow_le_pow_left f _
  have b : 66 ≤ m := by
    rw [hm]
    exact le_trans (by omega) (Nat.le_self_pow (by decide : 150 ≠ 0) (4*h))
  have e : 4+h+(1+(2+h)*150) ≤ 4*(1024*h^2) := by
    have a := Nat.le_self_pow (by decide : 2 ≠ 0) h
    omega
  calc
    _ ≤ 2^(4+h) * 2^(1+(2+h)*150) := by
      rw [pow_add 2 4,pow_add 2 1]
      apply Nat.mul_le_mul
      · exact Nat.mul_le_mul_left 16 Nat.lt_two_pow_self.le
      · rw [pow_one]
        omega
    _ ≤ 2^(4*(1024*h^2)) := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) e
    _ ≤ p := by rw [hp]; exact Nat.le_mul_of_pos_left _ (by positivity)

theorem fixed_reserve (hh : 2^18 ≤ h) (hp : 16*h*(66+m) ≤ p) :
    64 ≤ (p:ℝ) ∧ (2:ℝ)^(-(p:ℝ)/8) ≤ exp (-(64+(m:ℝ))) := by
  have l : 16*(66+m) ≤ p :=
    le_trans (Nat.mul_le_mul_right _ (show 16 ≤ 16*h by omega)) hp
  have a : 16*(66+(m:ℝ)) ≤ p := by exact_mod_cast l
  refine ⟨by linarith,?_⟩
  rw [rpow_def_of_pos (by norm_num : (0:ℝ)<2),exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right Strong.half_two (Nat.cast_nonneg (α:=ℝ) p)]

theorem fixed_width {a b : ℕ} (pa : 0 < a) (hb : b = 2^(2^(2*p+16))*a) (mp : m ≤ p) :
    ((m+1:ℕ):ℝ) < (2:ℝ)^(-(p:ℝ))*(log (b:ℝ)-log a) := by
  have pos : 0 < (a:ℝ) := by positivity
  have l : (m:ℝ)+1 ≤ (2:ℝ)^p := by
    exact_mod_cast (show m+1 ≤ 2^p from Nat.succ_le_of_lt (mp.trans_lt Nat.lt_two_pow_self))
  have e : (2:ℝ)^(-(p:ℝ))*(2:ℝ)^(2*p+16) = (2:ℝ)^p*2^16 := by
    rw [rpow_neg (by norm_num : (0:ℝ) ≤ 2),rpow_natCast,pow_add,mul_comm 2 p,pow_mul]
    field_simp
  rw [hb,Nat.cast_mul,log_mul (by positivity) pos.ne',add_sub_cancel_right,
      Nat.cast_pow,Nat.cast_ofNat,log_pow,Nat.cast_pow,Nat.cast_ofNat,← mul_assoc,e,Nat.cast_succ]
  linarith [mul_le_mul_of_nonneg_left Strong.half_two (show (0:ℝ) ≤ (2:ℝ)^p by positivity),
    Nat.cast_nonneg (α:=ℝ) m]

theorem interval_clock (M : Model n p) {a b : ℕ}
    (hh : 2^18 ≤ h) (hp : p = 1024*h^2*2^(4*(1024*h^2)))
    (hb : b = 2^(2^(2*p+16))*a) (pa : 0 < a) (limit : b ≤ M.U.card)
    (bu : M.Budget (4*(h:ℝ))) (low : 8*M.delta ≤ a) :
    let H := 4*(h:ℝ)
    let t := rapidTime H ((4*h)^150)
    2*exp (-t) ≤ 1/H ∧
    ∃ j, a < j ∧ j ≤ b ∧ exp (-(64+H^150))*j ≤ M.layerH j t := by
  intro H t
  let m := (4*h)^150
  have large : 2^20 ≤ H := by
    have v : (2:ℝ)^18 ≤ h := by exact_mod_cast hh
    unfold H
    linarith
  have steps : (m:ℝ) = H^150 := by simp [m,H]
  have sm : 16*h*(66+m) ≤ p := fixed_slots hh hp rfl
  have ab : a ≤ b := by rw [hb]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have mp : m ≤ p := le_trans (by omega : m ≤ 66+m)
    ((Nat.le_mul_of_pos_left _ (by omega : 0 < 16*h)).trans sm)
  obtain ⟨slots,w⟩ := fixed_reserve hh sm
  rw [← steps]
  exact M.fixed_layer large steps bu pa ab limit low slots w (fixed_width pa hb mp)

end Branching.Program.ClockEntropy.Model
end
