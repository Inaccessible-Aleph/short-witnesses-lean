import PaperColoring

noncomputable section
namespace Branching.Program.Paper.Read
open Real Branching.Program.Dyadic

theorem quarter {a e : ℕ} {μ : ℝ} (lo : a * ((2:ℝ)^e)⁻¹ ≤ μ) :
    ((a / 2^(e+2) : ℕ):ℝ) ≤ μ/4 := by
  have h : ((a / 2^(e+2) : ℕ):ℝ) * 2^(e+2) ≤ a := by
    exact_mod_cast Nat.div_mul_le_self a (2^(e+2))
  rw [pow_add (2:ℝ)] at h
  refine le_trans ?_ (div_le_div_of_nonneg_right lo (by norm_num))
  field_simp
  linarith

theorem accuracy {l k : ℕ} (hk : 96 ≤ k) (hl : 0 < l) (hd : 2^28*l ≤ 2^k) :
    256 ≤ (2:ℝ)^(k-20)/l ∧
    3*exp (-(1/2-exp (-1))*((2:ℝ)^(k-20)/l)) < 3/16 := by
  have large : 256 ≤ (2:ℝ)^(k-20)/l := by
    rw [le_div_iff₀ (by positivity : (0:ℝ)<l)]
    have u : (2:ℝ)^28*l ≤ 2^(k-20)*2^20 := by
      rw [← pow_add,Nat.sub_add_cancel (by omega)]
      exact_mod_cast hd
    linarith
  refine ⟨large,?_⟩
  have ex : 9/4 ≤ exp 1 := by
    rw [show (1:ℝ) = 1/2+1/2 by norm_num,exp_add]
    nlinarith [add_one_le_exp (1/2)]
  have c : 1/18 ≤ 1/2-exp (-1) := by
    have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 9/4) ex
    rw [exp_neg,← one_div]
    linarith
  have big : 16 < exp ((1/2-exp (-1))*((2:ℝ)^(k-20)/l)) := by
    have e : 16 < exp 8 := by
      rw [show (8:ℝ) = 4+4 by norm_num,exp_add]
      nlinarith [add_one_le_exp 4]
    exact e.trans_le (exp_le_exp.mpr (by nlinarith))
  rw [neg_mul,exp_neg,← one_div,mul_one_div]
  exact div_lt_div_of_pos_left (by norm_num) (by norm_num) big

theorem floor_room {n l k M e : ℕ} (h : Window n l k 4 M)
    (slack : e+k ≤ 2*l+18) : 2^(e+8)*M ≤ n := by
  rw [show e+8=e+6+2 by omega,pow_add 2 (e+6)]
  exact h.work slack

end Branching.Program.Paper.Read
