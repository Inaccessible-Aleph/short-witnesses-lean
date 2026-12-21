import FixedStep

/-! Remove the upper tail of the number of undisclosed labels before fixing
the mask. A pointwise majorant avoids any conditioning on the mask. -/
noncomputable section
namespace Branching.Program.Paper.ClockProof
open Real Finset
open scoped Classical

theorem pow_moment {I : Type} (q : ℝ) (l : List I) :
    E q l (fun B ↦ (2:ℝ)^B.length) = (1+q)^l.length := by
  induction l with
  | nil => simp [e0]
  | cons k l ih =>
    rw [ec]
    simp only [List.length_cons,pow_succ,scale,ih]
    ring

namespace Model
variable {n p j b : ℕ} (M : Model n p)

def fixedH (j : ℕ) (B : List (Fin p)) :=
  av (powersetCard j M.U) fun D ↦ M.raw D.toList B

theorem fix_blue {s y : ℝ} (hs : 0 ≤ s)
    (qp : exp (-s) * p ≤ (b:ℝ)/8) (large : 16*(y+2) ≤ b)
    (lo : 0 < j) (hi : j ≤ M.U.card)
    (keep : exp (-y)*j ≤ M.layerH j s) :
    ∃ B : List (Fin p), B.toFinset.card ≤ b ∧ exp (-y)*j/2 ≤ M.fixedH j B := by
  let q := exp (-s)
  have q0 : 0 < q := exp_pos _
  have h0 := (exp_pos (-y))
  have pos : 0 < (j:ℝ) := by positivity
  have cap (B : List (Fin p)) : M.fixedH j B ≤ j := by
    apply av_bound (Fixed.exists_layer _ _ hi)
    intro C hc
    have z : M.raw C.toList B ≤ C.toList.length := entropy_cap _ M.ne (M.tag B) _
    rwa [length_toList,(mem_powersetCard.mp hc).2] at z
  have k : exp (-y)*j ≤ E q (allL p) (M.fixedH j) := by
    unfold layerH clockH at keep
    rw [← eav] at keep
    exact keep
  by_contra! bad
  have ub (B : List (Fin p)) (_ : B.Sublist (allL p)) :
      M.fixedH j B ≤ exp (-y)*j/2 + (j:ℝ)/2^b * 2^B.length := by
    by_cases u : B.length ≤ b
    · exact le_trans (bad B ((List.toFinset_card_le B).trans u)).le
        (le_add_of_nonneg_right (by positivity))
    have z : (j:ℝ) ≤ (j:ℝ)/2^b * 2^B.length := by
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) pos.le
    exact ((cap B).trans z).trans (le_add_of_nonneg_left (by positivity))
  have e := k.trans (monoE q0.le (surv_le hs) (allL p) ub)
  rw [plus,con,times,pow_moment,allL,List.length_finRange] at e
  have f : (1+q)^p / (2:ℝ)^b ≤ exp (-y)/3 := by
    have r := pow_le_pow_left₀ (by positivity : 0 ≤ 1+q)
      (by linarith [add_one_le_exp q] : 1+q ≤ exp q) p
    rw [← exp_nat_mul] at r
    have d : (2:ℝ)^b = exp (b*log 2) := by rw [exp_nat_mul,exp_log (by norm_num)]
    rw [d]
    refine (div_le_div_of_nonneg_right r (exp_pos _).le).trans ?_
    rw [← exp_sub]
    have l := mul_le_mul_of_nonneg_left Strong.half_two (Nat.cast_nonneg (α:=ℝ) b)
    change q*p ≤ _ at qp
    have v : (p:ℝ)*q - b*log 2 ≤ -y-2 := by linarith
    apply (exp_le_exp.mpr v).trans
    rw [exp_sub]
    exact div_le_div_of_nonneg_left h0.le (by norm_num) (by linarith [add_one_le_exp (2:ℝ)])
  rw [div_mul_eq_mul_div,mul_div_assoc (j:ℝ)] at e
  linarith [mul_le_mul_of_nonneg_left f pos.le, mul_pos h0 pos]

end Model
end Branching.Program.Paper.ClockProof
end
