import VariableClockGrid

/-! A supporting exponential on a fixed log-retention interval. -/
noncomputable section
namespace Branching.Program.ClockEntropy
open Real Set Filter
open scoped Topology

private theorem atRight {f : ℝ → ℝ} {a b x v : ℝ} (hx : a ≤ x) (hb : x < b)
    (d : HasDerivAt f v x) (top : IsMaxOn f (Icc a b) x) : v ≤ 0 := by
  apply le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp d).2
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hb)]
    with y hy ty
  have l : x < y := hy
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (top ⟨hx.trans l.le,le_of_lt ty⟩))
    (sub_nonneg.mpr l.le)

namespace Model
variable {n p : ℕ} (M : Model n p) {s a b lam y : ℝ}

def Supports (s a b lam y : ℝ) : Prop :=
  ∃ x ∈ Icc a b, exp (-y) ≤ exp (-lam*(x-a))*M.F s (exp x)

theorem support (u : 0 < M.U.card) (hs : 0 ≤ s) (neg : b ≤ 0)
    (room : y < lam*(b-a)) (start : M.Supports s a b lam y) :
    ∃ x ∈ Icc a b, exp (-y) ≤ exp (-lam*(x-a))*M.F s (exp x) ∧
      M.G s (exp x) ≤ lam*M.F s (exp x) := by
  let f (x : ℝ) := exp (-lam*(x-a))*M.F s (exp x)
  have der (x : ℝ) : HasDerivAt f (exp (-lam*(x-a))*(M.G s (exp x)-lam*M.F s (exp x))) x := by
    have h := ((((hasDerivAt_id' x).sub_const a).const_mul (-lam)).exp).mul (M.derivative u s x)
    convert h using 1
    ring
  obtain ⟨z,hz,g⟩ := start
  obtain ⟨x,hx,t⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_of_mem hz)
    (show ContinuousOn f (Icc a b) from fun i _ ↦ (der i).continuousAt.continuousWithinAt)
  have v : exp (-y) ≤ f x := g.trans (t hz)
  have h : x < b := by
    rcases hx.2.eq_or_lt with e | e
    · subst x
      have l := (M.bounds hs (exp_pos b) (exp_le_one_iff.mpr neg) u).2.1
      have e := v.trans (mul_le_of_le_one_right (exp_pos _).le l)
      rw [exp_le_exp] at e
      linarith
    exact e
  have e := atRight hx.1 h (der x) t
  exact ⟨x,hx,v,sub_nonpos.mp (nonpos_of_mul_nonpos_right e (exp_pos _))⟩

end Model
end Branching.Program.ClockEntropy
end
