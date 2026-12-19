import PaperLimits
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The one-coordinate estimate for real restriction exponents
-/

noncomputable section
namespace Branching.Program.Paper.Ordered
open Real Set

variable {a p q u v : ℝ}

/-- Diminishing increments of the power function. -/
theorem increments (ha : 0 < a) (ha' : a < 1) {t : ℝ} (ht : 0 ≤ t)
    {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    (y+t)^a - y^a ≤ (x+t)^a - x^a := by
  let f (z : ℝ) := (z+t)^a - z^a
  let g (z : ℝ) := a*(z+t)^(a-1) - a*z^(a-1)
  have hd (z : ℝ) (hz : 0 < z) : HasDerivAt f (g z) z := by
    have h := ((hasDerivAt_id' z).add_const t).rpow_const (p:=a)
      (Or.inl (by dsimp; positivity))
    simpa [f,g] using! h.sub (Real.hasDerivAt_rpow_const (p:=a) (Or.inl hz.ne'))
  have hc : ContinuousOn f (Ioi 0) := fun z hz ↦ (hd z hz).continuousAt.continuousWithinAt
  have anti : AntitoneOn f (Ioi 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 0) hc (f':=g)
    · exact fun z hz ↦ (hd z (interior_subset hz)).hasDerivWithinAt
    · intro z hz
      exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_nonpos (show 0 < z from interior_subset hz)
          (le_add_of_nonneg_right ht) (by linarith)) ha.le)
  exact anti hx (lt_of_lt_of_le hx hxy) hxy

theorem two_sections (ha : 0 < a) (ha' : a < 1) (hp : 0 < p)
    (hs : p+q = 1) (hq : 0 < q) (hv : 0 ≤ v) (hvu : v ≤ u) :
    (p*u+q*v)^a ≤ p^a*u^a + (1-p^a)*v^a := by
  have hu := hv.trans hvu
  rcases hv.eq_or_lt with rfl | h
  · simp [Real.zero_rpow ha.ne',Real.mul_rpow hp.le hu]
  have z := increments ha ha' (mul_nonneg hp.le (sub_nonneg.mpr hvu))
    (mul_pos hp h) (mul_le_of_le_one_left h.le (show p ≤ 1 by linarith))
  rw [show v+p*(u-v) = p*u+q*v by nlinarith [congrArg (fun w ↦ w*v) hs],
    show p*v+p*(u-v) = p*u by ring,Real.mul_rpow hp.le hu,Real.mul_rpow hp.le h.le] at z
  linarith

def pin (a q : ℝ) := 1-(1-q)^a
def weight (a q : ℝ) := pin a q / q^a

theorem pins (ha : 0 < a) (ha' : a < 1) (hp : 0 < p) (hq : 0 < q)
    (hs : p+q = 1) :
    0 < pin a p ∧ 0 < pin a q ∧ 0 ≤ 1-pin a p-pin a q := by
  have eq : 1-p = q := by linarith
  have eq' : 1-q = p := by linarith
  have r : p ≤ p^a := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hp (by linarith) ha'.le
  have s : q ≤ q^a := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hq (by linarith) ha'.le
  unfold pin
  rw [eq,eq']
  exact ⟨sub_pos.mpr (rpow_lt_one hq.le (by linarith) ha),
    sub_pos.mpr (rpow_lt_one hp.le (by linarith) ha),by linarith⟩

theorem free_case (ha : 0 < a) (ha' : a < 1) (hp : 0 < p) (hq : 0 < q)
    (hs : p+q = 1) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (p*u+q*v)^a ≤ pin a p*u^a + pin a q*v^a + (1-pin a p-pin a q)*(max u v)^a := by
  unfold pin
  rw [show 1-p=q by linarith,show 1-q=p by linarith]
  rcases le_total v u with h | h
  · rw [max_eq_left h]
    linarith [two_sections ha ha' hp hs hq hv h]
  · rw [max_eq_right h,add_comm (p*u)]
    linarith [two_sections ha ha' hq ((add_comm q p).trans hs) hp hu h]

/-- A forced bit contributes its pinning probability divided by q to the power a. -/
theorem fixed_case (a : ℝ) (hp : 0 < p) (hu : 0 ≤ u) :
    (p*u)^a * weight a p = pin a p * u^a := by
  rw [Real.mul_rpow hp.le hu,weight]
  have hp' := Real.rpow_pos_of_pos hp a
  field_simp

end Branching.Program.Paper.Ordered
