import TripleRational

/-!
# Character cancellation over the last input block

Averaging a single uniform coefficient is exact. Its contribution is 1
at a zero of either reply and 0 at every other point.
-/
open Lean.Grind

namespace Branching.Program.Three.Deck

open TraceBias TraceBias.Cube Weighted
open scoped Classical

variable {F : Type} [Field F] [IsCharP F 2] (D : Deck F) {m : Nat}

omit [IsCharP F 2] in
theorem unit_power (n : Nat) : (1 : F)^n = 1 := by
  induction n with
  | zero => rw [Semiring.pow_zero]
  | succ n ih => rw [Semiring.pow_succ, ih, Semiring.one_mul]

theorem trace_unit (a : Nat) : trace (2*a+1) (1 : F) = 1 := by
  induction a with
  | zero =>
    change (0 : F) + 1^(2^0) = 1
    rw [unit_power]
    grind
  | succ a ih =>
    rw [Nat.mul_succ, show 2*a+2+1 = 2*a+1+1+1 by omega]
    unfold trace at ih ⊢
    rw [tot_step, tot_step, ih, unit_power, unit_power]
    grind

noncomputable def psi (m : Nat) (r : F) := Polar.sign (Block.tr m r)

theorem psi_add (period : ∀ x : F, x^(2^m) = x) (a b : F) :
    psi m (a+b) = psi m a * psi m b := by
  simp only [psi, Block.tr_add period, Polar.sign_mul]

theorem psi_zero (period : ∀ x : F, x^(2^m) = x) : psi m (0 : F) = 1 := by
  rw [psi, Block.tr_zero period]
  rfl

theorem psi_unit (odd : ∃ d, m = 2*d+1) : psi m (1 : F) = -1 := by
  obtain ⟨d, rfl⟩ := odd
  simp [psi, Block.tr, trace_unit, Polar.sign]

omit [IsCharP F 2] in
theorem psi_sq (m : Nat) (a : F) : sq (psi m a) = 1 := Polar.sign_sq _

theorem orthogonal (period : ∀ x : F, x^(2^m) = x) (odd : ∃ d, m = 2*d+1) (a : F) :
    (D.point fun y ↦ psi m (y * a)) = if a = 0 then 1 else 0 := by
  by_cases h : a = 0
  · subst a
    simp only [Semiring.mul_zero, psi_zero period, D.point_avg.const, ite_true]
  rw [ite_eq_right h]
  apply Branching.Bias.flip_zero D.point (fun y ↦ psi m (y*a)) (fun y ↦ y + a⁻¹)
    (D.point_shift _)
  intro y
  have t : (y + a⁻¹) * a = y*a + 1 := by
    have := Field.mul_inv_cancel h
    grind
  rw [t, psi_add period, psi_unit odd]
  grind

omit [IsCharP F 2] in
def coupled (l r : Slots F) (x : F) := reply l x * reply r x

noncomputable def rate (l r : Slots F) : Rat :=
  D.point fun x ↦ if coupled l r x = 0 then 1 else 0

theorem rate_eval (period : ∀ x : F, x^(2^m) = x) (odd : ∃ d, m = 2*d+1) (l r : Slots F) :
    (D.cell fun z ↦ psi m (z.2 * coupled l r z.1)) = D.rate l r := by
  rw [cell_eval]
  exact D.point.congr fun x ↦ D.orthogonal period odd (coupled l r x)

omit [IsCharP F 2] in
theorem rate_range (l r : Slots F) : 0 ≤ D.rate l r ∧ D.rate l r ≤ 1 := by
  constructor
  · apply D.point.nonneg
    intro x
    split <;> decide
  · apply D.point_avg.bound
    intro x
    split <;> decide

theorem rate_bound (l r : Slots F) (hl : D.support l ≠ []) (hr : D.support r ≠ []) :
    D.rate l r ≤ (D.items.length : Rat)⁻¹ * ↑(2 * (l.length + r.length)) := by
  have w : D.rate l r ≤ (D.point fun x ↦ (if x ∈ D.roots l then 1 else 0) +
      (if x ∈ D.roots r then 1 else 0)) := by
    apply D.point.mono
    intro x
    simp only [is_root, coupled]
    by_cases h : reply l x = 0 <;> by_cases k : reply r x = 0 <;> grind
  rw [Mass.add, D.mass_subset _ (D.roots_nd l), D.mass_subset _ (D.roots_nd r),
    ← Rat.mul_add, ← Rat.natCast_add] at w
  refine Rat.le_trans w (Rat.mul_le_mul_of_nonneg_left
    (Rat.natCast_le_natCast.mpr ?_) (Rat.le_of_lt (Rat.inv_pos.mpr D.pos)))
  have := D.count_roots l hl
  have := D.count_roots r hr
  omega

end Branching.Program.Three.Deck
