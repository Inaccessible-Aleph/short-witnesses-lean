import TripleCancellation

/-!
# A dual test of the number of zeros

The same rational kernel appears if a list of evaluation points is
exchanged with a list of poles. The test list will have distinct
first coordinates. The input list may have arbitrary length.
-/
open Lean.Grind
namespace Branching.Program.Three.Deck
open TraceBias TraceBias.Cube
open scoped Classical

variable {F : Type} [Field F] (D : Deck F) {m : Nat}

def pairSum (a : Slots F) : Slots F → F
  | [] => 0
  | z::zs => z.2 * reply a z.1 + pairSum a zs

theorem pair_nil (a : Slots F) : pairSum ([] : Slots F) a = 0 := by
  induction a with
  | nil => rfl
  | cons z zs ih => rw [pairSum,reply,ih]; grind

theorem pair_head (a : F × F) (l z : Slots F) :
    pairSum (a::l) z = a.2 * reply z a.1 + pairSum l z := by
  induction z with
  | nil => rw [pairSum,pairSum,reply]; grind
  | cons y z ih =>
    rw [pairSum,reply,ih,pairSum,reply]
    simp only [Field.div_eq_mul_inv]
    grind

theorem pair_swap (a z : Slots F) : pairSum a z = pairSum z a := by
  induction a with
  | nil => rw [pair_nil,pairSum]
  | cons x xs ih => rw [pair_head,ih,pairSum]

noncomputable def zeroRate (a : Slots F) : Rat :=
  D.point fun i ↦ if reply a i = 0 then 1 else 0

theorem zero_nn (a : Slots F) : 0 ≤ D.zeroRate a := by
  apply D.point.nonneg
  intro x
  split <;> decide

theorem total_rate (a b : Slots F) : D.rate a b ≤ D.zeroRate a + D.zeroRate b := by
  unfold rate zeroRate
  rw [←Mass.add]
  apply D.point.mono
  intro x
  unfold coupled
  by_cases h : reply a x = 0 <;> by_cases k : reply b x = 0 <;> grind

theorem zero_count (a : Slots F) :
    D.zeroRate a = (D.items.length:Rat)⁻¹ * ((D.roots a).length:Rat) := by
  rw [←D.mass_subset _ (D.roots_nd a)]
  simp only [is_root,zeroRate]

variable [IsCharP F 2]

theorem few_zeros (a : Slots F) (h : D.support a ≠ []) :
    D.zeroRate a ≤ (D.items.length:Rat)⁻¹ * ↑(2*a.length) := by
  rw [zero_count]
  exact Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr (D.count_roots _ h))
    (Rat.le_of_lt (Rat.inv_pos.mpr D.pos))

theorem character_test (period : ∀ x : F, x^(2^m) = x) (odd : ∃ i, m = 2*i+1)
    (a : Slots F) (t : Nat) :
    (draws D.cell t fun l ↦ psi m (pairSum a l)) = (D.zeroRate a)^t := by
  rw [draws_product _ _ _ (fun z ↦ psi m (z.2 * reply a z.1)) (by
    intro i l
    rw [pairSum,psi_add period])]
  have e : (D.cell fun z ↦ psi m (z.2 * reply a z.1)) = D.zeroRate a := by
    rw [cell_eval]
    exact D.point.congr fun x ↦ D.orthogonal period odd (reply a x)
  rw [e,pairSum,psi_zero period,Rat.mul_one]

end Branching.Program.Three.Deck
