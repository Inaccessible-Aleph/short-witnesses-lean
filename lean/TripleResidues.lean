import TripleGrid

/-!
# The probability that the accumulated residues all vanish

One draw adds the second coordinate to the residue at its first coordinate.
The potential ρ^s depends on the number s of nonzero residues. One draw
decreases this number by at most one. Normally it increases the number by one.
-/
open Lean.Grind

namespace Branching.Program.Three
open TraceBias TraceBias.Cube Finite Sample
open scoped Classical

variable {F : Type}

abbrev Slots (F : Type) := List (F × F)

namespace Deck

variable (D : Deck F)

theorem first (x : F) : D.items.Perm (x :: Parts.free D.items [x]) := by
  have h : (x :: Parts.free D.items [x]).Nodup := by
    rw [List.nodup_cons]
    exact ⟨fun t ↦ Parts.free_out t (by simp), (Parts.free_sub (xs := D.items) (seen := [x])).nodup D.nd⟩
  apply (List.perm_ext_iff_of_nodup D.nd h).mpr
  intro y
  by_cases e : y = x <;> simp [e, Parts.free, D.complete]

theorem mass_subset (l : List F) (nd : l.Nodup) :
    (D.point fun x ↦ if x ∈ l then 1 else 0) =
      (D.items.length : Rat)⁻¹ * (l.length : Rat) := by
  have aux (xs : List F) :
      (Mass.count xs fun x ↦ if x ∈ l then 1 else 0) =
        ((Color.inside xs l).length : Rat) := by
    induction xs with
    | nil => simp [Color.inside, Mass.count_nil]
    | cons x xs ih =>
      rw [Mass.count_cons, ih]
      by_cases e : x ∈ l <;> simp [e, Color.inside, Rat.natCast_add] <;> grind
  have eq : (Color.inside D.items l).Perm l := by
    apply (List.perm_ext_iff_of_nodup (D.nd.filter _) nd).mpr
    intro y
    simp [D.complete]
  rw [point_eval, aux, eq.length_eq]

variable [Field F]

noncomputable def residue : Slots F → F → F
  | [], _ => 0
  | z::l, x => (if z.1 = x then z.2 else 0) + residue l x

noncomputable def support (l : Slots F) : List F :=
  D.items.filter fun x ↦ decide (residue l x ≠ 0)

theorem support_nd (l : Slots F) : (D.support l).Nodup := D.nd.filter _

theorem supported (l : Slots F) (x : F) : x ∈ D.support l ↔ residue l x ≠ 0 := by
  simp [support, D.complete]

theorem support_nil : D.support [] = [] := by simp [support, residue]

theorem update (z : F × F) (l : Slots F) :
    let s := (D.support l).length
    let r := (D.support (z::l)).length
    s ≤ r+1 ∧ r ≤ s+1 ∧ (z.1 ∉ D.support l → z.2 ≠ 0 → r = s+1) := by
  let g (l : Slots F) (x : F) := decide (residue l x ≠ 0)
  let a := Parts.free D.items [z.1]
  have h : a.filter (g (z::l)) = a.filter (g l) := by
    apply List.filter_congr
    intro x hx
    have t : z.1 ≠ x := fun e ↦ Parts.free_out hx (by simp [e])
    simp [g, residue, t]
    grind
  have e (l : Slots F) : (D.support l).length = ((z.1 :: a).filter (g l)).length :=
    ((D.first z.1).filter (g l)).length_eq
  rw [supported]
  dsimp only
  rw [e, e, List.filter_cons, List.filter_cons, h]
  by_cases u : residue l z.1 = 0 <;> by_cases v : z.2 = 0 <;>
    simp [g, residue, u, v, Semiring.add_zero] <;> grind

theorem support_cap (l : Slots F) : (D.support l).length ≤ l.length := by
  induction l with
  | nil => simp [support_nil]
  | cons z l ih => exact Nat.le_trans (D.update z l).2.1 (Nat.succ_le_succ ih)

variable {ρ : Rat}

noncomputable def potential (ρ : Rat) (l : Slots F) : Rat := ρ^(D.support l).length

theorem drift (hp : 0 < ρ) (ht : ρ ≤ 1) (l : Slots F) (z : F × F) :
    ρ * D.potential ρ (z::l) ≤
      (ρ*ρ + (if z.1 ∈ D.support l then 1 else 0) + (if z.2 = 0 then 1 else 0)) *
        D.potential ρ l := by
  have h := D.update z l
  have t := Color.exp_falls (Rat.le_of_lt hp) ht h.1
  rw [Rat.pow_succ] at t
  have b := Rat.le_of_lt (Rat.pow_pos (n := (D.support l).length) hp)
  have w := Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt hp) (Rat.le_of_lt hp)) b
  unfold potential
  by_cases x : z.1 ∈ D.support l
  · by_cases y : z.2 = 0 <;> simp only [x,y,↓reduceIte] <;> grind
  · by_cases y : z.2 = 0
    · rw [ite_eq_right x, ite_eq_left y]
      grind
    · rw [ite_eq_right x, ite_eq_right y, h.2.2 x y, Rat.pow_succ]
      grind

theorem mean_drift (hp : 0 < ρ) (ht : ρ ≤ 1) (l : Slots F)
    (hv : (D.items.length : Rat)⁻¹ * ((l.length : Rat)+1) ≤ ρ * ρ) :
    (D.cell fun z ↦ D.potential ρ (z::l)) ≤ (2*ρ) * D.potential ρ l := by
  have step := D.cell.mono _ _ (D.drift hp ht l)
  rw [D.cell.scale, D.cell.right, D.cell_eval (fun z ↦
    ρ*ρ + (if z.1 ∈ D.support l then 1 else 0) + (if z.2 = 0 then 1 else 0))] at step
  have h (x : F) :
      (D.point fun y ↦ ρ*ρ + (if x ∈ D.support l then 1 else 0) + (if y = 0 then 1 else 0)) =
        ρ*ρ + (if x ∈ D.support l then 1 else 0) + (D.items.length : Rat)⁻¹ := by
    rw [D.point.add, D.point_avg.const, D.point_mass]
  simp only [h] at step
  rw [D.point.add, D.point.add, D.point_avg.const, D.point_avg.const,
    D.mass_subset _ (D.support_nd l)] at step
  have t := Rat.mul_le_mul_of_nonneg_left
    (Rat.natCast_le_natCast.mpr (D.support_cap l)) (Rat.le_of_lt (Rat.inv_pos.mpr D.pos))
  have k : ρ*ρ + (D.items.length : Rat)⁻¹ * ↑(D.support l).length +
      (D.items.length : Rat)⁻¹ ≤ ρ*(2*ρ) := by grind
  apply Rat.le_of_mul_le_mul_left _ hp
  rw [← Rat.mul_assoc]
  exact Rat.le_trans step (Rat.mul_le_mul_of_nonneg_right k (Rat.pow_nonneg (Rat.le_of_lt hp)))

theorem run_drift (hp : 0 < ρ) (ht : ρ ≤ 1) (t : Nat)
    (hv : (D.items.length : Rat)⁻¹ * (t : Rat) ≤ ρ * ρ) :
    draws D.cell t (D.potential ρ) ≤ (2*ρ)^t := by
  induction t with
  | zero =>
    change D.potential ρ [] ≤ _
    rw [potential, support_nil, List.length_nil, Rat.pow_zero, Rat.pow_zero]
    exact Rat.le_refl
  | succ t ih =>
    rw [draws_step, D.cell_avg.swap]
    have aux (l : Slots F) (hl : l.length = t) :
        (D.cell fun z ↦ D.potential ρ (z::l)) ≤ (2*ρ) * D.potential ρ l :=
      D.mean_drift hp ht l (by simpa [hl, Rat.natCast_add] using hv)
    refine Rat.le_trans (draws_only D.cell t _ _ aux) ?_
    rw [Mass.scale, Rat.pow_succ, Rat.mul_comm ((2*ρ)^t)]
    apply Rat.mul_le_mul_of_nonneg_left _ (Rat.mul_nonneg (by decide) (Rat.le_of_lt hp))
    apply ih
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left
      (Rat.natCast_le_natCast.mpr (Nat.le_succ t)) (Rat.le_of_lt (Rat.inv_pos.mpr D.pos))) hv

noncomputable def vanished (l : Slots F) : Rat := if D.support l = [] then 1 else 0

theorem collision (hp : 0 < ρ) (ht : ρ ≤ 1) (t : Nat)
    (hv : (D.items.length : Rat)⁻¹ * ↑(t+t) ≤ ρ * ρ) :
    (draws D.cell t fun l ↦ draws D.cell t fun r ↦ D.vanished (l ++ r)) ≤ (2*ρ)^(t+t) := by
  rw [← draws_add]
  refine Rat.le_trans ((draws D.cell (t+t)).mono _ _ ?_) (D.run_drift hp ht _ hv)
  intro l
  unfold vanished potential
  split
  · rename_i h
    rw [h, List.length_nil, Rat.pow_zero]
    exact Rat.le_refl
  · exact Rat.pow_nonneg (Rat.le_of_lt hp)

end Deck
end Branching.Program.Three
