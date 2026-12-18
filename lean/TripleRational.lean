import TripleResidues

/-!
# Reciprocal sums with repeated poles and arbitrary residues

Combine equal poles before counting roots. Evaluations at the poles are
allowed in the construction and charged separately in the estimate.
-/
open Lean.Grind

namespace Branching.Program.Three.Deck

open TraceBias TraceBias.Cube
open scoped Classical

variable {F : Type} [Field F] (D : Deck F)

def reply : Slots F → F → F
  | [], _ => 0
  | z::l, x => z.2 / (x + z.1) + reply l x

theorem reply_add (a b : Slots F) (x : F) :
    reply (a ++ b) x = reply a x + reply b x := by
  induction a with
  | nil => rw [List.nil_append, reply]; grind
  | cons z a ih => rw [List.cons_append, reply, ih, reply]; grind

theorem rational_zero (p : List F) (x : F) :
    Pole.rational p (fun _ ↦ 0) x = 0 := by
  induction p with
  | nil => rfl
  | cons z p ih => rw [Pole.rational, ih, Field.div_eq_mul_inv]; grind

theorem rational_off (p : List F) (y : F × F) (l : Slots F) (x : F)
    (h : y.1 ∉ p) :
    Pole.rational p (residue (y::l)) x = Pole.rational p (residue l) x := by
  induction p with
  | nil => rfl
  | cons z p ih =>
    have t : y.1 ≠ z := fun e ↦ h (by simp [e])
    have v := ih fun u ↦ h (List.mem_cons_of_mem z u)
    rw [Pole.rational, Pole.rational, v, residue, ite_eq_right t]
    grind

theorem rational_on (p : List F) (y : F × F) (l : Slots F) (x : F)
    (nd : p.Nodup) (h : y.1 ∈ p) :
    Pole.rational p (residue (y::l)) x =
      y.2 / (x+y.1) + Pole.rational p (residue l) x := by
  induction p with
  | nil => contradiction
  | cons z p ih =>
    obtain ⟨t,u⟩ := List.nodup_cons.mp nd
    rw [Pole.rational, Pole.rational, residue]
    rcases List.mem_cons.mp h with e | e
    · subst z
      rw [rational_off p y l x t, ite_eq_left rfl]
      simp only [Field.div_eq_mul_inv]
      grind
    · have f : y.1 ≠ z := fun r ↦ t (r ▸ e)
      rw [ih u e, ite_eq_right f]
      grind

theorem rational_filter (p : List F) (w : F → F) (x : F) :
    Pole.rational (p.filter fun i ↦ decide (w i ≠ 0)) w x = Pole.rational p w x := by
  induction p with
  | nil => rfl
  | cons z p ih =>
    rw [List.filter_cons]
    by_cases h : w z = 0
    · rw [ite_eq_right (by simp [h]), ih, Pole.rational, h, Field.div_eq_mul_inv]
      grind
    · rw [ite_eq_left (by simp [h]), Pole.rational, ih, Pole.rational]

theorem reduced (l : Slots F) (x : F) :
    Pole.rational (D.support l) (residue l) x = reply l x := by
  unfold support
  rw [rational_filter]
  induction l with
  | nil => exact rational_zero D.items x
  | cons z l ih => rw [rational_on _ z l x D.nd (D.complete _), ih, reply]

noncomputable def roots (l : Slots F) := D.items.filter fun x ↦ decide (reply l x = 0)

theorem roots_nd (l : Slots F) : (D.roots l).Nodup := D.nd.filter _

theorem is_root (l : Slots F) (x : F) : x ∈ D.roots l ↔ reply l x = 0 := by
  simp [roots, D.complete]

variable [IsCharP F 2]

theorem count_roots (l : Slots F) (h : D.support l ≠ []) :
    (D.roots l).length ≤ 2 * l.length := by
  let a := D.roots l
  let p := D.support l
  have nd : a.Nodup := D.roots_nd l
  have hs : ∀ x ∈ p, residue l x ≠ 0 := fun x ↦ (D.supported l x).mp
  have ht : ∀ x ∈ Parts.free a p, Pole.rational p (residue l) x = 0 := by
    intro x hx
    rw [show p = D.support l from rfl, D.reduced]
    exact (D.is_root l x).mp (List.mem_filter.mp hx).1
  have u := Pole.fewer_roots p (Parts.free a p) (residue l) h (D.support_nd l) hs
    ((Parts.free_sub _ _).nodup nd) (fun _ hx ↦ Parts.free_out hx) ht
  have v := Color.inside_bound a p nd
  have e : a.length = (Parts.free a p).length + (Color.inside a p).length := by
    have w := Color.divide a p (fun _ ↦ 1)
    change Mass.size a = Mass.size _ + Mass.size _ at w
    rw [Color.size_cast, Color.size_cast, Color.size_cast, ← Rat.natCast_add] at w
    exact Rat.natCast_inj.mp w
  have t : p.length ≤ l.length := D.support_cap l
  change a.length ≤ _
  omega

end Branching.Program.Three.Deck
