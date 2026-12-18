import TripleSlots

/-!
# A uniform square grid and the action of translations

Finite fields will be supplied as lists of all their elements, without repeats.
The grid is the Cartesian product in lexicographic list order.
-/
open Lean.Grind

namespace Branching.Program.Three
open TraceBias TraceBias.Cube Finite Sample
open scoped Classical

variable {X Y F : Type}

theorem map_nodup (f : X → Y) (hf : Function.Injective f)
    {xs : List X} (nd : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hn, hd⟩ := List.nodup_cons.mp nd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hd⟩
    intro e
    obtain ⟨y, hy, h⟩ := List.mem_map.mp e
    exact hn (hf h ▸ hy)

theorem cross_nodup {xs : List X} {ys : List Y} (hx : xs.Nodup) (hy : ys.Nodup) :
    (cross xs ys).Nodup := by
  induction xs with
  | nil => simp [cross]
  | cons x xs ih =>
    obtain ⟨hn, hd⟩ := List.nodup_cons.mp hx
    rw [cross, List.nodup_append]
    refine ⟨map_nodup _ (fun _ _ h ↦ congrArg Prod.snd h) hy, ih hd, ?_⟩
    intro a ha b hb e
    subst b
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp ha
    exact hn ((mem_cross ..).mp hb).1

theorem cross_count (xs : List X) (ys : List Y) (f : X × Y → Rat) :
    Mass.count (cross xs ys) f =
      Mass.count xs fun x ↦ Mass.count ys fun y ↦ f (x,y) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [cross, count_join, count_map, ih, Mass.count_cons]

theorem count_perm {xs ys : List X} (p : xs.Perm ys) (f : X → Rat) :
    Mass.count xs f = Mass.count ys f := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [Mass.count_cons, ih]
  | swap x y l => simp only [Mass.count_cons]; grind
  | trans _ _ ih jk => exact ih.trans jk

/-- A fixed listing of a nonempty finite type. -/
structure Deck (F : Type) where
  items : List F
  complete : ∀ x, x ∈ items
  nd : items.Nodup
  ne : items ≠ []

namespace Deck
variable (D : Deck F)

def grid := cross D.items D.items

theorem grid_mem (x : F × F) : x ∈ D.grid :=
  (mem_cross ..).mpr ⟨D.complete x.1, D.complete x.2⟩

theorem grid_nd : D.grid.Nodup := cross_nodup D.nd D.nd

theorem grid_size : D.grid.length = D.items.length * D.items.length := cross_length ..

theorem grid_ne : D.grid ≠ [] := by
  intro e
  have u := D.grid_size
  rw [e, List.length_nil] at u
  have v := D.ne
  have h : 0 < D.items.length := by
    cases t : D.items with
    | nil => contradiction
    | cons x xs => simp
  have := Nat.mul_pos h h
  omega

def point := Mass.uniform D.items D.ne
def cell := Mass.uniform D.grid D.grid_ne

theorem point_avg : IsAverage D.point := Mass.uniform_avg ..
theorem cell_avg : IsAverage D.cell := Mass.uniform_avg ..

theorem pos : (0 : Rat) < ↑D.items.length := by
  rw [← Color.size_cast]
  exact Mass.size_pos D.ne

theorem point_eval (f : F → Rat) :
    D.point f = (D.items.length : Rat)⁻¹ * Mass.count D.items f := by
  rw [point, Mass.uniform_eval, Color.size_cast]

theorem cell_eval (f : F × F → Rat) :
    D.cell f = D.point fun x ↦ D.point fun y ↦ f (x,y) := by
  simp only [cell, Mass.uniform_eval, Color.size_cast, grid, cross_length,
    Rat.natCast_mul, cross_count, point_eval, Mass.scale]
  have u := D.pos
  have v := Rat.mul_inv_cancel _ (Rat.ne_of_gt u)
  have w := Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.mul_pos u u))
  grind

theorem point_mass (i : F) :
    (D.point fun j ↦ if j = i then 1 else 0) = (D.items.length : Rat)⁻¹ := by
  rw [point_eval, Control.count_one _ _ _ (D.complete _) D.nd, Rat.mul_one]

theorem point_shift [Field F] [IsCharP F 2] (a : F) (f : F → Rat) :
    (D.point fun x ↦ f (x+a)) = D.point f := by
  let g (x : F) := x+a
  have h (x : F) : g (g x) = x := by unfold g; grind
  have hg : Function.Injective g := by
    intro x y e
    rw [← h x, ← h y, e]
  have p : (D.items.map g).Perm D.items := by
    apply (List.perm_ext_iff_of_nodup (map_nodup g hg D.nd) D.nd).mpr
    intro x
    exact ⟨fun _ ↦ D.complete _, fun _ ↦ List.mem_map.mpr ⟨g x, D.complete _, h x⟩⟩
  rw [D.point_eval, D.point_eval, ← count_perm p f, count_map]

end Deck
end Branching.Program.Three
