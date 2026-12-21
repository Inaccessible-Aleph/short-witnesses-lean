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

/-- A fixed listing of a nonempty finite type. -/
structure Deck (F : Type) where
  items : List F
  complete : ∀ x, x ∈ items
  nd : items.Nodup
  ne : items ≠ []

namespace Deck
variable (D : Deck F)

end Deck
end Branching.Program.Three
