import SparseRecordCount

/-!
# The two ways to count a sparse table
-/
open Lean.Grind
namespace Branching.Program.Quartic.SparseTable
open TraceBias TraceBias.Cube Finite Color Sample Three.Probe Branching.Program.Dyadic
open Branching.Program.Quartic.Probe
open scoped Classical

variable {K : Type}

theorem join_cost {X : Type} (xs ys : List X) (f : X → Nat) :
    total f (xs ++ ys) = total f xs + total f ys := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp [total,ih,Nat.add_assoc]

theorem join_profile (xs ys : List K) (ls : List (List K)) :
    energy (profile (xs ++ ys) ls) =
      energy (profile xs ls) + energy (profile ys ls) := by
  induction ls with
  | nil => rfl
  | cons a ls ih =>
    simp only [energy,profile,note,List.map_cons,List.map_append,total,join_cost] at *
    omega

theorem cost_at (i : K) (ls : List (List K)) :
    energy (profile [i] ls) = degree i ls := by
  induction ls with
  | nil => rfl
  | cons a ls ih =>
    simp only [energy,profile,note,List.map_cons,List.map_nil,total] at *
    by_cases e : i ∈ a <;> simp [degree,mark,e,ih,Nat.add_comm]

theorem row_cost (i : K) (s : List K) (ls : List (List K)) :
    energy (profile (i::s) ls) = degree i ls + energy (profile s ls) :=
  Eq.trans (join_profile [i] s ls) (by rw [cost_at])

end Branching.Program.Quartic.SparseTable
