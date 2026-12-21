import SemanticLinear

/-!
# Counting edges, including silent ones

A list containing the target of every edge suffices. The source is put
on this list separately. Vertices outside that finite list, even if
the ambient type is infinite, cannot increase the lower bound.
-/
namespace Branching.Program.Information

open TraceBias TraceBias.Cube Sample Branching.Program.Dyadic
open Witness Witness.Graph
open scoped Classical

variable {K Q : Type} {m n p : Nat} {P : Parts K} {v : Word K} {q t : Q}

def Targets (G : Graph K Q) (ts : List Q) : Prop :=
  ∀ q label t, G.edge q label t → t ∈ ts

variable {G : Graph K Q} {ts : List Q}

theorem target_of_walk (cover : Targets G ts) (w : G.Walk q v t)
    (start : q ∈ G.source::ts) : t ∈ G.source::ts := by
  induction w with
  | empty => exact start
  | silent e _ ih => exact ih (List.mem_cons_of_mem _ (cover _ _ _ e))
  | query e _ ih => exact ih (List.mem_cons_of_mem _ (cover _ _ _ e))

def shrink (G : Graph K Q) (ts : List Q) (endpt : G.sink ∈ G.source::ts) :
    Graph K {q // q ∈ G.source::ts} where
  source := ⟨G.source,List.mem_cons_self⟩
  sink := ⟨G.sink,endpt⟩
  edge q label t := G.edge q.val label t.val

variable {endpt : G.sink ∈ G.source::ts}

theorem project_walk {q t : {q // q ∈ G.source::ts}}
    (w : (shrink G ts endpt).Walk q v t) : G.Walk q.val v t.val := by
  induction w with
  | empty => exact .empty _
  | silent e _ ih => exact .silent e ih
  | query e _ ih => exact .query e ih

theorem lift_walk (cover : Targets G ts) (w : G.Walk q v t)
    (a : q ∈ G.source::ts) (b : t ∈ G.source::ts) :
    (shrink G ts endpt).Walk ⟨q,a⟩ v ⟨t,b⟩ := by
  induction w with
  | empty => exact .empty _
  | @silent q r t v e _ ih =>
    have c : r ∈ G.source::ts := List.mem_cons_of_mem _ (cover _ _ _ e)
    refine .silent ?_ (ih c b)
    exact e
  | @query q r t v label e _ ih =>
    have c : r ∈ G.source::ts := List.mem_cons_of_mem _ (cover _ _ _ e)
    refine .query ?_ (ih c b)
    exact e

theorem shrink_accepts (cover : Targets G ts) (x : Bits K) :
    (shrink G ts endpt).Accepts x ↔ G.Accepts x := by
  constructor
  · rintro ⟨v,w,h⟩
    exact ⟨v,project_walk w,h⟩
  rintro ⟨v,w,h⟩
  exact ⟨v,lift_walk cover w List.mem_cons_self endpt,h⟩

theorem shrink_legal (h : G.Legal P) : (shrink G ts endpt).Legal P :=
  fun q t i b e ↦ h q.val t.val i b e

open Lean.Grind
variable [Field K] [IsCharP K 2] {value : Bool}

abbrev Edge (K Q : Type) := Q × Option (K × Bool) × Q

end Branching.Program.Information
