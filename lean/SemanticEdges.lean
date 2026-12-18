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

theorem shrink_semantic (h : SemanticTwo G) : SemanticTwo (shrink G ts endpt) := by
  intro x v w f
  exact h x v (project_walk w) f

theorem shrink_legal (h : G.Legal P) : (shrink G ts endpt).Legal P :=
  fun q t i b e ↦ h q.val t.val i b e

open Lean.Grind
variable [Field K] [IsCharP K 2] {value : Bool}

theorem accepts_some (data : Quartic.Data P m n 1) (large : 2^640 ≤ n)
    (ex : ExactOn G P m value) : ∃ x, G.Accepts x := by
  have l := atom_lower data large value
  rw [←whole_mass ex] at l
  apply Classical.byContradiction
  intro e
  have h : mass P G.Accepts = 0 := by
    unfold mass
    rw [←(law P.all).zero]
    apply (law P.all).congr
    intro x
    exact ind_off (fun f ↦ e ⟨x,f⟩)
  rw [h] at l
  have := tiny_pos 2
  grind

theorem semantic_targets
    (data : Quartic.Data P m n 1) (nd : P.all.Nodup) (sub : P.u.Sublist P.all)
    (len : P.all.length ≤ 5*n+4) (ok : G.Legal P) (sem : SemanticTwo G)
    (ex : ExactOn G P m value) (cover : Targets G ts) (hp : 30000000 ≤ p) :
    2^(P.all.length/(5*(reserve p*reserve p))) ≤ ts.length+1 := by
  by_cases large : reserve p*reserve p ≤ n
  · obtain ⟨x,v,w,_⟩ := accepts_some data (reserve_size large) ex
    have endpt := target_of_walk cover w List.mem_cons_self
    let H := shrink G ts endpt
    have he : ExactOn H P m value :=
      fun y hy ↦ (shrink_accepts cover y).trans (ex y hy)
    have h := semantic_vertices H data nd sub len (shrink_legal ok)
      (shrink_semantic sem) (G.source::ts).attach (List.mem_attach _) he hp
    rw [List.length_attach,List.length_cons] at h
    exact h
  have u : P.all.length < 5*(reserve p*reserve p) := by omega
  rw [Nat.div_eq_of_lt u,Nat.pow_zero]
  exact Nat.succ_pos _

abbrev Edge (K Q : Type) := Q × Option (K × Bool) × Q

/-- The list can contain parallel edges and silent edges. Acyclicity
is unnecessary if the read bound holds on all compatible finite walks. -/
theorem semantic_edges
    (data : Quartic.Data P m n 1) (nd : P.all.Nodup) (sub : P.u.Sublist P.all)
    (len : P.all.length ≤ 5*n+4) (ok : G.Legal P) (sem : SemanticTwo G)
    (ex : ExactOn G P m value)
    (es : List (Edge K Q)) (listed : ∀ q e t, G.edge q e t → (q,e,t) ∈ es)
    (hp : 30000000 ≤ p) :
    2^(P.all.length/(5*(reserve p*reserve p))) ≤ es.length+1 := by
  have c : Targets G (es.map (fun z ↦ z.2.2)) :=
    fun q e t h ↦ List.mem_map.mpr ⟨(q,e,t),listed q e t h,rfl⟩
  have z := semantic_targets data nd sub len ok sem ex c hp
  rw [List.length_map] at z
  exact z

end Branching.Program.Information
