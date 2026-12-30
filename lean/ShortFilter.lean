import WitnessGraph

/- Short-path errors at a common cutoff. The second
   coordinate is a test budget. Silent moves are allowed to discard any
   strictly positive remainder. This uses no bound on the number of guesses. -/
namespace CutoffEstimates
open Branching.Program Branching.Program.Witness
variable {I Q : Type} (G : Graph I Q) (m : Nat)

def trim : Graph I (Q × Fin (m+1)) where
  source := (G.source,⟨m,Nat.lt_succ_self _⟩)
  sink := (G.sink,0)
  edge a l b :=
    match l with
    | none => (G.edge a.1 none b.1 ∧ b.2 = a.2) ∨
              (a.1 = b.1 ∧ b.2.val < a.2.val)
    | some z => G.edge a.1 (some z) b.1 ∧ b.2.val+1 = a.2.val

theorem down {a b : Q × Fin (m+1)} {w : Word I}
    (p : (trim G m).Walk a w b) : G.Walk a.1 w b.1 ∧ w.length + b.2.val ≤ a.2.val := by
  induction p with
  | empty => exact ⟨.empty _,by simp⟩
  | @silent a t u v e _ ih =>
    change (G.edge a.1 none t.1 ∧ t.2 = a.2) ∨
      (a.1 = t.1 ∧ t.2.val < a.2.val) at e
    obtain ⟨walk,le⟩ := ih
    rcases e with ⟨e,bud⟩ | ⟨e,bud⟩
    · rw [bud] at le
      exact ⟨.silent e walk,le⟩
    · rw [e]
      exact ⟨walk,Nat.le_trans le (Nat.le_of_lt bud)⟩
  | @query a t u v l e _ ih =>
    change G.edge a.1 (some l) t.1 ∧ t.2.val+1 = a.2.val at e
    obtain ⟨walk,le⟩ := ih
    obtain ⟨edge,bud⟩ := e
    exact ⟨.query edge walk, by rw [List.length_cons]; omega⟩

theorem up {a b : Q} {w : Word I} (p : G.Walk a w b) (k : Fin (m+1))
    (ok : w.length ≤ k.val) : (trim G m).Walk (a,k) w (b,0) := by
  induction p generalizing k with
  | empty a =>
    by_cases h : k = 0
    · subst k
      exact .empty _
    · have pos : 0 < k.val := Nat.pos_of_ne_zero (fun e => h (Fin.ext e))
      exact .silent (t:=(a,0)) (Or.inr ⟨rfl,pos⟩) (.empty _)
  | @silent a t u v e _ ih =>
    exact .silent (t:=(t,k)) (Or.inl ⟨e,rfl⟩) (ih k ok)
  | @query a t u v l e _ ih =>
    rw [List.length_cons] at ok
    let j : Fin (m+1) := ⟨k.val-1,by omega⟩
    have eq : j.val+1 = k.val := by dsimp [j]; omega
    exact .query (t:=(t,j)) ⟨e,eq⟩ (ih j (by omega))

theorem filter_iff (x : I → Bool) :
    (trim G m).Accepts x ↔ G.Short m x := by
  constructor
  · rintro ⟨v,h,f⟩
    obtain ⟨p,le⟩ := down G m h
    exact ⟨v,p,f,Nat.le_trans (Nat.le_add_right _ _) le⟩
  · rintro ⟨v,h,f,le⟩
    exact ⟨v,up G m h ⟨m,Nat.lt_succ_self _⟩ le,f⟩

theorem filter_short (x : I → Bool) :
    (trim G m).Short m x ↔ G.Short m x := by
  constructor
  · rintro ⟨v,h,f,le⟩
    exact (filter_iff G m x).mp ⟨v,h,f⟩
  · rintro ⟨v,h,f,le⟩
    exact ⟨v,up G m h ⟨m,Nat.lt_succ_self _⟩ le,f,le⟩

end CutoffEstimates

namespace Branching.Program.ShortWitness
open Branching.Program.Witness
variable {I V : Type}

def short (G : Graph I V) (T : Nat) (z : I → Bool) :=
  ∃ l : List (I × Bool), G.Walk G.source l G.sink ∧
    (∀ d ∈ l, z d.1 = d.2) ∧ l.length ≤ T

end Branching.Program.ShortWitness
