import ProbeWeight

/-!
# Public sample records for a two-color schedule

Each of two trees checks only segments of its own color. The tree checks
both the claimed endpoints and the public sample bits for its segments.
-/
namespace Branching.Program.Quartic.Probe
open TraceBias TraceBias.Cube Finite Color Three.Probe
open scoped Classical
variable {K Q : Type} (D : Machine K Q) (s : List K)

/-- Even a mismatch does not alter which later queries this tree asks. -/
noncomputable def replay (c : Bool) :
    List Nat → List Bool → Q → List Q → Card → Tree K Bool
  | [], _, _, [], [] => .ret true
  | n::ns, cs, q, u::us, f::fs =>
    if cs.headD false = c then
      (D.unroll n q).logged.next fun a =>
        (replay c ns cs.tail u us fs).next fun b =>
          .ret (decide (a.2 = u) && decide (note s a.1 = f) && b)
    else replay c ns cs.tail u us fs
  | _, _, _, _, _ => .ret false

theorem replay_iff (x : Bits K) (ns : List Nat) (cs : List Bool)
    (q : Q) (us : List Q) (fs : Card) :
    (((replay D s false ns cs q us fs).see x).2 = true ∧
     ((replay D s true ns cs q us fs).see x).2 = true) ↔
      us = D.stops x (plan ns cs) q ∧ fs = sheet D s ns q x := by
  induction ns generalizing cs q us fs with
  | nil =>
    cases us <;> cases fs <;> simp [replay,plan,Machine.stops,sheet,profile,logs,Tree.see]
  | cons n ns ih =>
    cases us with
    | nil => cases fs <;> simp [replay,Tree.see,plan,Machine.stops]
    | cons u us =>
      cases fs with
      | nil => simp [replay,Tree.see,sheet,profile,logs]
      | cons f fs =>
        have h := ih cs.tail u us fs
        cases e : cs.headD false <;>
          simp only [replay, plan, Machine.stops, sheet,profile,logs,List.map_cons,
            e, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,Tree.see_next,
            Tree.see, Tree.see_logged, D.actual, Bool.and_eq_true, decide_eq_true_eq,
            List.cons.injEq] <;>
          simp only [sheet,profile] at h <;> grind

theorem replay_reads (x : Bits K) (c : Bool) (ns : List Nat) (cs : List Bool) (q : Q) :
    ((replay D s c ns cs q (D.stops x (plan ns cs) q) (sheet D s ns q x)).see x).1 =
      seen c (logs D x ns q) cs := by
  induction ns generalizing cs q with
  | nil => rfl
  | cons n ns ih =>
    have h := ih cs.tail (D.run x n q)
    simp only [sheet,profile] at h
    by_cases e : cs.headD false = c <;>
      simp only [sheet,profile,logs,List.map_cons,plan,Machine.stops,replay,e,↓reduceIte,
        Tree.see_next,Tree.see,Tree.see_logged,List.append_nil,h,seen]

end Branching.Program.Quartic.Probe
