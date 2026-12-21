import ProbeLogs
import ProbeChoice

/-!
# The probe of an unqueried position

The three blocks are probed at the same independently sampled grid addresses.
There is no independence assumption between the three events.
-/
namespace Branching.Program.Three.Probe
open TraceBias TraceBias.Cube Finite Color Sample Branching.Program.Dyadic
open scoped Classical

variable {K Q F X : Type} {u : Nat}

theorem hits_agree (f g : X → Bool) (l : List X) (h : ∀ x ∈ l, f x = g x) :
    hits f l = hits g l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [hits,hits,h a (List.mem_cons_self ..),ih (fun x hx ↦ h _ (List.mem_cons_of_mem _ hx))]

end Branching.Program.Three.Probe
