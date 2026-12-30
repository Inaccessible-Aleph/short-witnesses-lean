import ClockGrid
import ClockCounts
noncomputable section
namespace Branching.Program.Strong
open Branching.TraceBias Branching.TraceBias.Cube Branching.Program.Dyadic
open Certificate Sample Information Witness Witness.Graph Branching.Program ClockEntropy
open scoped Classical

open Logarithm
variable {H m D p E N n t j a S d : ℕ}

variable {K Q : Type} {ts : List Q} {ls : List (Bits K)} {q : Q}
variable (P : Parts K) (G : Graph K Q)

theorem all_budget (ok : G.Legal P) (nu : P.all.Nodup)
    (recOK : ∀ x ∈ ls, G.AtRecord a x q ts) :
    Budget (atStep P G a q ts) (indices ts.length) ls P.all a := by
  induction ts generalizing q with
  | nil => simp [Budget,indices]
  | cons t ts ih =>
    intro j hj x hx
    rw [List.length_cons,indices] at hj
    simp only [AtRecord] at recOK
    rcases List.mem_cons.mp hj with e|e
    · rw [atStep,ite_eq_left e]
      apply book_budget _ _ nu
      obtain ⟨v,hv,f⟩ := (recOK x hx).1
      have m := first_fits x (G.book P a q t) ⟨v,(G.book_iff P ok).mpr hv,f⟩
      exact ((G.book_iff P ok).mp m.1).2
    rw [tailStep P G e]
    exact ih (fun x hx ↦ (recOK x hx).2) _ e x hx
end Branching.Program.Strong
end
