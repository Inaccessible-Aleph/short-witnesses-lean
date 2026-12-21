import OctaveGrid
import Endpoint
import ZeroSlice

/- Independent, statement-level comparison of the revised paper.
   The events below are written directly in terms of finite walks and lists. -/
noncomputable section
namespace Branching.Program.Paper.DirectEighth
open Family.Canonical Family.Formula TraceBias Witness Real Filter
open scoped Classical

abbrev Input (n : ℕ) := Fin n → Bool

def count {n : ℕ} (E : Input n → Prop) : ℝ :=
  ((Finset.univ.filter E).card:ℝ)

def within {n : ℕ} {Q : Type} (G : Graph (Fin n) Q) (t : ℕ) (x : Input n) :=
  ∃ w : List (Fin n × Bool), G.Walk G.source w G.sink ∧
    (∀ l ∈ w, x l.1 = l.2) ∧ w.length ≤ t

def ratio (n : ℕ) (S : ℝ) (L : Finset (Input n)) :=
  (n:ℝ) / (S + ((n:ℝ) - logb 2 L.card) + 2)

open TraceBias.Cube Strong Branching.Program.Dyadic Review Witness.Graph

end Branching.Program.Paper.DirectEighth
end
