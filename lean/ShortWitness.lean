import MainResults
import BooleanCube

namespace Branching.Program.Information
open TraceBias TraceBias.Cube Certificate Sample Branching.Program.Dyadic
open Witness Witness.Graph
open scoped Classical
variable {K : Type}

theorem uses_card (v : Word K) (i : K) :
    uses v i = ((v.filter (fun z ↦ decide (z.1 = i))).length : Rat) :=
  (card_filter v (fun z ↦ z.1 = i)).symm

end Branching.Program.Information

namespace Branching.Program.ShortWitness
open Witness Witness.Graph Information Family Family.Canonical TraceBias TraceBias.Cube
open scoped Classical
variable {N k : ℕ} {Q : Type} [Fintype Q] {b : Bool}

-- One witness per positive input, with literal counts and a vertex conclusion.
theorem readKVertices (hN : 5 ≤ N)
    (large : 4*shortConstant k*(8*shortConstant k+4) ≤ N)
    (G : Graph (Fin N) Q) (correct : ∀ x, G.Accepts x ↔ quartic N x = b)
    (hit : ∀ x, G.Accepts x → ∃ v, G.Walk G.source v G.sink ∧ Fits x v ∧
      ∀ i, (v.filter (fun z ↦ decide (z.1 = i))).length ≤ k) :
    2^(N/(4*shortConstant k)) ≤ Fintype.card Q := by
  apply MainTheorems.one_short hN large G correct
  intro x e
  obtain ⟨v,w,f,c⟩ := hit x ((correct x).mpr e)
  refine ⟨v,w,f,total_reads v ?_⟩
  intro i
  have same : (fun z : Fin N × Bool ↦ @decide (z.1 = i) (Classical.propDecidable _)) =
      (fun z : Fin N × Bool ↦ decide (z.1 = i)) := by
    funext z
    by_cases h : z.1 = i <;> simp [h]
  rw [uses_card, same]
  exact Rat.natCast_le_natCast.mpr (c i)

-- Recover the two raw joint counts. This detects any accidental normalization
-- by the number of inputs reaching the state, or a sign reversal.
omit [Fintype Q] in
theorem jointCounts (D : Machine (Fin N) Q) (f : Boolean N) (T : ℕ) (q : Q) :
    (2:Rat)^N * Readout.advantage D f T q =
      ((events (fun x ↦ q = D.run x T D.entry ∧ f x = false)).card : Rat) -
      ((events (fun x ↦ q = D.run x T D.entry ∧ f x = true)).card : Rat) := by
  rw [count_inputs, count_inputs, ← mul_sub, ← Mass.sub]
  apply congrArg (fun a : Rat ↦ (2:Rat)^N * a)
  apply Mass.congr
  intro x
  by_cases h : q = D.run x T D.entry <;> cases e : f x <;>
    simp [h,ind,Leaf.bit,Polar.sign]

end Branching.Program.ShortWitness
