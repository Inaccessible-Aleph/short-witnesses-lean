import DigitErrors

noncomputable section
namespace Branching.Program.Paper.Encoded.HarmonicBound
open Finset Witness TraceBias Real Filter Coding
open scoped Classical Topology

/-- Exact statement used from Baker, Harman and Pintz (2001), Theorem 1.
This is a proposition, with no proof or postulated constant in this library. -/
def PrimeInterval : Prop :=
  ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ x-x^((21:ℝ)/40) ≤ p ∧ (p:ℝ) ≤ x

end Branching.Program.Paper.Encoded.HarmonicBound
end
