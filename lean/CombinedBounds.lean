import HarmonicCells
import FirstTight
import PrimeTransfer

noncomputable section
namespace Branching.Program.Paper.Encoded.HarmonicBound
open Finset Witness TraceBias Real Filter Coding Reconstruction
open scoped Classical Topology

/-- Unconditional matching in the error-dominated regime on every
admissible prime, including the least one. -/
theorem error_matching (δ η ε : ℝ) (dl : 1/2 < δ) (hp : 0 < η)
    (h : η ≤ 1-δ) (ep : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ q : ℕ, ∀ [Fact q.Prime], 2^d < q → q ≤ 2*2^d →
      BinaryAchieved q (2^d) δ η (min (1-δ) η+ε) False := by
  rw [min_eq_right h]
  exact error_digits δ η ε hp (by linarith) (by linarith) ep

end Branching.Program.Paper.Encoded.HarmonicBound
end
