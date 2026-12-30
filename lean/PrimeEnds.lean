import MixedBitBudgets
import BoundaryRate

noncomputable section
namespace Branching.Program.Encoded.HarmonicBound.Separation
open Finset Witness TraceBias Real Filter Coding Reconstruction
open scoped Classical Topology

set_option maxHeartbeats 1300000

/-- Rightmost prime below the next dyadic boundary. -/
def lastPrime (n : ℕ) := Nat.findGreatest Nat.Prime (2*n-1)

theorem error_closed (δ η ε : ℝ) (hp : 0 < η) (small : δ < 1) (gap : η ≤ δ) (ep : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ q : ℕ, ∀ [Fact q.Prime], 2^d < q → q ≤ 2*2^d →
      BinaryAchieved q (2^d) δ η (η+ε) False := by
  rcases gap.eq_or_lt with h|h
  · subst η
    exact PrimeWindows.error_equal δ ε hp small ep
  · exact error_digits δ η ε hp (h.trans small) h ep

end Branching.Program.Encoded.HarmonicBound.Separation
end
