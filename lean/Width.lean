import Mathlib.NumberTheory.Chebyshev
import ModeCount

/-! Arbitrarily large Sylvester orders with enough unused codewords.
    The parameter a bounds each of the three entropy losses. -/
noncomputable section
namespace Branching.Program.Paper.Encoded.Coding
open Finset Witness TraceBias Real Filter
open scoped Classical Topology

structure Window (δ a : ℝ) (n q t m k : ℕ) : Prop where
  prime : q.Prime
  big : 3 ≤ n
  pow : n = 2^((t+m)-1)
  hi : q < 2*n
  nq : n < q
  width : Nat.clog 2 q = t + m
  lo : 2^m ≤ q
  room : q + 2^m ≤ 2^(t+m)
  km : k ≤ m
  time : ((n*(t+k)+2*(t+m):ℕ):ℝ) ≤ δ*((n*(t+m):ℕ):ℝ)
  rate : Hbits δ * (t+m) ≤ logb 2 (m.choose k) + 4*a*(t+m)

end Branching.Program.Paper.Encoded.Coding
end
