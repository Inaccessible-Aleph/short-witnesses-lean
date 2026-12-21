import IntervalTransfer

noncomputable section
namespace Branching.Program.Paper.Encoded.HarmonicBound.Separation
open Finset Witness TraceBias Real Filter Coding Reconstruction
open scoped Classical Topology

set_option maxHeartbeats 1300000

theorem last_spec (bhp : PrimeInterval) :
    ∀ᶠ d : ℕ in atTop, let n := 2^d; let q := lastPrime n
      q.Prime ∧ 3 ≤ n ∧ n < q ∧ q < 2*n ∧
      (∀ p : ℕ, p < 2*n → p.Prime → p ≤ q) ∧
      (2:ℝ)^(d+1) ≤ (q:ℝ) + 2^((21/40:ℝ)*(d+1:ℝ)) := by
  exact Transfer.greatest (θ:=21/40) (by norm_num) bhp

variable {n q w : ℕ} [Fact q.Prime]

theorem edge_rate (δ η : ℝ) (big : 2 ≤ n) (hq : 2 < q) (width : w = Nat.clog 2 q)
    (near : (2:ℝ)^w ≤ (q:ℝ) + 2^((21/40:ℝ)*w)) :
    Ceiling q n w δ η (min ((40/21)*(1-δ)) η) (3*w+7*n+2) := by
  simpa only [show 1 / (21/40:ℝ) = 40/21 by norm_num] using
    Transfer.at_edge (θ:=21/40) (by norm_num) (by norm_num) δ η big hq width near

/-- Least admissible prime, the two lower bounds and the converse with the same digits. -/
theorem first_rate (bhp : PrimeInterval) (δ η ε : ℝ)
    (dl : 21/40 < δ) (du : δ < 1) (hp : 0 < η) (ep : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, let n := 2^d; let q := first n
      ∃ _prime : Fact q.Prime, 3 ≤ n ∧ n < q ∧ q < 2*n ∧
        (∀ p : ℕ, n ≤ p → p.Prime → q ≤ p) ∧ Nat.clog 2 q = d+1 ∧
        BinaryAchieved q n δ η (1-δ+ε) True ∧
        BinaryAchieved q n δ η (min (1-δ) η+ε) (1-δ ≤ η) ∧
        Ceiling q n (d+1) δ η (min (1-δ) η) (2*(d+1:ℝ)+3*n+2) := by
  exact Transfer.least_pair (θ:=21/40) (by norm_num) bhp δ η ε dl du hp ep

/-- No assumption about the existence of a prime at a prescribed distance
to the left of 2n is needed beyond the same left interval theorem. -/
theorem last_rate (bhp : PrimeInterval) (δ η : ℝ) :
    ∀ᶠ d : ℕ in atTop, let n := 2^d; let q := lastPrime n
      ∃ _prime : Fact q.Prime, 3 ≤ n ∧ n < q ∧ q < 2*n ∧
        (∀ p : ℕ, p < 2*n → p.Prime → p ≤ q) ∧ Nat.clog 2 q = d+1 ∧
        Ceiling q n (d+1) δ η (min ((40/21)*(1-δ)) η) (3*(d+1:ℝ)+7*n+2) := by
  simpa only [show 1 / (21/40:ℝ) = 40/21 by norm_num] using
    Transfer.right_rate (θ:=21/40) (by norm_num) (by norm_num) bhp δ η

theorem strict_exponent (bhp : PrimeInterval) (δ η : ℝ)
    (dl : 21/40 < δ) (du : δ < 1) (sep : 1-δ < η) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ d : ℕ in atTop,
      let n := 2^d; let p := first n; let q := lastPrime n
      ∃ (_p : Fact p.Prime) (_q : Fact q.Prime),
        n < p ∧ p < 2*n ∧ n < q ∧ q < 2*n ∧
        Nat.clog 2 p = d+1 ∧ Nat.clog 2 q = d+1 ∧
        BinaryAchieved p n δ η (1-δ+a) True ∧
        Ceiling q n (d+1) δ η (1-δ+2*a) 0 := by
  exact Transfer.separate (θ:=21/40) (by norm_num) bhp δ η dl du sep

end Branching.Program.Paper.Encoded.HarmonicBound.Separation
end
