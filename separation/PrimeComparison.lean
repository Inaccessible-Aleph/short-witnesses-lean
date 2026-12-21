import LinearRemainder
import PrimeEnds

noncomputable section
namespace Branching.Program.Paper.Encoded.HarmonicBound.Separation
open Finset Witness TraceBias Real Filter Coding Reconstruction
open scoped Classical Topology

set_option maxHeartbeats 1300000

/-- Least admissible prime, the two lower bounds and the converse with the same digits. -/
theorem first_rate (bhp : PrimeInterval) (δ η ε : ℝ)
    (dl : 21/40 < δ) (du : δ < 1) (hp : 0 < η) (ep : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, let n := 2^d; let q := first n
      ∃ _prime : Fact q.Prime, 3 ≤ n ∧ n < q ∧ q < 2*n ∧
        (∀ p : ℕ, n ≤ p → p.Prime → q ≤ p) ∧ Nat.clog 2 q = d+1 ∧
        BinaryAchieved q n δ η (1-δ+ε) True ∧
        BinaryAchieved q n δ η (min (1-δ) η+ε) (1-δ ≤ η) ∧
        Ceiling q n (d+1) δ η (min (1-δ) η) (2*(d+1:ℝ)+3*n+2) := by
  filter_upwards [Referee40.binary_first bhp δ η ε dl du hp ep] with d h
  obtain ⟨pr,big,lo,hi,least,z,b⟩ := h
  have e := word_width rfl lo hi.le
  refine ⟨pr,big,lo,hi,least,e,z,b,?_⟩
  simpa only [Nat.cast_add,Nat.cast_one] using
    ordinary_rate δ η (by omega : 2 ≤ 2^d) (by omega) e.symm

/-- No assumption about the existence of a prime at a prescribed distance
to the left of 2n is needed beyond the same left interval theorem. -/
theorem last_rate (bhp : PrimeInterval) (δ η : ℝ) :
    ∀ᶠ d : ℕ in atTop, let n := 2^d; let q := lastPrime n
      ∃ _prime : Fact q.Prime, 3 ≤ n ∧ n < q ∧ q < 2*n ∧
        (∀ p : ℕ, p < 2*n → p.Prime → p ≤ q) ∧ Nat.clog 2 q = d+1 ∧
        Ceiling q n (d+1) δ η (min ((40/21)*(1-δ)) η) (3*(d+1:ℝ)+7*n+2) := by
  filter_upwards [last_spec bhp] with d h
  obtain ⟨pr,big,lo,hi,last,near⟩ := h
  let : Fact (lastPrime (2^d)).Prime := ⟨pr⟩
  have e := word_width rfl lo hi.le
  refine ⟨⟨pr⟩,big,lo,hi,last,e,?_⟩
  have g := edge_rate δ η (by omega : 2 ≤ 2^d) (by omega) e.symm
    (by simpa only [Nat.cast_add,Nat.cast_one] using near)
  simpa only [Nat.cast_add,Nat.cast_one] using g

theorem strict_exponent (bhp : PrimeInterval) (δ η : ℝ)
    (dl : 21/40 < δ) (du : δ < 1) (sep : 1-δ < η) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ d : ℕ in atTop,
      let n := 2^d; let p := first n; let q := lastPrime n
      ∃ (_p : Fact p.Prime) (_q : Fact q.Prime),
        n < p ∧ p < 2*n ∧ n < q ∧ q < 2*n ∧
        Nat.clog 2 p = d+1 ∧ Nat.clog 2 q = d+1 ∧
        BinaryAchieved p n δ η (1-δ+a) True ∧
        Ceiling q n (d+1) δ η (1-δ+2*a) 0 := by
  let γ := min ((40/21)*(1-δ)) η
  have gap : 1-δ < γ := lt_min (by linarith) sep
  let a := (γ-(1-δ))/3
  have ap : 0 < a := by unfold a; linarith
  refine ⟨a,ap,?_⟩
  filter_upwards [first_rate bhp δ η a dl du (by linarith) ap,
    last_rate bhp δ η,eventual_cost (c:=11) ap] with d p q fee
  obtain ⟨pr,big,bot,top,_,pw,z,_,_⟩ := p
  obtain ⟨qr,_,lo,hi,_,qw,h⟩ := q
  refine ⟨pr,qr,bot,top,lo,hi,pw,qw,z,?_⟩
  intro V G T low err
  obtain ⟨pos,up⟩ := h V G T low err
  refine ⟨pos,up.trans (rpow_le_rpow_of_exponent_le (by norm_num) ?_)⟩
  let n := 2^d
  have dn : (d:ℝ)+1 ≤ n := by exact_mod_cast (Nat.lt_two_pow_self (n:=d))
  have hn : (3:ℝ) ≤ n := by exact_mod_cast big
  have hfee : 11*n ≤ a*(((n*(d+1):ℕ)):ℝ) := by
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    linarith only [mul_le_mul_of_nonneg_right fee (show (0:ℝ) ≤ n by linarith),
      mul_nonneg ap.le (Nat.cast_nonneg (α:=ℝ) n)]
  change -γ * (↑(n*(d+1):ℕ) : ℝ) + _ ≤ _
  have eq : 1-δ+2*a = γ-a := by unfold a; ring
  rw [eq]
  linarith

end Branching.Program.Paper.Encoded.HarmonicBound.Separation
end
