import MixedFirst
import Equality

noncomputable section
namespace Branching.Program.Paper.Encoded.HarmonicBound.Separation
open Finset Witness TraceBias Real Filter Coding Reconstruction
open scoped Classical Topology

set_option maxHeartbeats 1300000

/-- Rightmost prime below the next dyadic boundary. -/
def lastPrime (n : ℕ) := Nat.findGreatest Nat.Prime (2*n-1)

theorem last_spec (bhp : PrimeInterval) :
    ∀ᶠ d : ℕ in atTop, let n := 2^d; let q := lastPrime n
      q.Prime ∧ 3 ≤ n ∧ n < q ∧ q < 2*n ∧
      (∀ p : ℕ, p < 2*n → p.Prime → p ≤ q) ∧
      (2:ℝ)^(d+1) ≤ (q:ℝ) + 2^((21/40:ℝ)*(d+1:ℝ)) := by
  obtain ⟨x₀,spec⟩ := eventually_atTop.mp bhp
  obtain ⟨m,b⟩ := exists_nat_gt x₀
  filter_upwards [eventually_ge_atTop m,eventually_ge_atTop 3] with d hd big
  let n := 2^d
  let q := lastPrime n
  have dn : d < n := Nat.lt_two_pow_self
  have mx : m ≤ 2^(d+1) := by
    have := Nat.lt_two_pow_self (n:=d+1)
    omega
  have X : 2^(d+1) = 2*n := by rw [pow_succ]; exact Nat.mul_comm _ _
  obtain ⟨p,pr,lo,hi⟩ := spec ((2:ℝ)^(d+1)) (b.le.trans (by exact_mod_cast mx))
  have e : ((2:ℝ)^(d+1))^((21:ℝ)/40) = (2:ℝ)^((21/40:ℝ)*(d+1:ℝ)) := by
    rw [← rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
    push_cast
    rw [mul_comm ((d:ℝ)+1)]
  have gap : ((2:ℝ)^(d+1))^((21:ℝ)/40) < n := by
    rw [e]
    unfold n
    push_cast
    rw [← rpow_natCast]
    apply rpow_lt_rpow_of_exponent_lt (by norm_num)
    linarith [show (3:ℝ) ≤ d by exact_mod_cast big]
  have top : p < 2*n := by
    have u : p ≤ 2^(d+1) := by exact_mod_cast hi
    rw [← X]
    refine lt_of_le_of_ne u fun he ↦ ?_
    have v := (pr.pow_eq_iff.mp he.symm).2
    omega
  have low : n < p := by
    have h : (2:ℝ)^(d+1) = 2*n := by exact_mod_cast X
    exact_mod_cast (show (n:ℝ) < p by linarith)
  have existsP : p ≤ 2*n-1 := by omega
  have prime : q.Prime := Nat.findGreatest_spec existsP pr
  have best (r) (h : r < 2*n) (hr : r.Prime) : r ≤ q :=
    Nat.le_findGreatest (by omega) hr
  have qp := best _ top pr
  have bound : q ≤ 2*n-1 := Nat.findGreatest_le _
  have topq : q < 2*n := by omega
  refine ⟨prime,by omega,low.trans_le qp,topq,best,?_⟩
  change (2:ℝ)^(d+1) ≤ (q:ℝ) + _
  rw [← e]
  linarith [show (p:ℝ) ≤ q by exact_mod_cast qp]

theorem error_closed (δ η ε : ℝ) (hp : 0 < η) (small : δ < 1) (gap : η ≤ δ) (ep : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ q : ℕ, ∀ [Fact q.Prime], 2^d < q → q ≤ 2*2^d →
      BinaryAchieved q (2^d) δ η (η+ε) False := by
  rcases gap.eq_or_lt with h|h
  · subst η
    exact Referee40.error_equal δ ε hp small ep
  · exact error_digits δ η ε hp (h.trans small) h ep

end Branching.Program.Paper.Encoded.HarmonicBound.Separation
end
