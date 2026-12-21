import TightCodes
import Mathlib.NumberTheory.Bertrand

/-! A quantitative variant of the central-binomial proof of Bertrand's
postulate. We charge the last R integer positions separately. Compare
Mathlib.NumberTheory.Bertrand (Patrick Stevens and Bolton Bailey). -/
noncomputable section
namespace Branching.Program.Paper.Encoded.HarmonicBound
open Finset Filter Coding
open scoped Classical Topology
open Nat

def first (n : ℕ) := Nat.find (Nat.exists_infinite_primes n)
theorem first_spec (n : ℕ) : n ≤ first n ∧ (first n).Prime :=
  Nat.find_spec (Nat.exists_infinite_primes n)

theorem first_le {n p : ℕ} (h : n ≤ p) (hp : p.Prime) : first n ≤ p :=
  Nat.find_min' (Nat.exists_infinite_primes n) ⟨h,hp⟩

theorem binom_tail {n R : ℕ} (hn : 4 ≤ n) (late : 2*n < first n + R) :
    n.centralBinom ≤ (2*n)^R * ((2*n)^((2*n).sqrt) * 4^(2*n/3)) := by
  let f := fun p : ℕ ↦ p ^ n.centralBinom.factorization p
  let F := (range (2*n+1)).filter fun p ↦ f p ≠ 1
  have fp {p} (h : p ∈ F) : p.Prime := by
    by_contra z
    exact (mem_filter.mp h).2 (by simp [f,factorization_eq_zero_of_not_prime _ z])
  have budget (s : Finset ℕ) : ∏ p ∈ s, f p ≤ (2*n)^s.card := by
    rw [← prod_const]
    exact prod_le_prod (fun _ _ ↦ Nat.pow_factorization_choose_le (by omega))
  have E : n.centralBinom = ∏ p ∈ F, f p :=
    n.prod_pow_factorization_centralBinom.symm.trans (prod_filter_of_ne (fun _ _ h ↦ h)).symm
  rw [E,← prod_filter_mul_prod_filter_not F (fun p ↦ 2*n-R < p)]
  refine Nat.mul_le_mul ((budget _).trans (Nat.pow_le_pow_right (by omega) ?_)) ?_
  · have inc : F.filter (fun p ↦ 2*n-R < p) ⊆ Ioc (2*n-R) (2*n) := by
      intro p h
      obtain ⟨u,t⟩ := mem_filter.mp h
      exact mem_Ioc.mpr ⟨t,Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp u).1)⟩
    exact (card_le_card inc).trans (by rw [Nat.card_Ioc]; omega)
  let S := F.filter (fun p ↦ ¬2*n-R < p)
  rw [← prod_filter_mul_prod_filter_not S (· ≤ (2*n).sqrt)]
  refine Nat.mul_le_mul ((budget _).trans (Nat.pow_le_pow_right (by omega) ?_)) ?_
  · have inc : S.filter (· ≤ (2*n).sqrt) ⊆ Ioc 0 (2*n).sqrt := by
      intro p h
      obtain ⟨u,t⟩ := mem_filter.mp h
      exact mem_Ioc.mpr ⟨(fp (mem_filter.mp u).1).pos,t⟩
    exact (card_le_card inc).trans (by rw [Nat.card_Ioc]; omega)
  refine le_trans ?_ (primorial_le_four_pow (2*n/3))
  refine (prod_le_prod (fun p hp ↦ (?_ : f p ≤ p))).trans ?_
  · obtain ⟨a,b⟩ := mem_filter.mp hp
    have h := fp (mem_filter.mp a).1
    apply (Nat.pow_le_pow_right h.pos (show n.centralBinom.factorization p ≤ 1 from
      Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (lt_of_not_ge b)))).trans
    simp
  apply Finset.prod_le_prod_of_subset_of_one_le
  · intro p hp
    obtain ⟨a,b⟩ := mem_filter.mp (mem_filter.mp hp).1
    have h := fp a
    refine mem_filter.mpr ⟨mem_range.mpr ?_,h⟩
    have u : p ≤ n := by
      by_contra! g
      have := first_le g.le h
      omega
    by_contra! r
    have z := Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul
      (by omega : 2<n) u (by omega)
    exact (mem_filter.mp a).2 (by simp [f,z])
  · exact fun _ hp _ ↦ (mem_filter.mp hp).2.one_lt.le

theorem gap {n w t m : ℕ} (hn : 4 ≤ n) (eq : 2^w = 2*n)
    (add : t+m=w) (lt : t ≤ m) (cost : 12*w ≤ 2^t) :
    first n + 2^m ≤ 2*n := by
  by_contra! z
  have s : (2*n).sqrt ≤ 2^m := by
    have a : (2*n).sqrt * (2*n).sqrt ≤ 2^m * 2^m := (Nat.sqrt_le _).trans (by
      rw [← eq,← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega))
    by_contra! b
    exact a.not_gt (Nat.mul_self_lt_mul_self b)
  have room : 4*(w*(1+2^m+(2*n).sqrt)) ≤ 2*n := by
    have a := Nat.mul_le_mul_right (2^m) cost
    rw [← pow_add,add,eq] at a
    have p : 0 < 2^m := by positivity
    nlinarith [Nat.mul_le_mul_left w (show 1+2^m+(2*n).sqrt ≤ 3*2^m by omega)]
  have r := (Nat.four_pow_lt_mul_centralBinom n hn).trans_le
    (Nat.mul_le_mul (show n ≤ 2*n by omega) (binom_tail hn z))
  have h : (2*n) * ((2*n)^(2^m) * ((2*n)^((2*n).sqrt) * 4^(2*n/3))) ≤ 4^n := by
    calc
      _ = (2*n)^(1+2^m+(2*n).sqrt) * 4^(2*n/3) := by rw [pow_add,pow_add,pow_one]; ring
      _ = 2^(w*(1+2^m+(2*n).sqrt) + 2*(2*n/3)) := by
        rw [pow_add (2:ℕ),pow_mul (2:ℕ),eq,pow_mul (2:ℕ)]; norm_num
      _ ≤ 2^(2*n) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = _ := by rw [pow_mul]; norm_num
  exact r.not_ge h

theorem exp_cost (c : ℕ) {t : ℕ} (big : 96*(c+1)+4 ≤ t) :
    12*((c+1)*(t+1)) ≤ 2^t := by
  have p := Nat.choose_le_two_pow t 2
  rw [Nat.choose_two_right] at p
  have h := Nat.mul_le_mul_right t big
  have e : t*(t-1)+t = t*t := by
    nth_rw 3 [← mul_one t]
    rw [← mul_add,Nat.sub_add_cancel (by omega)]
  have r : t*(t-1) ≤ 2*2^t+1 := by omega
  nlinarith [Nat.mul_le_mul_left (c+1) (show 1 ≤ t by omega)]

end Branching.Program.Paper.Encoded.HarmonicBound
end
