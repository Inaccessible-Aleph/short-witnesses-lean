import TripleCosts

/-!
# A short test list for a long sequence of poles

If 2^(4z) t ≤ q m, choose s roughly 2zt/m. This permits t much
larger than q, but still makes degrees of dual probes small.
-/
namespace Branching.Program.Three
open Branching.Program.Dyadic

variable {t m q z s : Nat}

def bitsNeeded (k : Nat) := 48*k+96

theorem le_power (m : Nat) : m ≤ 2^m := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    rw [Nat.pow_succ]
    have := p2 m
    omega

theorem probe_size (hz : 4 ≤ z) (ht : 0 < t) (card : q = 2^m)
    (size : 2^(4*z)*t ≤ q*m) :
    ∃ s, 1 ≤ s ∧ s ≤ t ∧ 2^(z+1)*s ≤ q ∧ z*s+z*t ≤ m*s := by
  have p := p2 m
  have m₁ := le_power m
  have qq : q*m ≤ 2^(m+m) := by
    rw [card,Nat.pow_add]
    exact Nat.mul_le_mul_left _ m₁
  have big := Nat.le_trans (Nat.le_mul_of_pos_right _ ht) (Nat.le_trans size qq)
  have u := (Nat.pow_le_pow_iff_right (show 1 < 2 by decide)).mp big
  have mz : 2*z ≤ m := by omega
  have pm : 0 < m := by omega
  let s := (2*z*t-1)/m+1
  have v := Nat.div_add_mod (2*z*t-1) m
  have r := Nat.mod_lt (2*z*t-1) pm
  have val : 2*z*t ≤ m*s ∧ m*s ≤ 2*z*t+m := by
    unfold s
    rw [Nat.mul_succ]
    omega
  have st : s ≤ t := by
    have h := Nat.mul_le_mul_right t mz
    have k : (2*z*t-1)/m < t := (Nat.div_lt_iff_lt_mul pm).mpr
      (by rw [Nat.mul_comm t m]; have := Nat.mul_pos (by omega : 0 < 2*z) ht; omega)
    exact k
  have money : z*s+z*t ≤ m*s := by
    have a := Nat.mul_le_mul_left z st
    rw [Nat.mul_assoc] at val
    omega
  refine ⟨s,Nat.succ_pos _,st,?_,money⟩
  have a : 2*(2^(z+1)*(2*z*t)) ≤ q*m := by
    have k : 2^(z+1)*(2*z) ≤ 2^(4*z-1) := by
      apply Nat.le_trans (Nat.mul_le_mul_left _ (le_power (2*z)))
      rw [←Nat.pow_add]
      exact p2_le (by omega)
    rw [←Nat.mul_assoc (2^(z+1)),←Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_right t (Nat.mul_le_mul_left 2 k))
    rw [Nat.mul_comm 2,←Nat.pow_succ,show (4*z-1).succ=4*z by omega]
    exact size
  have b : 2*(2^(z+1)*m) ≤ q*m := by
    rw [←Nat.mul_assoc,Nat.mul_comm 2,←Nat.pow_succ,card]
    exact Nat.mul_le_mul_right _ (p2_le (by omega))
  have c := Nat.mul_le_mul_left (2^(z+1)) val.2
  rw [Nat.mul_add _ (2*z*t) m,Nat.mul_left_comm (2^(z+1)) m s] at c
  apply Nat.le_of_mul_le_mul_left _ pm
  rw [Nat.mul_comm m q]
  omega

theorem rate_cost (k t : Nat) (ht : 0 < t) :
    5*tiny (bitsNeeded k*t) ≤ tiny ((48*k+80)*t) := by
  have h : 3+(48*k+80)*t ≤ bitsNeeded k*t := by
    unfold bitsNeeded
    rw [Nat.add_mul,Nat.add_mul]
    omega
  have r := shift_small h
  rw [show big 3 = 8 by decide +kernel] at r
  have := tiny_nn (bitsNeeded k*t)
  grind

end Branching.Program.Three
