import LogRoom
import Mathlib.NumberTheory.Chebyshev

/-! There are primes with room for a reserved prefix. Only a lower
    bound for the prime counting function is needed. -/
noncomputable section
namespace Branching.Program.Paper.Encoded.Coding
open Finset Witness TraceBias Real Filter
open scoped Classical Topology

theorem gap {K m : ℕ} (posK : 1 ≤ K)
    (room : (K+1)^2 * 2^m + (K+1) < 2^K) :
    ∃ q : ℕ, q.Prime ∧ Nat.clog 2 q ≤ K ∧ q + 2^m ≤ 2^Nat.clog 2 q := by
  let W := Nat.clog 2
  by_contra! bad
  have u (q : ℕ) (h : q ∈ Nat.primesLE (2^K)) : W q ≤ K :=
    Nat.clog_le_of_le_pow (Nat.mem_primesLE.mp h).1
  have small : (Nat.primesLE (2^K)).card ≤ (K+1) * 2^m := by
    rw [← card_range (K+1),← card_range (2^m),← card_product]
    apply card_le_card_of_injOn (fun q ↦ (W q,2^W q - q))
    · intro q hq
      have b := bad q (Nat.mem_primesLE.mp hq).2 (u q hq)
      change 2^W q < _ at b
      have pm : 0 < 2^m := by positivity
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (u q hq)), mem_range.mpr (show 2^W q-q < 2^m by omega)⟩
    · intro q _ r _ e
      obtain ⟨we,de⟩ := Prod.mk.inj e
      have l : q ≤ 2^W q := Nat.le_pow_clog (by decide) _
      have h : r ≤ 2^W r := Nat.le_pow_clog (by decide) _
      rw [we] at l de
      omega
  rw [Nat.primesLE_card_eq_primeCounting] at small
  have v := Chebyshev.pi_ge (2^K)
  push_cast at v
  rw [log_pow] at v
  have l := log_pos (by norm_num : (1:ℝ)<2)
  have kp : (0:ℝ) < K := by exact_mod_cast posK
  have b := (div_le_iff₀ (by positivity)).mp v
  have c : log ((2:ℝ)^K+1) ≤ ((K:ℝ)+1)*log 2 := by
    rw [← Nat.cast_add_one,← log_pow,pow_succ]
    apply log_le_log (by positivity)
    linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=K)]
  have d : ((2^K : ℕ).primeCounting:ℝ) * K + (K+1) < (2:ℝ)^K := by
    norm_cast
    exact lt_of_le_of_lt (Nat.add_le_add_right
      ((Nat.mul_le_mul small (show K ≤ K+1 by omega)).trans_eq (by ring)) _) room
  linarith [mul_lt_mul_of_pos_right d l]

theorem primes (c : ℕ) : ∀ᶠ r : ℕ in atTop,
    ∃ q : ℕ, q.Prime ∧ Nat.clog 2 q ≤ (c+1)*r ∧ q + 2^(c*r) ≤ 2^Nat.clog 2 q := by
  have z := tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1:ℝ)<2)
  filter_upwards [z.eventually (gt_mem_nhds (by positivity : (0:ℝ)<1/(2*(c+2)^2))),
    eventually_ge_atTop 1] with r h hr
  have b : 2*((c+2)*r)^2 < 2^r := by
    have v := (div_lt_div_iff₀ (by positivity) (by positivity)).mp h
    rw [one_mul] at v
    have e : (2:ℝ)*(((c:ℝ)+2)*r)^2 < 2^r := by linarith
    exact_mod_cast e
  let k := (c+1)*r+1
  have u : k ≤ (c+2)*r := by unfold k; nlinarith
  have sk : 2*k^2 < 2^r := lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left u 2)) b
  apply gap (by nlinarith)
  rw [show (c+1)*r = c*r+r by ring,pow_add]
  have ke : k = c*r+r+1 := by unfold k; ring
  rw [← ke]
  change k^2 * 2^(c*r) + k < _
  have l : k ≤ k^2 * 2^(c*r) :=
    (Nat.le_self_pow (by decide : 2 ≠ 0) k).trans (Nat.le_mul_of_pos_right _ (by positivity))
  nlinarith [Nat.mul_lt_mul_of_pos_left sk (by positivity : 0 < 2^(c*r))]

end Branching.Program.Paper.Encoded.Coding
end
