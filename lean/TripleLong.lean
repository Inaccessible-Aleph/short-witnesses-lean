import TriplePayment
import TripleFinite

/-!
# Correlation for the full row-sum scale

The hypothesis on t here is in terms of q m. Long strings are
tested on a shorter tuple of distinct roots.
-/
open Lean.Grind
namespace Branching.Program.Three
open TraceBias TraceBias.Cube Triple Branching.Program.Dyadic Color
open scoped Classical

variable {F K Q : Type} {k B S T t m : Nat}

namespace Deck

variable [Field F] [IsCharP F 2] (D : Deck F) (L : Layout K F)

theorem long_average (period : ∀ x : F, x^(2^m) = x) (odd : ∃ i, m = 2*i+1)
    (card : D.items.length = 2^m) (ht : 0 < t)
    (size : 2^(4*bitsNeeded k)*t ≤ D.items.length*m) :
    (D.average t fun b ↦ D.average t fun a ↦ sq ((D.rate a b)^t)) ≤
      eighth (cutoff k t * cutoff k t * cutoff k t * tiny t) := by
  let z := bitsNeeded k
  have hz : 4 ≤ z := by unfold z bitsNeeded; omega
  obtain ⟨s,_,st,r,c⟩ := probe_size hz ht card size
  have h := D.payment_mean period odd card st r c
  let P := D.average t
  have av : IsAverage P := D.average_avg t
  let f := D.payment z s
  have u : (P fun b ↦ P fun a ↦ sq ((D.rate a b)^t)) ≤
      P fun b ↦ P fun a ↦ tiny (z*t) + f a + f b := by
    apply P.mono
    intro b
    apply P.mono
    intro a
    exact D.charge_long hz r t a b
  refine Rat.le_trans u ?_
  rw [show (fun b ↦ P fun a ↦ tiny (z*t) + f a + f b) =
      (fun b ↦ tiny (z*t) + P f + f b) by
        funext b; rw [P.add, P.add, av.const, av.const]]
  rw [P.add, av.const,eighth_cutoff]
  refine Rat.le_trans ?_ (rate_cost k t ht)
  unfold P f z
  grind

theorem long_bias (period : ∀ x : F, x^(2^m) = x) (odd : ∃ i, m = 2*i+1)
    (card : D.items.length = 2^m) (all : List K) (ha : ∀ i, i ∈ all)
    (ht : 0 < t) (size : 2^(4*bitsNeeded k)*t ≤ D.items.length*m) :
    Bias (law all) (D.arm L.u t) (D.arm L.v t) (D.arm L.w t) (cutoff k t) (tiny t)
      (D.chi L m) := by
  refine ⟨law_avg _, act_preserves _ _ _ _ _ ha, act_preserves _ _ _ _ _ ha,
    act_preserves _ _ _ _ _ ha, tiny_pos _, tiny_nn _, ?_, ?_⟩
  · intro x
    unfold chi
    cases D.out L m x <;> decide
  · apply (law_avg all).bound
    intro x
    change cube (draws D.cell t) (draws D.cell t) (draws D.cell t) (D.test L m t x) ≤ _
    rw [D.corners L period odd]
    exact D.long_average period odd card ht size

omit [IsCharP F 2] [Field F] in
theorem rows_fit (card : D.items.length = 2^m) :
    D.items.length*m ≤ D.grid.length := by
  rw [D.grid_size]
  exact Nat.mul_le_mul_left _ (by rw [card]; exact le_power _)

end Deck

theorem long_slot_eq (k S B : Nat) :
    2^(4*bitsNeeded k) * slots k S B = 2^(194*k+390)*(k+1)*(S+1)*B := by
  rw [slots, segments, show 194*k+390 = 4*bitsNeeded k+(2*k+6) by unfold bitsNeeded; omega,
    Nat.pow_add 2 (4*bitsNeeded k)]
  grind

variable [Field F] [IsCharP F 2] (D : Deck F) (L : Layout K F)
  (all : List K) (A : Machine K Q)

theorem long_correlation (ha : ∀ i, i ∈ all) (qs : List Q) (hq : ∀ q, q ∈ qs)
    (states : qs.length ≤ 2^S) (period : ∀ x : F, x^(2^m) = x)
    (odd : ∃ i, m = 2*i+1) (card : D.items.length = 2^m) (hb : 0 < B)
    (size : 2^(194*k+390)*(k+1)*(S+1)*B ≤ D.items.length*m) (time : T ≤ k * D.grid.length) :
    -(4*tiny B) ≤ law all (signed D L A m T) ∧ law all (signed D L A m T) ≤ 4*tiny B := by
  rw [← long_slot_eq] at size
  have hp := Nat.lt_of_lt_of_le hb (segment_lower k B)
  have ht := Nat.lt_of_lt_of_le hp (slot_lower k S B)
  have full := Nat.le_trans size (D.rows_fit card)
  have w : segments k B ≤ D.grid.length ∧ 2^(2*k+2) ≤ D.grid.length := by
    exact ⟨Nat.le_trans (slot_lower k S B) (Nat.le_trans (Nat.le_mul_of_pos_left _ (p2 _)) full),
      Nat.le_trans (p2_le (by unfold bitsNeeded; omega))
        (Nat.le_trans (Nat.le_mul_of_pos_right _ ht) full)⟩
  have nn := Nat.lt_of_lt_of_le hp w.1
  obtain ⟨ns,np,nt,nc⟩ := schedule T _ hp
  have u := D.long_bias L period odd card all ha ht size
  have h := tail false D.grid.length ns.sum (T / segments k B + 1) k (2*k) B nn
    (by rw [nt, Nat.mul_comm]; exact time) (red_ge k) (fits w.1 time)
  have v := global_bound A _ _ _ _ _ ns u qs hq
    (grid_safe D L.u L.iu _ k w.2) (grid_safe D L.v L.iv _ k w.2)
    (grid_safe D L.w L.iw _ k w.2) nc (List.length_map ..) (List.length_map ..)
      (List.length_map ..) h
  unfold target at v
  rw [np, nt] at v
  have e := price states k B
  unfold signed
  grind

end Branching.Program.Three
