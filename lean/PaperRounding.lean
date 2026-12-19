import PaperLimits
import PaperCube

/-!
# Converting cardinality hypotheses to the dyadic probability bounds

The probability of the entire error event is used. No restriction is imposed
on the lengths of erroneous witnesses.
-/

noncomputable section
namespace Branching.Program.Paper
open TraceBias TraceBias.Cube Information Witness Witness.Graph Real
open scoped Classical

variable {N : ℕ} {η : ℝ}

def deficit (N c : ℕ) := (N:ℝ) - logb 2 c

theorem event_real (E : Bits (Fin N) → Prop) :
    ((events E).card : ℝ) =
      (2:ℝ)^N * (law (List.finRange N) (fun x ↦ ind (E x)) : ℝ) := by
  have a := congrArg (fun z : Rat ↦ (z:ℝ)) (count_inputs E)
  push_cast at a
  exact a

theorem deficit_nonneg (L : Finset (Bits (Fin N))) (ne : L.Nonempty) :
    0 ≤ deficit N L.card := by
  have h : L.card ≤ 2^N := by
    simpa [Bits,Fintype.card_fun] using L.card_le_univ
  refine sub_nonneg.mpr ?_
  have v : 0 < (L.card:ℝ) := by exact_mod_cast ne.card_pos
  rw [logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) v,rpow_natCast]
  exact_mod_cast h

theorem event_low (E : Bits (Fin N) → Prop) (L : Finset (Bits (Fin N)))
    (ne : L.Nonempty) (sub : ∀ x ∈ L, E x) :
    ((2:Rat)^⌈deficit N L.card⌉₊)⁻¹ ≤ law (List.finRange N) (fun x ↦ ind (E x)) := by
  let d := ⌈deficit N L.card⌉₊
  have h : L ⊆ events E := fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ x,sub x hx⟩
  have size : (L.card:ℝ) ≤ (events E).card := by exact_mod_cast Finset.card_le_card h
  have v : 0 < (L.card:ℝ) := by exact_mod_cast ne.card_pos
  have he : (N:ℝ) - d ≤ logb 2 L.card := by
    have z : (N:ℝ) - logb 2 L.card ≤ d := Nat.le_ceil (deficit N L.card)
    linarith
  have a := (le_logb_iff_rpow_le (by norm_num : (1:ℝ)<2) v).mp he
  rw [Real.rpow_sub (by norm_num : (0:ℝ)<2),rpow_natCast,rpow_natCast,div_eq_mul_inv] at a
  rw [event_real] at size
  apply (Rat.cast_le (K:=ℝ)).mp
  push_cast
  exact le_of_mul_le_mul_left (a.trans size) (by positivity : (0:ℝ)<2^N)

theorem event_high (E : Bits (Fin N) → Prop) (pos : 0 < η) {h : ℕ}
    (cut : 1 / η ≤ (h:ℝ))
    (small : ((events E).card:ℝ) ≤ (2:ℝ)^((1-η)*N)) :
    law (List.finRange N) (fun x ↦ ind (E x)) ≤ ((2:Rat)^(N/h))⁻¹ := by
  have f : ((N/h : ℕ) : ℝ) * h ≤ N := by exact_mod_cast Nat.div_mul_le_self N h
  have g : 1 ≤ h * η := (div_le_iff₀ pos).mp cut
  have b : ((N/h : ℕ) : ℝ) ≤ η*N := by
    calc
      _ ≤ ((N/h : ℕ) : ℝ) * (h*η) := le_mul_of_one_le_right (by positivity) g
      _ = ((N/h : ℕ) : ℝ) * h * η := (mul_assoc _ _ _).symm
      _ ≤ N*η := mul_le_mul_of_nonneg_right f pos.le
      _ = _ := mul_comm _ _
  have u := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (show (1-η)*N ≤ (N:ℝ) - ((N/h : ℕ) : ℝ) by linarith)
  rw [Real.rpow_sub (by norm_num : (0:ℝ)<2),rpow_natCast,rpow_natCast,div_eq_mul_inv] at u
  rw [event_real] at small
  apply (Rat.cast_le (K:=ℝ)).mp
  push_cast
  exact le_of_mul_le_mul_left (small.trans u) (by positivity : (0:ℝ)<2^N)

theorem absorb_rounding {C : ℕ} {s a : ℝ} (hc : 0 < C) (large : 8*C ≤ N)
    (hs : 0 ≤ s) (ha : 0 ≤ a) (bound : N < C * (⌈a⌉₊ + ⌈s⌉₊ + 2)) :
    (1/(2*C:ℝ)) * N ≤ s+a := by
  have h : (N:ℝ) < C * ((⌈a⌉₊:ℝ) + (⌈s⌉₊:ℝ) + 2) := by exact_mod_cast bound
  have c : 0 < (C:ℝ) := by exact_mod_cast hc
  have b : 8 * (C:ℝ) ≤ N := by exact_mod_cast large
  have f := mul_lt_mul_of_pos_left
    (add_lt_add (Nat.ceil_lt_add_one ha) (Nat.ceil_lt_add_one hs)) c
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith

end Branching.Program.Paper
