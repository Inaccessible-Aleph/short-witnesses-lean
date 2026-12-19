import RareErrors
import PaperRounding

/-!
# Theorem 1 with real space, witness length multiplier and error exponent

The threshold and coefficient are chosen before N, the graph and the set L.
-/

noncomputable section
namespace Branching.Program.Paper
open TraceBias Witness Witness.Graph Information Family.Canonical

/-- The error count includes every accepted input of the wrong sign. -/
theorem short_witnesses (K η : ℝ) (pos : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (Q : Type) [Fintype Q]
      (G : Graph (Fin N) Q) (b : Bool) (S : ℝ), 0 ≤ S →
      (Fintype.card Q : ℝ) ≤ (2:ℝ)^S →
      ((events (fun x ↦ G.Accepts x ∧ quartic N x ≠ b)).card : ℝ) ≤ (2:ℝ)^((1-η)*N) →
      ∀ L : Finset (Bits (Fin N)), L.Nonempty →
      (∀ x ∈ L, quartic N x = b ∧ ∃ w, G.Walk G.source w G.sink ∧ Fits x w ∧
        (w.length:ℝ) ≤ K*N) →
      c*N ≤ S + (N:ℝ) - Real.logb 2 L.card := by
  let t := ⌈K⌉₊
  let h := max (ratio t) ⌈1/η⌉₊
  let p := slotCount h
  let C := 80*(p+1)*reserve p
  have hc : 0 < C :=
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (reserve_pos _)
  refine ⟨1/(2*C:ℝ),one_div_pos.mpr (mul_pos (by norm_num) (Nat.cast_pos.mpr hc)),
    5+5*(reserve p*reserve p)+8*C,?_⟩
  intro N hn Q fq G b S hs space err L ne good
  have size : Fintype.card Q ≤ 2^⌈S⌉₊ := by
    have z := space.trans (Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ) ≤ 2) (Nat.le_ceil S))
    rw [Real.rpow_natCast] at z
    exact_mod_cast z
  have low : ∀ x ∈ L, G.Short (t*N) x := by
    intro x hx
    obtain ⟨_,w,hw,fit,len⟩ := good x hx
    refine ⟨w,hw,fit,?_⟩
    have a := len.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil K)
      (Nat.cast_nonneg (α:=ℝ) N))
    exact_mod_cast a
  have cut : 1 / η ≤ (h:ℝ) := (Nat.le_ceil _).trans
    (Nat.cast_le.mpr (le_max_right _ _))
  have z : N < C * (⌈deficit N L.card⌉₊ + ⌈S⌉₊ + 2) :=
    Review.exponential_error (by omega) G b size (show ratio t ≤ h from le_max_left _ _)
      (rfl : p = slotCount h) (by omega) (event_low _ L ne low) (event_high _ pos cut err)
  rw [add_sub_assoc]
  exact absorb_rounding hc (by omega) hs (deficit_nonneg L ne) z

end Branching.Program.Paper
