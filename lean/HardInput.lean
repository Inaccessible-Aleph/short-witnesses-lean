import WitnessTime
import DenseFiber

/-! An actual hard positive input at each sufficiently large length.
Polynomial size is measured in vertices, with arbitrary fixed exponent. -/
noncomputable section
namespace Branching.Program.Paper.Time
open TraceBias Witness Witness.Graph Family.Canonical Real Filter
open scoped Classical

variable {N : ℕ} {Q : Type} [Fintype Q]

omit [Fintype Q] in
theorem attain (G : Graph (Fin N) Q) {L : Finset (Bits (Fin N))} (ne : L.Nonempty)
    (a : ℝ) (all : ∀ t : ℕ, (∀ x ∈ L, G.Short t x) → a ≤ t) :
    ∃ x ∈ L, ∀ w, G.Walk G.source w G.sink → Fits x w → a ≤ w.length := by
  by_cases h : 0 < a
  · by_contra! fail
    have k := all (⌈a⌉₊-1) (fun x hx ↦ by
      obtain ⟨w,p,f,l⟩ := fail x hx
      have m := Nat.lt_ceil.mpr l
      exact ⟨w,p,f,by omega⟩)
    have m : ⌈a⌉₊ ≤ ⌈a⌉₊-1 := Nat.ceil_le.mpr k
    have := Nat.ceil_pos.mpr h
    omega
  · obtain ⟨x,hx⟩ := ne
    exact ⟨x,hx,fun _ _ _ ↦ (le_of_not_gt h).trans (Nat.cast_nonneg _)⟩

end Branching.Program.Paper.Time
