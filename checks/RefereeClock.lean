import PaperContinuous

open Filter Real
open scoped Topology Classical
namespace Referee

theorem clockAtPublishedType (K₀ δ : ℝ) (_min : 1 ≤ K₀) (pos : 0 < δ) (_max : δ < 1) :
    ∃ C : ℕ, 0 < C ∧
      ∀ (p : ℕ → ℕ) (Ω : ∀ n, Finset (Fin n → Bool)) (U : ∀ n, Finset (Fin n))
        (f : ∀ n, Fin (p n) → (Fin n → Bool) → ℕ) (c : ∀ n, Fin (p n) → ℕ → Fin n → Option Bool),
      Tendsto p atTop atTop →
      Tendsto (fun n : ℕ ↦ ((n:ℝ) - logb 2 (Ω n).card) / n) atTop (𝓝 0) →
      (∀ᶠ n in atTop, (Ω n).Nonempty ∧ n ≤ 2*(U n).card ∧
        (∀ i, ∀ x ∈ Ω n, ∀ v e, c n i (f n i x) v = some e → x v = e) ∧
        (∀ i, ∀ x ∈ Ω n, ∀ y ∈ Ω n, f n i x < f n i y →
          ∃ v e, c n i (f n i x) v = some e ∧ y v ≠ e) ∧
        ∀ x ∈ Ω n, ((∑ i, (Finset.univ.filter fun v ↦
          (c n i (f n i x) v).isSome).card : ℕ) : ℝ) ≤ K₀*(U n).card) →
      ∃ (B : ∀ n, Finset (Fin (p n))) (j : ℕ → ℕ),
        Tendsto (fun n ↦ (j n : ℝ)/n) atTop (𝓝 0) ∧
        Tendsto (fun n : ℕ ↦ ((n:ℝ) - logb 2 (Ω n).card + Real.sqrt n)/j n)
          atTop (𝓝 0) ∧
        ∀ᶠ n in atTop, ((B n).card : ℝ) ≤ δ*p n ∧ 0 < j n ∧ j n ≤ (U n).card ∧
          ((2:Rat)^(C*j n))⁻¹ ≤
            (∑ x ∈ Ω n, (((U n).card.choose (j n) : ℕ) : Rat)⁻¹ *
              ∑ T ∈ (U n).powersetCard (j n),
                (if (let y := fun i ↦ if i ∈ T then !(x i) else x i
                     y ∈ Ω n ∧ ∀ i ∉ B n, f n i y = f n i x)
                  then (1:Rat) else 0)) / (Ω n).card  :=
  Branching.Program.Paper.ClockProof.clock_lemma4 K₀ δ _min pos _max

#check clockAtPublishedType
#print axioms clockAtPublishedType
end Referee
