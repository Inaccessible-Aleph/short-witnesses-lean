import UnitVector
import EarlyPowers
import CycleDeletion
import PrefixErrorRates
import EarlyAcceptance

/-! The unit-row example rules out a linear exponent above one fifth. -/
noncomputable section
namespace Branching.Program.Fast
open Family Family.Formula Family.Canonical TraceBias Witness Real Filter Time
open scoped Classical

variable {N : ℕ}

private theorem fiber_lower (b : Bool) (L : Finset (Bits (Fin N)))
    (many : 2^N ≤ L.card * 2^(N/5+3)) (good : ∀ x ∈ L, quartic N x = b)
    (E : Finset (Bits (Fin N))) (sub : L ⊆ E) :
    (fiber N b).Nonempty ∧
    (2:ℝ)^(-((N/5:ℕ):ℝ)-3) ≤ (E.card:ℝ) / (fiber N b).card := by
  have lp : L.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.card_empty,zero_mul] at many
    exact (not_le_of_gt (by positivity)) many
  obtain ⟨a,ha⟩ := lp
  have ne : (fiber N b).Nonempty := ⟨a,in_fiber.mpr (good a ha)⟩
  have size : (fiber N b).card ≤ 2^N := by
    simpa [Bits] using Finset.card_le_univ (fiber N b)
  have bound := size.trans (many.trans (Nat.mul_le_mul_right _ (Finset.card_le_card sub)))
  refine ⟨ne,(le_div_iff₀ (by exact_mod_cast Finset.card_pos.mpr ne :
    (0:ℝ) < (fiber N b).card)).mpr ?_⟩
  rw [show -((N/5:ℕ):ℝ)-3 = -((N/5+3:ℕ):ℝ) by push_cast; ring,
    rpow_neg (by norm_num : (0:ℝ) ≤ 2),rpow_natCast,inv_mul_eq_div]
  exact (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast bound)

/-- Proposition 6 at the finite threshold, measured on the positive fiber. -/
theorem finite_unit (hn : 4096 ≤ N/5) :
    ∃ i ∈ left N, ∀ b : Bool,
      ∃ (Q : Type) (_inst : Fintype Q) (G : Graph (Fin N) Q) (ρ : Q → ℕ),
        (∀ a l d, G.edge a l d → ρ d < ρ a) ∧ Fintype.card Q ≤ 8192*N^6 ∧
        (∀ x, G.Accepts x ↔ quartic N x = b) ∧
        (∀ x, UnitRow.target i b x → G.Short N x) ∧ (fiber N b).Nonempty ∧
        (2:ℝ)^(-((N/5:ℕ):ℝ)-3) ≤ ((quick G b N).card:ℝ) / (fiber N b).card := by
  obtain ⟨i,hi,all⟩ := exact_dag hn
  refine ⟨i,hi,fun b ↦ ?_⟩
  obtain ⟨Q,fq,G,ρ,d,size,eq,sh,many⟩ := all b
  refine ⟨Q,fq,G,ρ,d,size,eq,sh,?_⟩
  apply fiber_lower b _ many (fun _ hx ↦ (Finset.mem_filter.mp hx).2.2)
  intro x hx
  have y := (Finset.mem_filter.mp hx).2
  simpa only [quick,events,Finset.mem_filter,Finset.mem_univ,true_and] using
    And.intro y.2 (sh x y)

end Branching.Program.Fast
end
