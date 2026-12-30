import StatePrediction
import QuarticPrecision

/-! A single fixed register program with the original, the additive, and
the near-leading precision bounds on the Boolean cube. -/
namespace Branching.Program.Family.Uniform
open Canonical
attribute [local instance] Canonical.irr Canonical.charTwo

theorem sharp_precision (N : ℕ) : Quartic.Sharp (output fixedProgram N) := by
  rw [output_eq]
  by_cases hn : 5 ≤ N
  · rw [formula hn]
    let : Finite (K N) :=
      Finite.of_injective (ordered N).equivFun (ordered N).equivFun.injective
    let := Fintype.ofFinite (K N)
    apply Quartic.chart_sharp
    intro x
    rw [←order_field N,Nat.card_eq_fintype_card]
    exact FiniteField.pow_card x
  · rename_i Q l k S B T
    intro _ _ _ hb h
    have hh := Nat.lt_of_lt_of_le (Branching.Program.Dyadic.p2 _) (Quartic.SparseTable.base hb h)
    omega

theorem direct_precision (N : ℕ) : Quartic.Direct (output fixedProgram N) :=
  Quartic.Sharp.direct (sharp_precision N)

theorem full_scale : Result fixedProgram ∧
    ∀ N, Quartic.Precision (output fixedProgram N) ∧ Quartic.Sharp (output fixedProgram N) ∧
      Quartic.Direct (output fixedProgram N) :=
  ⟨fixed_result,fun N ↦ ⟨additive_precision N,sharp_precision N,direct_precision N⟩⟩

end Branching.Program.Family.Uniform
