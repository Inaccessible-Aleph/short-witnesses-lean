import QProbeReadout
import UniformMain

/-! The very same fixed register program also satisfies the additive
space and precision tradeoff on the Boolean cube. -/
namespace Branching.Program.Family.Uniform
open Canonical
attribute [local instance] Canonical.irr Canonical.charTwo

theorem additive_precision (N : ℕ) : Quartic.Precision (output fixedProgram N) := by
  rw [output_eq]
  by_cases hn : 5 ≤ N
  · rw [formula hn]
    let : Finite (K N) :=
      Finite.of_injective (ordered N).equivFun (ordered N).equivFun.injective
    let := Fintype.ofFinite (K N)
    apply Quartic.chart_precision
    intro x
    rw [←order_field N,Nat.card_eq_fintype_card]
    exact FiniteField.pow_card x
  · rename_i Q k S B T
    intro hb h
    have hh := Nat.lt_of_lt_of_le
      (Nat.mul_pos (Branching.Program.Dyadic.p2 _) (show 0 < S+B by omega)) h
    omega

theorem fine_scale : Result fixedProgram ∧ ∀ N, Quartic.Precision (output fixedProgram N) :=
  ⟨fixed_result,additive_precision⟩

end Branching.Program.Family.Uniform
