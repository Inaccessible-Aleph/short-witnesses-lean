import MainResults
import FormulaMachine

/-! The same explicit function is also easy with a polynomial budget. -/
namespace Branching.Program.Family.Canonical

attribute [local instance] irr charTwo

theorem has_formula (N : ℕ) : Formula.Realizes (quartic N) := by
  by_cases h : 5 ≤ N
  · rw [formula h]
    apply Formula.chart_realizes
    let : Finite (K N) :=
      Finite.of_injective (ordered N).equivFun (ordered N).equivFun.injective
    let := Fintype.ofFinite (K N)
    intro x
    rw [←order_field N,Nat.card_eq_fintype_card]
    exact FiniteField.pow_card x
  · rw [small (Nat.lt_of_not_le h)]
    exact ⟨[],Nat.zero_le _,fun _ ↦ rfl⟩

theorem upper (N : ℕ) : Formula.Upper (quartic N) :=
  (has_formula N).upper

theorem hard_and_small (N : ℕ) (h : 5 ≤ N) :
    Bounds (quartic N) ∧ Formula.Realizes (quartic N) ∧ Formula.Upper (quartic N) :=
  ⟨bounds N h,has_formula N,upper N⟩

end Branching.Program.Family.Canonical
