import FiniteRates
import LogRoom

/-! Both upper bounds with quantifiers uniform in the field and the graph. -/
noncomputable section
namespace Branching.Program.Paper.Encoded.Coding
open Finset Witness TraceBias Real Filter
open scoped Classical Topology

theorem binary_injective {q w : ℕ} [Fact q.Prime] (room : q ≤ 2^w) :
    Function.Injective (fun x : ZMod q ↦ fun i : Fin w ↦ x.val.testBit i.val) := by
  intro x y h
  apply ZMod.val_injective
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases l : j < w
  · exact congrFun h ⟨j,l⟩
  have u := room.trans (Nat.pow_le_pow_right (by decide) (le_of_not_gt l))
  rw [Nat.testBit_lt_two_pow ((ZMod.val_lt x).trans_le u),
      Nat.testBit_lt_two_pow ((ZMod.val_lt y).trans_le u)]

end Branching.Program.Paper.Encoded.Coding
end
