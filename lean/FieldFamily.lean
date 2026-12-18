import FamilyBounds
import Mathlib.FieldTheory.Finite.GaloisField

/-! Optional Mathlib instance. The standard-library development ends with
FamilyBounds and accepts any injective table obeying the size assumptions. -/
namespace Branching.Program.Family

variable {N m : ℕ} {K : Type} [Field K] [CharP K 2]

/-- Coordinates are the bits of the input index in increasing order. -/
def digits (m : ℕ) (i : Fin N) (j : Fin m) : ZMod 2 :=
  if i.val.testBit j.val then 1 else 0

theorem digits_injective (bound : N ≤ 2^m) : Function.Injective (digits (N:=N) m) := by
  intro i j h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro a
  by_cases u : a < m
  · have e := congrFun h ⟨a,u⟩
    change (if i.val.testBit a then (1 : ZMod 2) else 0) =
           (if j.val.testBit a then (1 : ZMod 2) else 0) at e
    cases b : i.val.testBit a <;> cases c : j.val.testBit a <;> simp_all
  · have b := Nat.le_trans bound (Nat.pow_le_pow_right (n:=2) (by decide) (Nat.le_of_not_lt u))
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le i.isLt b),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le j.isLt b)]

variable [Algebra (ZMod 2) K]

noncomputable def binaryChart (N : ℕ) (b : Module.Basis (Fin (degree N)) (ZMod 2) K) :
    Chart N K where
  point i := b.equivFun.symm (digits (degree N) i)
  inj := b.equivFun.symm.injective.comp (digits_injective (needed N))

omit [CharP K 2] in
theorem chart_coordinates (N : ℕ) (b : Module.Basis (Fin (degree N)) (ZMod 2) K)
    (i : Fin N) : b.equivFun ((binaryChart N b).point i) = digits (degree N) i :=
  b.equivFun.apply_symm_apply _

omit [Algebra (ZMod 2) K] in
theorem field_bounds (hN : 5 ≤ N) (C : Chart N K) [Finite K]
    (card : Nat.card K = 2^degree N) : Bounds C.bit := by
  let := Fintype.ofFinite K
  apply C.bounds hN
  intro x
  rw [←card,Nat.card_eq_fintype_card]
  exact FiniteField.pow_card x

theorem basis_bounds (hN : 5 ≤ N) (b : Module.Basis (Fin (degree N)) (ZMod 2) K)
    [Finite K] (card : Nat.card K = 2^degree N) : Bounds (binaryChart N b).bit :=
  field_bounds hN _ card

abbrev BinaryField (N : ℕ) := GaloisField 2 (degree N)

theorem degree_pos (N : ℕ) : degree N ≠ 0 := Nat.succ_ne_zero _

theorem field_card (N : ℕ) : Nat.card (BinaryField N) = 2^degree N :=
  GaloisField.card 2 _ (degree_pos N)

noncomputable def basis (N : ℕ) : Module.Basis (Fin (degree N)) (ZMod 2) (BinaryField N) :=
  (Module.finBasis (ZMod 2) (BinaryField N)).reindex
    (finCongr (GaloisField.finrank 2 (degree_pos N)))

noncomputable def function (N : ℕ) : Boolean N := (binaryChart N (basis N)).bit

theorem function_bounds (hN : 5 ≤ N) : Bounds (function N) :=
  basis_bounds hN (basis N) (field_card N)

theorem existence (N : ℕ) (hN : 5 ≤ N) : ∃ F : Boolean N, Bounds F :=
  ⟨function N,function_bounds hN⟩

end Branching.Program.Family
