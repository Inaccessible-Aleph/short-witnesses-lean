import FirstPolynomial

/-! The common Boolean quartic in the canonical polynomial basis.
The function is zero when the input length is less than five. -/
namespace Branching.Program.Family.Canonical

noncomputable section
variable {N : ℕ}

local instance irr (N : ℕ) : Fact (Irreducible (modulus N)) := ⟨(modulus_spec N).2.2⟩

/-- The binary field determined by the chosen irreducible polynomial. -/
abbrev K (N : ℕ) := AdjoinRoot (modulus N)

local instance charTwo (N : ℕ) : CharP (K N) 2 :=
  CharP.of_ringHom_of_ne_zero (algebraMap (ZMod 2) (K N)) 2 (by decide)

/-- Power basis of the residue class of the indeterminate. -/
def powers (N : ℕ) : PowerBasis (ZMod 2) (K N) :=
  AdjoinRoot.powerBasis (modulus_spec N).1.ne_zero

/-- The selected modulus has the requested extension degree. -/
theorem powers_dim (N : ℕ) : (powers N).dim = degree N :=
  (AdjoinRoot.powerBasis_dim (modulus_spec N).1.ne_zero).trans (modulus_spec N).2.1

/-- The same basis with indices taken in the prescribed digit range. -/
def ordered (N : ℕ) : Module.Basis (Fin (degree N)) (ZMod 2) (K N) :=
  (powers N).basis.reindex (finCongr (powers_dim N))

/-- The coefficient at position j multiplies the j-th power of the root. -/
theorem ordered_eq (N : ℕ) (j : Fin (degree N)) :
    ordered N j = AdjoinRoot.root (modulus N) ^ j.val := by
  rw [ordered,Module.Basis.reindex_apply,PowerBasis.basis_eq_pow]
  rfl

/-- Cardinality of the field in terms of the digit length. -/
theorem order_field (N : ℕ) : Nat.card (K N) = 2^degree N := by
  have h : Nat.card (ZMod 2) = 2 := by rw [Nat.card_eq_fintype_card,ZMod.card]
  rw [Nat.card_congr (ordered N).equivFun.toEquiv,Nat.card_fun,h,Nat.card_fin]

/-- Evaluation points obtained by reading the binary expansion of each index. -/
def table (N : ℕ) : Chart N (K N) := binaryChart N (ordered N)

/-- The point assigned to i is the polynomial whose coefficients are its bits. -/
theorem points (N : ℕ) (i : Fin N) :
    (table N).point i = ∑ j : Fin (degree N),
      (if i.val.testBit j.val then (1 : ZMod 2) else 0) •
        (AdjoinRoot.root (modulus N) ^ j.val) := by
  change (ordered N).equivFun.symm (digits (degree N) i) = _
  rw [Module.Basis.equivFun_symm_apply]
  simp only [ordered_eq,digits]

/-- The trace quartic, extended by zero below the first admissible length. -/
def quartic (N : ℕ) : Boolean N := if 5 ≤ N then (table N).bit else fun _ ↦ false

/-- The convention at input lengths below five. -/
theorem small (h : N < 5) : quartic N = (fun _ ↦ false) :=
  by simp [quartic,Nat.not_le.mpr h]

/-- At every admissible length the function is the chart evaluation. -/
theorem formula (h : 5 ≤ N) : quartic N = (table N).bit := by simp [quartic,h]

/-- A simultaneous statement with no field or layout assumptions. -/
theorem bounds (N : ℕ) (h : 5 ≤ N) : Bounds (quartic N) := by
  let : Finite (K N) :=
    Finite.of_injective (ordered N).equivFun (ordered N).equivFun.injective
  rw [formula h]
  exact field_bounds h _ (order_field N)

end
end Branching.Program.Family.Canonical
