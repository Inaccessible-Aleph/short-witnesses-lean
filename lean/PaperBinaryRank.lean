import PaperNormalForm
import TraceBias
import Mathlib.FieldTheory.Finite.GaloisField

/-! The trace matrix viewed over GF(2), with zero padding outside the block. -/
noncomputable section
namespace Branching.Program.Paper.BinaryRank
open TraceBias TraceBias.Block
open scoped Classical
variable {K : Type} [Field K] [CharP K 2] [Fintype K]

def space (r : K → K → ZMod 2) := Submodule.span (ZMod 2) (Set.range r)

omit [CharP K 2] [Fintype K] in
theorem sum_tot {n : ℕ} (f : ℕ → K) :
    Branching.Weighted.tot n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [Branching.Weighted.tot]
  | succ n ih => rw [Branching.Weighted.tot,ih,Finset.sum_range_succ]

omit [CharP K 2] in
theorem factor (r : K → K → ZMod 2) (φ : ZMod 2 →+* K) :
    Branching.Weighted.Factors (Module.finrank (ZMod 2) (space r))
      (fun a b ↦ φ (r a b)) := by
  let W := space r
  let n := Module.finrank (ZMod 2) W
  let B := Module.finBasis (ZMod 2) W
  let R : K → W := fun a ↦ ⟨r a,Submodule.subset_span (Set.mem_range_self a)⟩
  let u (i : ℕ) (a : K) := if h : i < n then φ (B.repr (R a) ⟨i,h⟩) else 0
  let v (i : ℕ) (b : K) := if h : i < n then φ ((B ⟨i,h⟩).val b) else 0
  refine ⟨u,v,?_⟩
  intro a b
  have ev : (∑ i : Fin n, B.repr (R a) i * (B i).val b) = r a b := by
    have z := congrArg (fun w : W ↦ w.val b) (B.sum_repr (R a))
    simpa only [Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul,Pi.smul_apply,smul_eq_mul,R] using z
  have zz := congrArg φ ev
  rw [map_sum] at zz
  change φ (r a b) = _
  rw [sum_tot,← zz]
  rw [← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [u,v,i.isLt]

def rows (m : ℕ) (xs ys : List K) (c : K → K) (a b : K) :=
  if a ∈ xs ∧ b ∈ ys then ANF.z (tr m (c a/(a+b))) else 0

theorem binary_rank (m w : ℕ) (xs ys : List K)
    (hx : xs.Nodup) (hy : ys.Nodup) (nx : xs.length = w) (ny : ys.length = w)
    (sep : ∀ a ∈ xs, a ∉ ys) (c : K → K) (hc : ∀ a ∈ xs, c a ≠ 0)
    (ord : Fintype.card K = 2^m) (large : 64*2^m ≤ w*w) :
    w ≤ 32 * Module.finrank (ZMod 2) (space (rows m xs ys c)) := by
  have small : w ≤ 2^m := by
    rw [← ord,← nx,← List.toFinset_card_of_nodup hx]
    exact Finset.card_le_univ _
  have per (x : K) : x^(2^m) = x := by rw [← ord]; exact FiniteField.pow_card x
  let φ := ZMod.castHom (show 2 ∣ 2 from dvd_refl _) K
  refine Weighted.weighted_rank m w xs ys hx hy nx ny sep c hc small large per _
    ?_ (factor (rows m xs ys c) φ)
  intro a ha b hb
  rw [rows,ite_eq_left ⟨ha,hb⟩,← tr_value per]
  cases tr m (c a/(a+b)) <;> simp [ANF.z,TraceBias.value]

end Branching.Program.Paper.BinaryRank
