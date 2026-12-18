import Canonical
import Mathlib.Data.Fintype.Card

/- A new corollary of the finite graph tradeoff. The two probabilities are
   computed on all N bits. No soundness or completeness outside them is assumed. -/
namespace Branching.Program.Review
open TraceBias TraceBias.Cube Witness Witness.Graph Information Family Family.Canonical
open Branching.Program.Dyadic
open scoped Classical
open Lean.Grind (IsCharP)

noncomputable def probability {N : ℕ} (E : Bits (Fin N) → Prop) :=
  law (List.finRange N) fun x ↦ ind (E x)

variable {N A p S d t : ℕ} {Q : Type} [Fintype Q]

private theorem chart_tradeoff {L : Type} [Field L] [IsCharP L 2]
    (C : Chart N L) (hn : 5 ≤ N) (per : ∀ x : L, x^(2^degree N) = x)
    (G : Graph (Fin N) Q) (value : Bool) (size : Fintype.card Q ≤ 2^S)
    (r : ratio t ≤ A) (slots : p = slotCount A)
    (large : reserve p * reserve p ≤ N/5)
    (good : tiny d ≤ probability (G.Short (t*N)))
    (err : probability (fun x ↦ G.Accepts x ∧ C.bit x ≠ value) ≤
      tiny (7*(2^height p*((N/5)/reserve p))+2)) :
    (N/5)/reserve p < 16*(d+S*p+1)+16 := by
  have pos : 1 ≤ A := by unfold ratio at r; omega
  have back (x : Bits (Fin N)) : Rename.extend C.point x ∘ C.point = x :=
    funext (Rename.extend_on (fun h ↦ C.inj h) x)
  subst p
  refine short_tradeoff (Rename.graph C.point G) (C.data hn (Nat.le_refl 1) (by omega) per)
    C.distinct C.initial (by rw [C.total]; omega) (Rename.graph_legal G C.parts C.has)
    Finset.univ.toList (by simp) (by simpa using size) (initialSchedule pos) r large ?_ value ?_
  · unfold mass
    rw [C.total, show C.parts.all = (List.finRange N).map C.point from rfl, Rename.law_map (f:=C.point) (fun h ↦ C.inj h) (List.finRange N)]
    simp only [Rename.graph_short, back]
    exact good
  · unfold wrong mass
    rw [show C.parts.all = (List.finRange N).map C.point from rfl, Rename.law_map (f:=C.point) (fun h ↦ C.inj h) (List.finRange N)]
    simp only [Rename.graph_accepts, back]
    exact err

attribute [local instance] Canonical.irr Canonical.charTwo

theorem few_errors (hn : 5 ≤ N) (G : Graph (Fin N) Q) (value : Bool)
    (size : Fintype.card Q ≤ 2^S) (r : ratio t ≤ A) (slots : p = slotCount A)
    (large : reserve p * reserve p ≤ N/5)
    (good : ((2:Rat)^d)⁻¹ ≤ probability (G.Short (t*N)))
    (err : probability (fun x ↦ G.Accepts x ∧ quartic N x ≠ value) ≤
      ((2:Rat)^(7*(2^height p*((N/5)/reserve p))+2))⁻¹) :
    (N/5)/reserve p < 16*(d+S*p+1)+16 := by
  rw [formula hn] at err
  let : Finite (K N) :=
    Finite.of_injective (ordered N).equivFun (ordered N).equivFun.injective
  let := Fintype.ofFinite (K N)
  have per (x : K N) : x^(2^degree N) = x := by
    rw [←order_field N, Nat.card_eq_fintype_card]
    exact FiniteField.pow_card x
  exact chart_tradeoff (table N) hn per G value size r slots large good err

private theorem product_powers (i j k a : ℕ) (hk : 4 ≤ k) (ha : a ≤ 2^i) :
    9 * 2^j * a ≤ 2^(i+j+k) := by
  have h : 9 ≤ 2^k := Nat.le_trans (by decide : 9 ≤ 2^4) (p2_le hk)
  have eq : (2:ℕ)^k * 2^j * 2^i = 2^(i+j+k) := by
    rw [←Nat.pow_add, ←Nat.pow_add, show k+j+i=i+j+k by omega]
  rw [←eq]
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ h) ha

/-- The false-positive exponent is now floor(N/A), with A any fixed
    integer at least ratio t. The final bound is linear in d+S for fixed A. -/
theorem exponential_error (hn : 5 ≤ N) (G : Graph (Fin N) Q) (value : Bool)
    (size : Fintype.card Q ≤ 2^S) (r : ratio t ≤ A) (slots : p = slotCount A)
    (large : reserve p * reserve p ≤ N/5)
    (good : ((2:Rat)^d)⁻¹ ≤ probability (G.Short (t*N)))
    (err : probability (fun x ↦ G.Accepts x ∧ quartic N x ≠ value) ≤
      ((2:Rat)^(N/A))⁻¹) :
    N < 80 * (p+1) * reserve p * (d+S+2) := by
  have pos : 0 < A := by unfold ratio at r; omega
  have ap : A ≤ p := by
    rw [slots, slotCount]
    apply Nat.le_trans _ (Nat.le_mul_of_pos_right _ (show 0 < batchSize A from p2 _))
    unfold blockIndex
    apply Nat.le_trans _ (Nat.le_mul_of_pos_right _ pos)
    omega
  have ad : A ≤ 2^demand p := by
    apply Nat.le_trans _ (Nat.le_of_lt Nat.lt_two_pow_self)
    have m := Nat.le_mul_of_pos_left (p+7+1) (p2 (p+7+1))
    unfold demand spacing
    omega
  have scale : 9 * 2^height p * A ≤ reserve p :=
    product_powers (demand p) (height p) 700 A (by decide) ad
  let k := (N/5)/reserve p
  have kp : 0 < k := Nat.lt_of_lt_of_le (reserve_pos p) (reserve_L large)
  have mp := Nat.mul_pos (p2 (height p)) kp
  have ei : 7*(2^height p*k)+2 ≤ N/A := by
    apply (Nat.le_div_iff_mul_le pos).2
    calc
      _ ≤ (9*(2^height p*k))*A := Nat.mul_le_mul_right A (by omega)
      _ = (9 * 2^height p * A)*k := by
        simp only [Nat.mul_assoc,Nat.mul_comm]
      _ ≤ reserve p*k := Nat.mul_le_mul_right _ scale
      _ ≤ N/5 := Nat.mul_div_le _ _
      _ ≤ N := Nat.div_le_self _ _
  have z := few_errors hn G value size r slots large good (Rat.le_trans err (tiny_anti ei))
  have w := (Nat.div_lt_iff_lt_mul (reserve_pos p)).mp z
  have u : d+S*p+2 ≤ (p+1)*(d+S+2) := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm p S]
    omega
  calc
    N < 5*((16*(d+S*p+1)+16)*reserve p) := by omega
    _ = 80*((d+S*p+2)*reserve p) := by
      rw [show 16*(d+S*p+1)+16 = 16*(d+S*p+2) by omega, Nat.mul_assoc 16, ←Nat.mul_assoc 5]
    _ ≤ 80*(((p+1)*(d+S+2))*reserve p) :=
      Nat.mul_le_mul_left 80 (Nat.mul_le_mul_right _ u)
    _ = _ := by simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]

#print axioms few_errors
#print axioms exponential_error
end Branching.Program.Review
