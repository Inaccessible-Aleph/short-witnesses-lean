import ClockGraph
noncomputable section
namespace Branching.Program.Strong
open TraceBias TraceBias.Cube Witness Witness.Graph Information Family Family.Canonical
open Branching.Program.Dyadic Review
open scoped Classical
open Lean.Grind (IsCharP)

variable {N H m D p E S d t : ℕ} {Q : Type} [Fintype Q]
private theorem chart_tradeoff {L : Type} [Field L] [IsCharP L 2]
    (C : Chart N L) (hn : 5 ≤ N) (per : ∀ x : L, x^(2^degree N) = x)
    (G : Graph (Fin N) Q) (value : Bool) (size : Fintype.card Q ≤ 2^S)
    (c : Scales H m D p E) (ht : 2^20*(t+1) ≤ H)
    (good : tiny d ≤ probability (G.Short (t*N)))
    (err : probability (fun x ↦ G.Accepts x ∧ C.bit x ≠ value) ≤
      tiny (N/H)) :
    N < E^32*(S+d+2) := by
  have back (x : Bits (Fin N)) : Rename.extend C.point x ∘ C.point = x :=
    funext (Rename.extend_on (fun h ↦ C.inj h) x)
  have ub : (N < E^32*(S+d+2)) ↔ (C.parts.all.length < E^32*(S+d+2)) := by rw [C.total]
  apply ub.mpr
  refine finite_graph c ht (Rename.graph C.point G) (C.data hn (Nat.le_refl 1) (by omega) per)
    C.distinct C.initial (by rw [C.total]; exact hn) (by rw [C.total]; omega) (Rename.graph_legal G C.parts C.has)
    Finset.univ.toList (by simp) (by simpa using size) ?_ value ?_
  · unfold mass
    rw [C.total, show C.parts.all = (List.finRange N).map C.point from rfl, Rename.law_map (f:=C.point) (fun h ↦ C.inj h) (List.finRange N)]
    simp only [Rename.graph_short, back]
    exact good
  · unfold wrong mass
    rw [C.total,show C.parts.all = (List.finRange N).map C.point from rfl, Rename.law_map (f:=C.point) (fun h ↦ C.inj h) (List.finRange N)]
    simp only [Rename.graph_accepts, back]
    exact err

attribute [local instance] Canonical.irr Canonical.charTwo

theorem finite_cube (hn : 5 ≤ N) (G : Graph (Fin N) Q) (value : Bool)
    (size : Fintype.card Q ≤ 2^S) (c : Scales H m D p E) (ht : 2^20*(t+1) ≤ H)
    (good : ((2:Rat)^d)⁻¹ ≤ probability (G.Short (t*N)))
    (err : probability (fun x ↦ G.Accepts x ∧ quartic N x ≠ value) ≤
      ((2:Rat)^(N/H))⁻¹) :
    N < E^32*(S+d+2) := by
  rw [formula hn] at err
  let : Finite (K N) :=
    Finite.of_injective (ordered N).equivFun (ordered N).equivFun.injective
  let := Fintype.ofFinite (K N)
  have per (x : K N) : x^(2^degree N) = x := by
    rw [←order_field N, Nat.card_eq_fintype_card]
    exact FiniteField.pow_card x
  exact chart_tradeoff (table N) hn per G value size c ht good err

end Branching.Program.Strong
end
