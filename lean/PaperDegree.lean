import Canonical
import QuarticExpansion

/-!
# A surviving square-free coefficient in the expansion of the canonical function

The two orders of the last two slots are combined in characteristic two.
-/

namespace Branching.Program.Paper
open TraceBias TraceBias.Block Family Family.Formula Lean.Grind
open scoped Classical

variable {K : Type} [Lean.Grind.Field K] [IsCharP K 2] {m n N : Nat}

private theorem pair_coeff (per : ∀ x : K, x^(2^m) = x) (i j a b : K) :
    (coeff m id (i,j,a,b) ^^ coeff m id (i,j,b,a)) =
      tr m (Pole.weight [a] [b] i / (i+j)) := by
  unfold coeff
  rw [← tr_add per]
  congr 1
  simp only [Pole.weight,Pole.sum,Pole.rational,weight,id_eq,
    Lean.Grind.Field.div_eq_mul_inv]
  grind

private theorem entry (P : Parts K) (per : ∀ x : K, x^(2^m) = x)
    (hn : 4096 ≤ n) (lo : n ≤ 2^m) (hi : 2^m ≤ 16*n)
    (hu : 2 ≤ P.u.length) (hy : P.y.length = n) (hz : P.z.length = n) :
    ∃ i ∈ P.y, ∃ j ∈ P.z, ∃ a ∈ P.u, ∃ b ∈ P.u, a ≠ b ∧
      (coeff m id (i,j,a,b) ^^ coeff m id (i,j,b,a)) = true := by
  obtain ⟨a,b,tail,h⟩ : ∃ a b tail, P.u = a::b::tail := by
    cases e : P.u with
    | nil => simp [e] at hu
    | cons a s =>
      cases s with
      | nil => simp [e] at hu
      | cons b t => exact ⟨a,b,t,rfl⟩
  have ha : a ∈ P.u := by simp [h]
  have hb : b ∈ P.u := by simp [h]
  have ab : a ≠ b := by
    have t := P.hu
    rw [h,List.nodup_cons] at t
    exact fun e ↦ t.1 (by simp [e])
  have sep (x : K) (hx : x ∈ P.y) : x ∉ [a] ∧ x ∉ [b] := by
    simp only [List.mem_singleton]
    exact ⟨fun e ↦ P.yu x hx (e.symm ▸ ha),fun e ↦ P.yu x hx (e.symm ▸ hb)⟩
  let w := n-4
  have bound : 64 * 2^m ≤ w*w := by
    have q := Nat.mul_le_mul (show 2048 ≤ w by unfold w; omega)
      (show n ≤ 2*w by unfold w; omega)
    rw [Nat.mul_left_comm w 2] at q
    omega
  obtain ⟨B,bx,by',bc⟩ := Pole.make_block [a] [b] P.y P.z (by simp) (by simp)
    (by simp) (by simp) (by simp [Pole.delta,Pole.toggle,ab]) P.hy P.hz sep P.yz m w per
    bound (by unfold w; omega) (by simp only [List.length_cons,List.length_nil]; unfold w; omega)
    (by unfold w; omega)
  by_contra fail
  have z (x : K) (hx : x ∈ B.xs) (y : K) (hy' : y ∈ B.ys) :
      (0:K) = Weighted.trace m (B.c x / (x+y)) := by
    rw [← tr_value per,bc,← pair_coeff per]
    cases e : (coeff m id (x,y,a,b) ^^ coeff m id (x,y,b,a)) with
    | false => rfl
    | true => exact False.elim (fail ⟨x,bx.subset hx,y,by'.subset hy',a,ha,b,hb,ab,e⟩)
  have q := Weighted.weighted_rank m w B.xs B.ys B.hx B.hy B.nx B.ny B.sep B.c B.nonzero
    B.small B.large per (fun _ _ ↦ 0) z (r:=0) ⟨fun _ _ ↦ 0,fun _ _ ↦ 0,fun _ _ ↦ rfl⟩
  unfold w at q
  omega

attribute [local instance] Canonical.irr Canonical.charTwo

/-- An expansion into four-input gates and a nonzero multilinear coefficient
on four distinct indices of the actual input. -/
theorem quartic_degree (hn : 4096 ≤ N/5) :
    (∀ x, Canonical.quartic N x = eval (gates (Canonical.table N)) x) ∧
    ∃ i ∈ left N, ∃ j ∈ right N, ∃ a ∈ rows N, ∃ b ∈ rows N,
      [i,j,a,b].Nodup ∧
      (coeff (degree N) (Canonical.table N).point (i,j,a,b) ^^
        coeff (degree N) (Canonical.table N).point (i,j,b,a)) = true := by
  let : Finite (Canonical.K N) :=
    Finite.of_injective (Canonical.ordered N).equivFun (Canonical.ordered N).equivFun.injective
  let := Fintype.ofFinite (Canonical.K N)
  let C := Canonical.table N
  have per (x : Canonical.K N) : x^(2^degree N) = x := by
    rw [←Canonical.order_field N,Nat.card_eq_fintype_card]
    exact FiniteField.pow_card x
  have hN : 5 ≤ N := by omega
  refine ⟨fun x ↦ by rw [Canonical.formula hN]; exact bit_formula C per x, ?_⟩
  obtain ⟨i,hi,j,hj,a,ha,b,hb,ab,t⟩ := entry C.parts per hn
    (Nat.le_trans (Nat.div_le_self N 5) (needed N)) (room hN)
    (by rw [C.row_count]; omega) C.left_count C.right_count
  have nd : [i,j,a,b].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,_root_.not_or]
    exact ⟨⟨fun e ↦ C.parts.yz i hi (e.symm ▸ hj),fun e ↦ C.parts.yu i hi (e.symm ▸ ha),
      fun e ↦ C.parts.yu i hi (e.symm ▸ hb)⟩,⟨fun e ↦ C.parts.zu j hj (e.symm ▸ ha),
      fun e ↦ C.parts.zu j hj (e.symm ▸ hb)⟩,ab,by simp⟩
  have u : C.parts.u = (rows N).map C.point := by rw [rows,List.map_take]; rfl
  have y : C.parts.y = (left N).map C.point := by rw [left,rest,List.map_take,List.map_drop]; rfl
  have z : C.parts.z = (right N).map C.point := by rw [right,rest,List.map_drop,List.map_drop]; rfl
  rw [u] at ha hb
  rw [y] at hi
  rw [z] at hj
  obtain ⟨i,mi,rfl⟩ := List.mem_map.mp hi
  obtain ⟨j,mj,rfl⟩ := List.mem_map.mp hj
  obtain ⟨a,ma,rfl⟩ := List.mem_map.mp ha
  obtain ⟨b,mb,rfl⟩ := List.mem_map.mp hb
  exact ⟨i,mi,j,mj,a,ma,b,mb,List.Nodup.of_map (f:=C.point) nd,t⟩

end Branching.Program.Paper
