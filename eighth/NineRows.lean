import UnitVector

/- Use weighted rank again after excluding up to eight middle coordinates. -/
noncomputable section
namespace Branching.Program.Paper.Nine
open TraceBias TraceBias.Block Family Family.Formula Lean.Grind UnitRow
open scoped Classical
variable {K : Type} [Lean.Grind.Field K] [IsCharP K 2] {m n N : ℕ}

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
    (A : Finset K) (hA : A.card ≤ 8)
    (hn : 4096 ≤ n) (lo : n ≤ 2^m) (hi : 2^m ≤ 16*n)
    (hu : 2 ≤ P.u.length) (hy : P.y.length = n) (hz : P.z.length = n) :
    ∃ i ∈ P.y, i ∉ A ∧ ∃ j ∈ P.z, ∃ a ∈ P.u, ∃ b ∈ P.u, a ≠ b ∧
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
  let Y := (P.y.toFinset \ A).toList
  have sub (x : K) (h : x ∈ Y) : x ∈ P.y ∧ x ∉ A := by simpa [Y] using h
  have len : n ≤ Y.length + 8 := by
    have z := Finset.card_le_card_sdiff_add_card (s:=P.y.toFinset) (t:=A)
    rw [List.toFinset_card_of_nodup P.hy, hy] at z
    unfold Y
    rw [Finset.length_toList]
    omega
  let w := n-12
  have bound : 64 * 2^m ≤ w*w := by
    have q := Nat.mul_le_mul (show 2048 ≤ w by unfold w; omega)
      (show n ≤ 2*w by unfold w; omega)
    rw [Nat.mul_left_comm w 2] at q
    omega
  obtain ⟨B,bx,by',bc⟩ := Pole.make_block [a] [b] Y P.z (by simp) (by simp)
    (by simp) (by simp) (by simp [Pole.delta,Pole.toggle,ab]) (Finset.nodup_toList _) P.hz
    (fun x h ↦ sep x (sub x h).1) (fun x h ↦ P.yz x (sub x h).1) m w per
    bound (by unfold w; omega) (by simp only [List.length_cons,List.length_nil]; unfold w; omega)
    (by unfold w; omega)
  by_contra fail
  have z (x : K) (hx : x ∈ B.xs) (y : K) (hy' : y ∈ B.ys) :
      (0:K) = Weighted.trace m (B.c x / (x+y)) := by
    rw [← tr_value per,bc,← pair_coeff per]
    cases e : (coeff m id (x,y,a,b) ^^ coeff m id (x,y,b,a)) with
    | false => rfl
    | true => exact False.elim (fail ⟨x,(sub x (bx.subset hx)).1,(sub x (bx.subset hx)).2,y,by'.subset hy',a,ha,b,hb,ab,e⟩)
  have q := Weighted.weighted_rank m w B.xs B.ys B.hx B.hy B.nx B.ny B.sep B.c B.nonzero
    B.small B.large per (fun _ _ ↦ 0) z (r:=0) ⟨fun _ _ ↦ 0,fun _ _ ↦ 0,fun _ _ ↦ rfl⟩
  unfold w at q
  omega

attribute [local instance] Canonical.irr Canonical.charTwo


def rich (i : Fin N) : Prop := i ∈ left N ∧
  ∀ v, 2^N ≤ (Finset.univ.filter (target i v)).card * 2^(N/5+3)

theorem fresh (hn : 4096 ≤ N/5) (avoid : Finset (Fin N)) (sm : avoid.card ≤ 8) :
    ∃ i, i ∉ avoid ∧ rich i := by
  let : Finite (Canonical.K N) :=
    Finite.of_injective (Canonical.ordered N).equivFun (Canonical.ordered N).equivFun.injective
  let := Fintype.ofFinite (Canonical.K N)
  let C := Canonical.table N
  have per (x : Canonical.K N) : x^(2^degree N) = x := by
    rw [←Canonical.order_field N,Nat.card_eq_fintype_card]
    exact FiniteField.pow_card x
  have hN : 5 ≤ N := by omega
  let A := avoid.image C.point
  have ha8 : A.card ≤ 8 := Finset.card_image_le.trans sm
  obtain ⟨i,hi,free,j,hj,a,ha,b,hb,ab,t⟩ := entry C.parts per A ha8 hn
    (Nat.le_trans (Nat.div_le_self N 5) (needed N)) (room hN)
    (by rw [C.row_count]; omega) C.left_count C.right_count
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
  refine ⟨i,fun e ↦ free (Finset.mem_image_of_mem _ e),mi,fun v ↦ ?_⟩
  have len : (left N).length = N/5 := by
    rw [left,List.length_take,rest,List.length_drop,List.length_finRange]
    omega
  simpa [len] using packing _ _ (repair hn mi mj ma mb t v)

theorem nine (hn : 4096 ≤ N/5) :
    ∃ s : Finset (Fin N), s.card = 9 ∧ ∀ i ∈ s, rich i := by
  suffices ∀ k : ℕ, k ≤ 9 → ∃ s : Finset (Fin N), s.card = k ∧ ∀ i ∈ s, rich i from
    this 9 le_rfl
  intro k h
  induction k with
  | zero => exact ⟨∅,by simp⟩
  | succ k ih =>
    obtain ⟨s,e,h⟩ := ih (by omega)
    obtain ⟨i,off,good⟩ := fresh hn s (by omega)
    refine ⟨insert i s,by rw [Finset.card_insert_of_notMem off,e],?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact good
    · exact h j hj

theorem many {s : Finset (Fin N)} (sz : s.card = 9) (ok : ∀ i ∈ s, rich i)
    (b : Bool) (E : Finset (Bits (Fin N))) (incl : ∀ i ∈ s, ∀ x, target i b x → x ∈ E) :
    2^N < E.card * 2^(N/5) := by
  let f := fun i : Fin N ↦ Finset.univ.filter (target i b)
  have dis : (↑s : Set (Fin N)).PairwiseDisjoint f := by
    intro i hi j hj ne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have a := (Finset.mem_filter.mp hx).2.1 i (ok i hi).1
    have c := (Finset.mem_filter.mp hy).2.1 i (ok i hi).1
    exact ne (c.mp (a.mpr rfl))
  have sub : s.biUnion f ⊆ E := by
    intro x hx
    obtain ⟨i,hi,h⟩ := Finset.mem_biUnion.mp hx
    exact incl i hi x (Finset.mem_filter.mp h).2
  have a : (∑ _i ∈ s, 2^N) ≤ ∑ i ∈ s, (f i).card * 2^(N/5+3) :=
    Finset.sum_le_sum (fun i hi ↦ (ok i hi).2 b)
  rw [Finset.sum_const,smul_eq_mul,sz,← Finset.sum_mul,← Finset.card_biUnion dis] at a
  have l := a.trans (Nat.mul_le_mul_right _ (Finset.card_le_card sub))
  rw [pow_add,← mul_assoc] at l
  have : 0 < 2^N := by positivity
  omega

end Branching.Program.Paper.Nine
end
