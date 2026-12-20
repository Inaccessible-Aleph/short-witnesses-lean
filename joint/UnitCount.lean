import UnitRow

/-! Count fast positives by recording the erased positions of a repair map. -/
noncomputable section
namespace Branching.Program.Paper.UnitRow
open TraceBias TraceBias.Block Family Family.Formula Lean.Grind
open scoped Classical
variable {N : ℕ} {I : Type}

def unitAt (y : List I) (i : I) (x : Bits I) := ∀ k ∈ y, x k = true ↔ k = i

def possible (s y : List I) (i : I) (x t : Bits I) :=
  unitAt y i t ∧ ∀ k, k ∉ s → t k = x k

theorem toggle {s y : List I} {i k : I} {x t : Bits I} (ok : possible s y i x t)
    (hk : k ∈ s) (ky : k ∉ y) : possible s y i x (flip k t) := by
  constructor
  · intro j hj
    have ne : j ≠ k := fun e ↦ ky (e ▸ hj)
    simpa [flip,ne] using ok.1 j hj
  · intro j hj
    have ne : j ≠ k := fun e ↦ hj (e.symm ▸ hk)
    simpa [flip,ne] using ok.2 j hj

theorem packing (s : List I) [Fintype I] [DecidableEq I] (p : Bits I → Prop)
    (fill : ∀ x : Bits I, ∃ t, p t ∧ ∀ k, k ∉ s → t k = x k) :
    2^Fintype.card I ≤ (Finset.univ.filter p).card * 2^s.length := by
  choose repair ok keep using fill
  let good := Finset.univ.filter p
  let tag (x : Bits I) : ↥good × Bits (Fin s.length) :=
    (⟨repair x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ok x⟩⟩,fun j ↦ x (s.get j))
  have inj : Function.Injective tag := by
    intro x y h
    have eq : repair x = repair y := congrArg (fun z ↦ z.1.val) h
    have e : (fun j ↦ x (s.get j)) = fun j ↦ y (s.get j) := congrArg Prod.snd h
    funext k
    by_cases hk : k ∈ s
    · obtain ⟨j,rfl⟩ := List.get_of_mem hk
      exact congrFun e j
    · rw [← keep x k hk,← keep y k hk,eq]
  have h := Fintype.card_le_of_injective tag inj
  rw [Fintype.card_prod,Fintype.card_coe] at h
  simpa [Bits,good] using h

attribute [local instance] Canonical.irr Canonical.charTwo

theorem periodic (N : ℕ) (x : Canonical.K N) : x^(2^degree N) = x := by
  let : _root_.Finite (Canonical.K N) :=
    Finite.of_injective (Canonical.ordered N).equivFun (Canonical.ordered N).equivFun.injective
  let := Fintype.ofFinite (Canonical.K N)
  rw [← Canonical.order_field N,Nat.card_eq_fintype_card]
  exact FiniteField.pow_card x

def row (i : Fin N) (x : Bits (Fin N)) :=
  hit (degree N) (pole (Canonical.table N).point i x (rows N))
    (pole (Canonical.table N).point i x (right N))

theorem on_unit (hn : 4096 ≤ N/5) {i : Fin N} (hi : i ∈ left N)
    {x : Bits (Fin N)} (hx : unitAt (left N) i x) :
    Canonical.quartic N x = row i x := by
  have d := (List.nodup_append.mp (List.nodup_append.mp (ANF.blocks N)).2.1).1
  rw [(quartic_degree hn).1]
  exact one_row (periodic N) _ _ _ _ _ _ d hi hx

def target (i : Fin N) (v : Bool) (x : Bits (Fin N)) :=
  unitAt (left N) i x ∧ Canonical.quartic N x = v

/-- Each assignment off Y and the three selected positions extends to either sign. -/
theorem repair (hn : 4096 ≤ N/5) {i j a b : Fin N} (hi : i ∈ left N) (hj : j ∈ right N)
    (ha : a ∈ rows N) (hb : b ∈ rows N)
    (nonzero : (ANF.coefficient N (i,j,a,b) ^^ ANF.coefficient N (i,j,b,a)) = true)
    (v : Bool) (x : Bits (Fin N)) :
    ∃ t, target i v t ∧ ∀ k, k ∉ j::a::b::left N → t k = x k := by
  let s := j::a::b::left N
  let f := (Canonical.table N).point
  let r := fun t ↦ pole f i t (rows N)
  let z := fun t ↦ pole f i t (right N)
  obtain ⟨du,dw,uw⟩ := List.nodup_append.mp (ANF.blocks N)
  obtain ⟨_,dz,yz⟩ := List.nodup_append.mp dw
  have jy : j ∉ left N := fun h ↦ yz j h j hj rfl
  have ju : j ∉ rows N := fun h ↦ uw j h j (by simp [hj]) rfl
  have ay : a ∉ left N := fun h ↦ uw a ha a (by simp [h]) rfl
  have by' : b ∉ left N := fun h ↦ uw b hb b (by simp [h]) rfl
  have az : a ∉ right N := fun h ↦ uw a ha a (by simp [h]) rfl
  have bz : b ∉ right N := fun h ↦ uw b hb b (by simp [h]) rfl
  let q : Bits (Fin N) := fun k ↦ if k ∈ left N then decide (k = i) else x k
  have e : possible s (left N) i x q := by
    refine ⟨fun k hk ↦ by simp [q,hk],?_⟩
    intro k hk
    have h : k ∉ left N := fun u ↦ hk (by simp [s,u])
    simp [q,h]
  have qa := toggle e (k:=a) (by simp [s]) ay
  have qb := toggle e (k:=b) (by simp [s]) by'
  have qab := toggle qa (k:=b) (by simp [s]) by'
  by_contra fail
  have bad (t) (ht : possible s (left N) i x t) :
      hit (degree N) (r t) (z t) ≠ v := by
    intro h
    exact fail ⟨t,⟨ht.1,(on_unit hn hi ht.1).trans h⟩,ht.2⟩
  have pair (t) (ht : possible s (left N) i x t) (hz : z t = z q) :
      hit (degree N) (r t) (z q) ≠ v ∧
      hit (degree N) (r t) (z q + weight f i j) ≠ v := by
    rw [← hz]
    refine ⟨bad t ht,?_⟩
    have h := bad _ (toggle ht (k:=j) (by simp [s]) jy)
    unfold r z at *
    rw [miss ju,change_pole f i j t dz hj] at h
    exact h
  have eq := mixed (periodic N) (z q) (r q) (weight f i a) (weight f i b)
    (weight f i j) v (by
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with h|h|h|h
      · rw [h]; exact pair q e rfl
      · rw [h]; unfold r; rw [← change_pole f i a q du ha]; exact pair _ qa (miss az)
      · rw [h]; unfold r; rw [← change_pole f i b q du hb]; exact pair _ qb (miss bz)
      · rw [h]; unfold r
        rw [← change_pole f i a q du ha,← change_pole f i b _ du hb]
        exact pair _ qab ((miss bz).trans (miss az)))
  exact Bool.noConfusion (nonzero.symm.trans eq)

theorem cardinality (hn : 4096 ≤ N/5) :
    ∃ i ∈ left N, ∀ v, 2^N ≤
      (Finset.univ.filter (target i v)).card * 2^(N/5+3) := by
  obtain ⟨_,i,hi,j,hj,a,ha,b,hb,_,nonzero⟩ := quartic_degree hn
  refine ⟨i,hi,fun v ↦ ?_⟩
  have len : (left N).length = N/5 := by
    rw [left,List.length_take,rest,List.length_drop,List.length_finRange]
    omega
  simpa [len] using packing _ _ (repair hn hi hj ha hb nonzero v)

end Branching.Program.Paper.UnitRow
end
