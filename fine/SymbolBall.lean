import EncodedRate

/-! Charge a union of erroneous cylinders to a single union of Hamming spheres.
The radius and cardinalities refer to field symbols, even for noninjective bit maps. -/
noncomputable section
namespace Branching.Program.Paper.Encoded
open Finset
open scoped Classical
variable {I K : Type} [Fintype I] [Field K] [Fintype K]

def diffSet (x y : I → K) := univ.filter (fun i ↦ x i ≠ y i)
def sphere (y : I → K) (k : ℕ) :=
  univ.filter (fun x ↦ (diffSet x y).card = k)

def volume (n q : ℕ) := n*(q-1) + n.choose 2*(q-1)^2

theorem sphere_le (y : I → K) (k : ℕ) :
    (sphere y k).card ≤ (Fintype.card I).choose k * (Fintype.card K-1)^k := by
  let piece := fun s ↦ univ.filter (fun x ↦ diffSet x y = s)
  have sub : sphere y k ⊆ (powersetCard k univ).biUnion piece := by
    intro x hx
    exact mem_biUnion.mpr ⟨diffSet x y,mem_powersetCard.mpr
      ⟨subset_univ _,(mem_filter.mp hx).2⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  have h (s : Finset I) (hs : s ∈ powersetCard k univ) :
      (piece s).card ≤ (Fintype.card K-1)^k := by
    let f (x : ↥(piece s)) (i : ↥s) : {v : K // v ≠ 0} :=
      ⟨x.val i - y i,sub_ne_zero.mpr (by
        have e : i.val ∈ diffSet x.val y := by rw [(mem_filter.mp x.property).2]; exact i.property
        exact (mem_filter.mp e).2)⟩
    have inj : Function.Injective f := by
      intro a b he
      apply Subtype.ext
      funext i
      by_cases hi : i ∈ s
      · have t := congrArg Subtype.val (congrFun he ⟨i,hi⟩)
        exact sub_left_inj.mp (show a.val i - y i = b.val i - y i from t)
      · have g (x : ↥(piece s)) : x.val i = y i := by
          by_contra ne
          apply hi
          rw [← (mem_filter.mp x.property).2]
          exact mem_filter.mpr ⟨mem_univ _,ne⟩
        rw [g a,g b]
    have d := Fintype.card_le_of_injective f inj
    have n : Fintype.card {v : K // v ≠ 0} = Fintype.card K - 1 := by
      simp
    simpa [Fintype.card_fun,n,(mem_powersetCard.mp hs).2] using d
  simpa only [card_powersetCard,card_univ,smul_eq_mul] using
    sum_le_card_nsmul (powersetCard k univ) (fun s ↦ (piece s).card)
      ((Fintype.card K-1)^k) h

def nearby (E : Finset (I → K)) :=
  E.biUnion fun y ↦ sphere y 1 ∪ sphere y 2

theorem nearby_le (E : Finset (I → K)) :
    (nearby E).card ≤ volume (Fintype.card I) (Fintype.card K) * E.card := by
  rw [mul_comm]
  apply card_biUnion_le.trans
  change _ ≤ E.card • (volume _ _)
  apply sum_le_card_nsmul
  intro y _
  apply (card_union_le _ _).trans
  simpa [volume] using Nat.add_le_add (sphere_le y 1) (sphere_le y 2)

variable (A : I → I → K)
theorem close (C E : Finset (I → K)) (rect : box C)
    (err : ∀ x ∈ C, quad A x ≠ 0 → x ∈ E) (i j : I) (ne : i ≠ j)
    (mix : A i j + A j i ≠ 0)
    (hi : 1 < (C.image fun x ↦ x i).card) (hj : 1 < (C.image fun x ↦ x j).card)
    {x} (hx : x ∈ C) (good : x ∉ E) : x ∈ nearby E := by
  obtain ⟨p,hp⟩ := rotate _ hi
  obtain ⟨q,hq⟩ := rotate _ hj
  let f := slide i p
  let g := slide j q
  obtain ⟨a,u⟩ := hp _ (mem_image_of_mem _ hx)
  obtain ⟨b,v⟩ := hq _ (mem_image_of_mem _ hx)
  have xf := rect i p x hx a
  have xg := rect j q x hx b
  have xfg := rect j q _ xf (by rw [other _ _ _ ne.symm]; exact b)
  by_contra far
  have ok (y) (hy : y ∈ C) (free : ∀ k, k ≠ i → k ≠ j → y k = x k) : quad A y = 0 := by
    by_contra bad
    have yy := err y hy bad
    have h : diffSet x y ⊆ {i,j} := by
      intro k hk
      by_contra h
      simp only [mem_insert,mem_singleton,not_or] at h
      exact (mem_filter.mp hk).2 (free k h.1 h.2).symm
    have l : 0 < (diffSet x y).card := by
      by_contra! hz
      have e : x = y := by
        funext k
        by_contra d
        exact (Nat.not_lt_of_ge hz) (card_pos.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,d⟩⟩)
      exact good (e.symm ▸ yy)
    have d := card_le_card h
    rw [show ({i,j} : Finset I).card = 2 by simp [ne]] at d
    apply far
    refine mem_biUnion.mpr ⟨y,yy,mem_union.mpr ?_⟩
    rcases (show (diffSet x y).card = 1 ∨ (diffSet x y).card = 2 by omega) with c|c
    · exact Or.inl (mem_filter.mpr ⟨mem_univ _,c⟩)
    · exact Or.inr (mem_filter.mpr ⟨mem_univ _,c⟩)
  have d₀ := ok x hx (fun _ _ _ ↦ rfl)
  have d₁ := ok (f x) xf (fun _ h _ ↦ other _ _ _ h)
  have d₂ := ok (g x) xg (fun _ _ h ↦ other _ _ _ h)
  have d₃ := ok (g (f x)) xfg (fun _ h t ↦ (other _ _ _ t).trans (other _ _ _ h))
  have r := difference A x i j (p (x i)-x i) (q (x j)-x j)
  have eq : g (f x) = x + spike i (p (x i)-x i) + spike j (q (x j)-x j) := by
    change f x + spike j (q (f x j)-f x j) = _
    rw [show f x j = x j from other _ _ _ ne.symm]; rfl
  rw [← eq,← show slide i p x = x + spike i (p (x i)-x i) from rfl,
    ← show slide j q x = x + spike j (q (x j)-x j) from rfl,d₃,d₁,d₂,d₀,
    sub_zero,sub_zero,add_zero] at r
  exact (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr u) (sub_ne_zero.mpr v)) mix) r.symm

end Branching.Program.Paper.Encoded
end
