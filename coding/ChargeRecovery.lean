import LinearBits

/-! A negative input and one or two changed coordinates determine the
    original positive point. The zero diagonal is essential to the decoder. -/
noncomputable section
namespace Branching.Program.Paper.Encoded.Reconstruction
open Finset Witness TraceBias
open scoped Classical
variable {I J K Q : Type} [Fintype I] [Fintype J] [Field K] [Fintype K]
variable (A : I → I → K)

def recover (y : I → K) (s : Finset I) : I → K := fun i ↦
  if i ∈ s then y i + (-quad A y) / (quad A (y + spike i 1) - quad A y) else y i

def charges (E : Finset (I → K)) :=
  E.biUnion fun y ↦ ((powersetCard 1 univ) ∪ (powersetCard 2 univ)).image (recover A y)

omit [Fintype K] in
theorem charges_le (E : Finset (I → K)) :
    (charges A E).card ≤ (Fintype.card I + (Fintype.card I).choose 2) * E.card := by
  rw [mul_comm]
  apply card_biUnion_le.trans
  change _ ≤ E.card • (Fintype.card I + (Fintype.card I).choose 2)
  apply sum_le_card_nsmul
  intro y _
  apply card_image_le.trans
  apply (card_union_le _ _).trans
  simp

omit [Fintype K] in
theorem restore (zero : ∀ i, A i i = 0) {E : Finset (I → K)} {x y : I → K}
    (hy : y ∈ E) (bad : quad A y ≠ 0)
    (s : Finset I) (len : s.card = 1 ∨ s.card = 2) (off : ∀ i ∉ s, y i = x i)
    (roots : ∀ i ∈ s, quad A (y + spike i (x i - y i)) = 0) :
    x ∈ charges A E := by
  refine mem_biUnion.mpr ⟨y,hy,mem_image.mpr ⟨s,?_,?_⟩⟩
  · simpa only [mem_union,mem_powersetCard,subset_univ,true_and] using len
  funext i
  unfold recover
  by_cases hi : i ∈ s
  · simp only [hi, ↓reduceIte]
    have r := roots i hi
    rw [affine A y i (zero i)] at r
    have h : quad A (y+spike i 1) - quad A y ≠ 0 := by
      intro he
      rw [he,mul_zero,add_zero] at r
      exact bad r
    have b : -quad A y / (quad A (y+spike i 1) - quad A y) = x i - y i := by
      apply (div_eq_iff h).mpr
      linear_combination -r
    rw [b]
    ring
  · simp only [hi, ↓reduceIte]
    exact off i hi

omit [Fintype I] [Fintype K] in
theorem undo (x y : I → K) (i : I) (h : ∀ k, k ≠ i → y k = x k) :
    y + spike i (x i - y i) = x := by
  funext k
  by_cases hk : k = i
  · subst k
    simp [spike]
  · simp [spike,hk,h k hk]

omit [Fintype K] in
theorem liftError (zero : ∀ i, A i i = 0) (C E : Finset (I → K)) (rect : box C)
    (err : ∀ x ∈ C, quad A x ≠ 0 → x ∈ E) (i j : I) (ne : i ≠ j)
    (mix : A i j + A j i ≠ 0)
    (hi : 1 < (C.image fun x ↦ x i).card) (hj : 1 < (C.image fun x ↦ x j).card)
    {x} (hx : x ∈ C) (good : x ∉ E) : x ∈ charges A E := by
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
  have d₀ : quad A x = 0 := by
    by_contra bad
    exact good (err x hx bad)
  have one (y) (hy : y ∈ C) (i : I) (h : ∀ k, k ≠ i → y k = x k) : quad A y = 0 := by
    by_contra bad
    apply far
    apply restore A zero (err _ hy bad) bad {i} (by simp)
    · simpa using h
    · intro k hk
      have e := mem_singleton.mp hk
      rw [e,undo x y i h,d₀]
  have d₁ := one (f x) xf i (fun _ h ↦ other _ _ _ h)
  have d₂ := one (g x) xg j (fun _ h ↦ other _ _ _ h)
  have d₃ : quad A (g (f x)) = 0 := by
    by_contra bad
    apply far
    apply restore A zero (err _ xfg bad) bad {i,j} (by simp [ne])
    · intro k hk
      simp only [mem_insert,mem_singleton,not_or] at hk
      exact (other _ _ _ hk.2).trans (other _ _ _ hk.1)
    · intro k hk
      simp only [mem_insert,mem_singleton] at hk
      rcases hk with e | e
      · subst k
        have t : ∀ k, k ≠ i → g (f x) k = g x k := by
          intro k hk
          by_cases he : k = j
          · subst k
            simp [g,slide, show f x j = x j from other _ _ _ ne.symm]
          · exact ((other _ _ _ he).trans (other _ _ _ hk)).trans (other _ _ _ he).symm
        rw [← show g x i = x i from other _ _ _ ne, undo _ _ i t,d₂]
      · subst k
        rw [← show f x j = x j from other _ _ _ ne.symm,
          undo (f x) (g (f x)) j (fun _ h ↦ other _ _ _ h),d₁]
  have r := difference A x i j (p (x i)-x i) (q (x j)-x j)
  have eq : g (f x) = x + spike i (p (x i)-x i) + spike j (q (x j)-x j) := by
    change f x + spike j (q (f x j)-f x j) = _
    rw [show f x j = x j from other _ _ _ ne.symm]; rfl
  rw [← eq,← show slide i p x = x + spike i (p (x i)-x i) from rfl,
    ← show slide j q x = x + spike j (q (x j)-x j) from rfl,d₃,d₁,d₂,d₀,
    sub_zero,sub_zero,add_zero] at r
  exact (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr u) (sub_ne_zero.mpr v)) mix) r.symm

variable [Nonempty I]

omit [Fintype K] in
theorem one_free (zero : ∀ i, A i i = 0) (mix : ∀ i j, i ≠ j → A i j + A j i ≠ 0)
    (C E : Finset (I → K)) (rect : box C) (err : ∀ x ∈ C, quad A x ≠ 0 → x ∈ E)
    {x} (hx : x ∈ C) (ok : x ∉ E) (far : x ∉ charges A E) : ∃ i, ∀ j, j ≠ i → (C.image fun x ↦ x j).card ≤ 1 := by
  have both : ¬ ∃ i j, i ≠ j ∧ 1 < (C.image fun x ↦ x i).card ∧
      1 < (C.image fun x ↦ x j).card := by
    rintro ⟨i,j,ne,h,k⟩
    exact far (liftError A zero C E rect err i j ne (mix i j ne) h k hx ok)
  have key : ∃ i, ∀ j, j ≠ i → (C.image fun x ↦ x j).card ≤ 1 := by
    by_cases any : ∃ i, 1 < (C.image fun x ↦ x i).card
    · obtain ⟨i,h⟩ := any
      exact ⟨i,fun j ne ↦ le_of_not_gt fun z ↦ both ⟨i,j,ne.symm,h,z⟩⟩
    · exact ⟨Classical.arbitrary I,fun j _ ↦ le_of_not_gt fun z ↦ any ⟨j,z⟩⟩
  exact key

theorem thin (zero : ∀ i, A i i = 0) (mix : ∀ i j, i ≠ j → A i j + A j i ≠ 0)
    (C E : Finset (I → K)) (rect : box C) (err : ∀ x ∈ C, quad A x ≠ 0 → x ∈ E)
    {x} (hx : x ∈ C) (ok : x ∉ E) (far : x ∉ charges A E) : C.card ≤ Fintype.card K := by
  obtain ⟨i,h⟩ := one_free A zero mix C E rect err hx ok far
  rw [← card_univ]
  apply card_le_card_of_injOn (fun x ↦ x i) (fun _ _ ↦ mem_univ _)
  intro x hx y hy eq
  funext j
  by_cases e : j = i
  · subst j; exact eq
  · exact (card_le_one.mp (h j e)) _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy)


variable (owner : J → I) (code : J → K → Bool) (G : Graph J Q) (T : ℕ)

theorem remote (zero : ∀ i, A i i = 0) (mix : ∀ i j, i ≠ j → A i j + A j i ≠ 0) :
    (correct A owner code G T \ charges A (errors A owner code G T)).card ≤
      Fintype.card K * monomials (Fintype.card J) T := by
  let L := correct A owner code G T \ charges A (errors A owner code G T)
  let P := polys (bits owner code) T
  apply le_trans _ (Nat.mul_le_mul_left _ (dim_le (bits owner code) T))
  apply sparse_cover L P
  intro x hx
  obtain ⟨good,far⟩ := mem_sdiff.mp hx
  obtain ⟨eq,w,path,fit,len⟩ := (mem_filter.mp good).2
  let s := (w.map Prod.fst).toFinset
  let v := bits owner code x
  let C := cells owner code s (fun j ↦ v j.val)
  have h : ∀ y ∈ C, G.Short T (bits owner code y) := by
    intro y hy
    refine ⟨w,path,?_,len⟩
    intro l hl
    have j : l.1 ∈ s := List.mem_toFinset.mpr (List.mem_map_of_mem hl)
    exact ((mem_filter.mp hy).2 ⟨l.1,j⟩).trans (fit l hl)
  have small : s.card ≤ T := (List.toFinset_card_le _).trans (by simpa using len)
  have no : x ∉ errors A owner code G T := fun h ↦ (mem_filter.mp h).2.1 eq
  have bound : C.card ≤ Fintype.card K :=
    thin A zero mix C _ (product _ _ _ _) (fun y hy ne ↦ mem_filter.mpr ⟨mem_univ _,ne,h y hy⟩)
      (mem_filter.mpr ⟨mem_univ x,fun _ ↦ rfl⟩) no far
  refine ⟨_,pattern_mem (bits owner code) v s ∅ (by simpa using small),?_,?_⟩
  · simp [pattern,v]
  · apply le_trans _ bound
    apply card_le_card
    intro y hy
    have a := (mem_filter.mp hy).2
    unfold pattern at a
    split at a
    · rename_i b
      exact mem_filter.mpr ⟨mem_univ _,fun j ↦ b.1 j.val j.property⟩
    · contradiction

theorem sharp (zero : ∀ i, A i i = 0) (mix : ∀ i j, i ≠ j → A i j + A j i ≠ 0) :
    (correct A owner code G T).card ≤
    min (patterns (Fintype.card J) T * max (Fintype.card K) (4*(errors A owner code G T).card))
      (Fintype.card K * monomials (Fintype.card J) T +
        (Fintype.card I + (Fintype.card I).choose 2) * (errors A owner code G T).card) := by
  refine le_min (count A owner code G T mix) ?_
  let E := errors A owner code G T
  let H := correct A owner code G T
  have sub : H ⊆ H \ charges A E ∪ charges A E := by
    intro x hx
    by_cases e : x ∈ charges A E
    · exact mem_union_right _ e
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,e⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (remote A owner code G T zero mix) (charges_le A E)))

end Branching.Program.Paper.Encoded.Reconstruction
end
