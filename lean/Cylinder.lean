import EncodedQuadratic

noncomputable section
namespace Branching.Program.Paper.Encoded
open Finset
open scoped Classical
variable {I K : Type}

private theorem moves {n : ℕ} (hn : 1 < n) (i : Fin n) : finRotate n i ≠ i := by
  cases n with
  | zero => omega
  | succ n =>
    intro e
    have v := congrArg Fin.val e
    rw [finRotate_apply,Fin.val_add_one] at v
    split at v
    · rename_i h
      subst i
      simp at v
      omega
    · omega

theorem rotate (s : Finset K) (h : 1 < s.card) :
    ∃ p : Equiv.Perm K, ∀ a ∈ s, p a ∈ s ∧ p a ≠ a := by
  let f := Fintype.equivFin ↥s
  let e : Equiv.Perm ↥s := f.trans ((finRotate _).trans f.symm)
  let v : ↥s ↪ K := ⟨Subtype.val,Subtype.val_injective⟩
  refine ⟨e.viaFintypeEmbedding v,?_⟩
  intro a ha
  let u : ↥s := ⟨a,ha⟩
  change (e.viaFintypeEmbedding v) (v u) ∈ s ∧ (e.viaFintypeEmbedding v) (v u) ≠ v u
  rw [Equiv.Perm.viaFintypeEmbedding_apply_image]
  refine ⟨(e u).property,fun z ↦ ?_⟩
  have y := congrArg f (v.injective z)
  exact moves (by simpa using h) (f u) (by simpa [e] using y)

variable [Field K]

def slide (i : I) (p : Equiv.Perm K) (x : I → K) := x + spike i (p (x i)-x i)

theorem same (i : I) (p : Equiv.Perm K) (x : I → K) : slide i p x i = p (x i) := by
  simp [slide,spike]

theorem other (i : I) (p : Equiv.Perm K) (x : I → K) {j : I} (ne : j ≠ i) :
    slide i p x j = x j := by simp [slide,spike,ne]

theorem inj (i : I) (p : Equiv.Perm K) : Function.Injective (slide i p) := by
  intro x y h
  funext k
  have a := congrFun h k
  by_cases e : k = i
  · subst k; rw [same,same] at a; exact p.injective a
  · rwa [other _ _ _ e,other _ _ _ e] at a

def box (C : Finset (I → K)) := ∀ i (p : Equiv.Perm K) x, x ∈ C →
  p (x i) ∈ C.image (fun t ↦ t i) → slide i p x ∈ C

variable [Fintype I] (A : I → I → K)

theorem four (C E : Finset (I → K)) (rect : box C)
    (err : ∀ x ∈ C, quad A x ≠ 0 → x ∈ E) (i j : I) (ne : i ≠ j)
    (mix : A i j + A j i ≠ 0)
    (hi : 1 < (C.image fun x ↦ x i).card) (hj : 1 < (C.image fun x ↦ x j).card) :
    C.card ≤ 4 * E.card := by
  obtain ⟨p,hp⟩ := rotate _ hi
  obtain ⟨q,hq⟩ := rotate _ hj
  let f := slide i p
  let g := slide j q
  let bad := fun t : (I → K) → (I → K) ↦ C.filter (fun x ↦ t x ∈ E)
  have count (t : (I → K) → (I → K)) (e : Function.Injective t) :
      (bad t).card ≤ E.card :=
    card_le_card_of_injOn t (fun _ h ↦ (mem_filter.mp h).2) e.injOn
  have sub : C ⊆ (bad id ∪ bad f) ∪ (bad g ∪ bad (g ∘ f)) := by
    intro x hx
    obtain ⟨a,u⟩ := hp _ (mem_image_of_mem _ hx)
    obtain ⟨b,v⟩ := hq _ (mem_image_of_mem _ hx)
    have xf := rect i p x hx a
    have xg := rect j q x hx b
    have xfg := rect j q _ xf (by rw [other _ _ _ ne.symm]; exact b)
    simp only [bad,mem_union,mem_filter,hx,true_and,Function.comp_apply,id_eq]
    by_contra! h
    have ok (t) (ht : t ∈ C) (no : t ∉ E) : quad A t = 0 := by
      by_contra z
      exact no (err t ht z)
    have r := difference A x i j (p (x i)-x i) (q (x j)-x j)
    have eq : g (f x) = x + spike i (p (x i)-x i) + spike j (q (x j)-x j) := by
      change f x + spike j (q (f x j)-f x j) = _
      rw [show f x j = x j from other _ _ _ ne.symm]; rfl
    rw [← eq,← show slide i p x = x + spike i (p (x i)-x i) from rfl,
      ← show slide j q x = x + spike j (q (x j)-x j) from rfl,ok _ xfg h.2.2,ok _ xf h.1.2,ok _ xg h.2.1,ok _ hx h.1.1,
      sub_zero,sub_zero,add_zero] at r
    exact (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr u) (sub_ne_zero.mpr v)) mix) r.symm
  have k := (card_le_card sub).trans (card_union_le _ _)
  have e := card_union_le (bad id) (bad f)
  have l := card_union_le (bad g) (bad (g ∘ f))
  have h := count id Function.injective_id
  have a := count f (inj _ _)
  have b := count g (inj _ _)
  have c := count (g ∘ f) ((inj _ _).comp (inj _ _))
  omega

theorem cylinder [Nonempty I] [Fintype K] (mix : ∀ i j, i ≠ j → A i j + A j i ≠ 0)
    (C E : Finset (I → K)) (rect : box C)
    (err : ∀ x ∈ C, quad A x ≠ 0 → x ∈ E) :
    C.card ≤ max (Fintype.card K) (4*E.card) := by
  by_cases both : ∃ i j, i ≠ j ∧ 1 < (C.image fun x ↦ x i).card ∧ 1 < (C.image fun x ↦ x j).card
  · obtain ⟨i,j,ne,a,b⟩ := both
    exact (four A C E rect err i j ne (mix i j ne) a b).trans (le_max_right _ _)
  have key : ∃ i, ∀ j, j ≠ i → (C.image fun x ↦ x j).card ≤ 1 := by
    by_cases any : ∃ i, 1 < (C.image fun x ↦ x i).card
    · obtain ⟨i,h⟩ := any
      exact ⟨i,fun j ne ↦ le_of_not_gt fun z ↦ both ⟨i,j,ne.symm,h,z⟩⟩
    · exact ⟨Classical.arbitrary I,fun j _ ↦ le_of_not_gt fun z ↦ any ⟨j,z⟩⟩
  obtain ⟨i,h⟩ := key
  apply le_trans _ (le_max_left _ _)
  rw [← card_univ]
  apply card_le_card_of_injOn (fun x ↦ x i) (fun _ _ ↦ mem_univ _)
  intro x hx y hy eq
  funext j
  by_cases e : j = i
  · subst j; exact eq
  · exact (card_le_one.mp (h j e)) _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy)

end Branching.Program.Paper.Encoded
end
