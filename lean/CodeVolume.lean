import ExactCover

/-! A cost distribution on words counts the affordable tuples. An
explicit offset pays for the two completion words even at small budgets. -/
noncomputable section
namespace Branching.Program.Encoded.Optimum
open Finset Witness TraceBias Coding
open scoped Classical
set_option maxHeartbeats 1500000

section
variable {K : Type} [Fintype K]

def ball (I : Type) [Fintype I] [DecidableEq I] (c : K → ℕ) (T offset : ℕ) : Finset (I → K) :=
  univ.filter fun x ↦ (∑ i, c (x i)) + offset ≤ T

def volume (c : K → ℕ) (m T offset : ℕ) := (ball (Fin m) c T offset).card

variable {I : Type} [Fintype I] (c : K → ℕ)

theorem volume_eq (I : Type) [Fintype I] [DecidableEq I] (m T a : ℕ) (size : Fintype.card I = m) :
    (ball I c T a).card = volume c m T a := by
  let e := Fintype.equivFinOfCardEq size
  unfold volume
  apply le_antisymm
  · apply card_le_card_of_injOn (fun x i ↦ x (e.symm i))
    · intro x hx
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      change (∑ i, c (x (e.symm i))) + a ≤ T
      rw [Equiv.sum_comp e.symm (fun i ↦ c (x i))]
      exact (mem_filter.mp hx).2
    · intro x _ y _ h
      funext i
      simpa using congrFun h (e i)
  · apply card_le_card_of_injOn (fun x i ↦ x (e i))
    · intro x hx
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      change (∑ i, c (x (e i))) + a ≤ T
      rw [Equiv.sum_comp e (fun i ↦ c (x i))]
      exact (mem_filter.mp hx).2
    · intro x _ y _ h
      funext i
      simpa using congrFun h (e.symm i)

/-- Deleting a specified coordinate loses at most one factor of the alphabet size. -/
theorem deleteBound (T : ℕ) (i : I) (S : Finset (I → K))
    (hs : ∀ x ∈ S, ∑ j ∈ univ.erase i, c (x j) ≤ T) :
    S.card ≤ Fintype.card K * volume c (Fintype.card I-1) T 0 := by
  let U := univ.erase i
  have sz : Fintype.card ↥U = Fintype.card I-1 := by simp [U]
  rw [← volume_eq c ↥U _ _ _ sz, ← card_univ (α:=K), ← card_product]
  apply card_le_card_of_injOn (fun x ↦ (x i, fun j : ↥U ↦ x j.val))
  · intro x hx
    apply mem_product.mpr
    refine ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    change (∑ j : ↥U, c (x j.val)) + 0 ≤ T
    rw [← sum_subtype U (fun _ ↦ Iff.rfl) (fun j ↦ c (x j)), add_zero]
    exact hs x hx
  · intro x _ y _ h
    funext j
    by_cases e : j = i
    · subst j; exact congrArg Prod.fst h
    exact congrFun (congrArg Prod.snd h) ⟨j,by simp [U,e]⟩

end

variable {I K L : Type} [Fintype I] [Field K] [Fintype K] [Fintype L]
variable (A : I → I → K) (enc : K → L → Bool) (inj : Function.Injective enc)

def certified (T : ℕ) : Finset (I → K) := univ.filter (Eligible A enc inj T)

theorem upperVolume [Nonempty I] (T : ℕ) :
    (certified A enc inj T).card ≤ Fintype.card I * Fintype.card K *
      volume (cost enc inj) (Fintype.card I - 1) T 0 := by
  let C := cost enc inj
  let S (i : I) := univ.filter fun x : I → K ↦ ∑ j ∈ univ.erase i, C (x j) ≤ T
  have inside : certified A enc inj T ⊆ univ.biUnion S := by
    intro x hx
    rcases (mem_filter.mp hx).2.2 with all | ⟨i,_,hi⟩
    · let i : I := Classical.arbitrary I
      exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _, le_trans
        (sum_le_sum_of_subset_of_nonneg (erase_subset i univ)
          (fun j _ _ ↦ Nat.zero_le (C (x j)))) all⟩⟩
    · exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  apply le_trans ((card_le_card inside).trans card_biUnion_le)
  have h := sum_le_sum (s:=univ) fun i _ ↦ deleteBound C T i (S i)
    (fun _ hx ↦ (mem_filter.mp hx).2)
  simpa only [sum_const, card_univ,smul_eq_mul,mul_assoc,C] using h

/-- Complete two reserved positions to a zero and pay their full word lengths. -/
theorem lowerVolume (T : ℕ) (i j : I) (ne : i ≠ j) (z : A j j = 0)
    (mixed : A i j + A j i ≠ 0) :
    volume (cost enc inj) (Fintype.card I - 2) T (2 * Fintype.card L) ≤
      (certified A enc inj T).card := by
  let R := (univ.erase i).erase j
  have sz : Fintype.card ↥R = Fintype.card I - 2 := by
    rw [Fintype.card_coe, show R = (univ.erase i).erase j from rfl,
      card_erase_of_mem (by simp [ne.symm]), card_erase_of_mem (mem_univ i),card_univ]
    omega
  rw [← volume_eq _ ↥R _ _ _ sz]
  choose g good keep using fun x : ↥R → K ↦ finish_two A z mixed R
    (by simp [R]) (by simp [R]) x
  have pay (a : K) : cost enc inj a ≤ Fintype.card L :=
    Nat.find_min' (exists_set enc inj a) ⟨univ, card_univ, fun y h ↦
      inj (funext fun k ↦ h k (mem_univ _))⟩
  apply card_le_card_of_injOn g
  · intro x hx
    refine mem_filter.mpr ⟨mem_univ _,good x, Or.inl ?_⟩
    let f := fun k ↦ cost enc inj (g x k)
    have h : ∑ k ∈ R, f k = ∑ k : ↥R, cost enc inj (x k) := by
      rw [sum_subtype R (fun _ ↦ Iff.rfl)]
      exact sum_congr rfl fun k _ ↦ congrArg (cost enc inj) (keep x k)
    have u := sum_erase_add univ f (mem_univ i)
    have v := sum_erase_add (univ.erase i) f (show j ∈ univ.erase i by simp [ne.symm])
    have b := (mem_filter.mp hx).2
    rw [← h] at b
    have hi : f i ≤ Fintype.card L := pay _
    have hj : f j ≤ Fintype.card L := pay _
    change ∑ k, f k ≤ T
    unfold R at b
    omega
  · intro x _ y _ eq
    funext k
    exact (keep x k).symm.trans ((congrFun eq k.val).trans (keep y k))

/-- Both bounds enclose one attained maximum. Soundness is required only through T. -/
theorem optimalVolume (T : ℕ) (i j : I) (ne : i ≠ j)
    (zero : ∀ k, A k k = 0) (mixed : ∀ k h, k ≠ h → A k h + A h k ≠ 0) :
    let S := certified A enc inj T
    let C := cost enc inj
    volume C (Fintype.card I - 2) T (2 * Fintype.card L) ≤ S.card ∧
    S.card ≤ Fintype.card I * Fintype.card K * volume C (Fintype.card I - 1) T 0 ∧
    (∃ (V : Type) (G : Graph (I × L) V), Finite V ∧ DAG G ∧
      (errors A Prod.fst (coded enc) G T).card = 0 ∧
      correct A Prod.fst (coded enc) G T = S) ∧
    ∀ (V : Type) (G : Graph (I × L) V),
      (errors A Prod.fst (coded enc) G T).card = 0 →
      correct A Prod.fst (coded enc) G T ⊆ S := by
  let : Nonempty I := ⟨i⟩
  refine ⟨lowerVolume A enc inj T i j ne (zero j) (mixed i j ne),
    upperVolume A enc inj T, ?_, ?_⟩
  · obtain ⟨V,G,fin,dag,h⟩ := attained A enc inj zero mixed T
    refine ⟨V,G,fin,dag,card_eq_zero.mpr (eq_empty_of_forall_notMem ?_),?_⟩
    · intro x hx
      exact (wrong.mp hx).1 ((h x).mp (wrong.mp hx).2).1
    · ext x
      rw [right, certified,mem_filter]
      exact ⟨fun hx ↦ ⟨mem_univ _,(h x).mp hx.2⟩,
        fun hx ↦ ⟨hx.2.1,(h x).mpr hx.2⟩⟩
  · intro V G nil x hx
    apply mem_filter.mpr
    refine ⟨mem_univ _,necessary A enc inj zero mixed T G ?_ x (right.mp hx).2⟩
    intro y hy
    by_contra bad
    have he : y ∈ errors A Prod.fst (coded enc) G T := wrong.mpr ⟨bad,hy⟩
    exact (Nat.ne_of_gt (card_pos.mpr ⟨y,he⟩)) nil

end Branching.Program.Encoded.Optimum
end
