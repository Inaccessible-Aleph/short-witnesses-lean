import PaperLemmaFour

/-!
# Independent check of the statement and sampling law of Lemma 4

The last theorem exposes the hypotheses as predicates on words and
literal masks. Its conclusion uses Mathlib subsets and binomial coefficients.
-/
open Branching Branching.Program Branching.Program.Sample Branching.Program.Information
open Branching.Program.Information.Invisible Branching.TraceBias
open scoped Classical
namespace Independent
variable {n p : ℕ}

private theorem waysChoose (n s : ℕ) : ways n s = (n.choose s : Rat) := by
  induction n generalizing s with
  | zero => cases s <;> simp [ways]
  | succ n ih =>
    cases s with
    | zero => simp [ways]
    | succ s => rw [ways,ih,ih,Nat.choose_succ_succ,Rat.natCast_add,Rat.add_comm]

def subsets (U : Finset (Fin n)) (s : ℕ) :=
  (choices (coords U) s).map List.toFinset

theorem all_subsets (U : Finset (Fin n)) (s : ℕ) :
    (subsets U s).toFinset = U.powersetCard s := by
  have nd : (coords U).Nodup := (List.nodup_finRange n).filter _
  ext T
  rw [Finset.mem_powersetCard,List.mem_toFinset,subsets,List.mem_map]
  constructor
  · rintro ⟨C,h,rfl⟩
    obtain ⟨sub,l⟩ := mem_choices.mp h
    refine ⟨?_,by rw [List.toFinset_card_of_nodup (sub.nodup nd),l]⟩
    intro i hi
    have h := sub.subset (List.mem_toFinset.mp hi)
    simpa [coords] using h
  rintro ⟨sub,rfl⟩
  let C := (coords U).filter (fun v ↦ decide (v ∈ T))
  have e : C.toFinset = T := by
    ext i
    simp [C,coords]
    exact fun h ↦ sub h
  exact ⟨C,mem_choices.mpr ⟨List.filter_sublist,by rw [←List.toFinset_card_of_nodup (nd.filter _),e]⟩,e⟩

private theorem nodup {I : Type} [DecidableEq I] (l : List I)
    (h : l.toFinset.card = l.length) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    rw [List.toFinset_cons,List.length_cons] at h
    by_cases mem : a ∈ l.toFinset
    · rw [Finset.insert_eq_of_mem mem] at h
      have := List.toFinset_card_le l
      omega
    rw [Finset.card_insert_of_notMem mem] at h
    exact List.nodup_cons.mpr ⟨by simpa using mem,ih (by omega)⟩

theorem no_repetitions (U : Finset (Fin n)) (s : ℕ) :
    (subsets U s).Nodup := by
  apply nodup
  rw [all_subsets,Finset.card_powersetCard,subsets,List.length_map]
  have z := card_choices (coords U) s
  rw [coords_length,waysChoose,card] at z
  exact_mod_cast z.symm
open Branching.Program.Witness.Graph

private theorem total {I : Type} [DecidableEq I] (l : List I) (v : I → Rat) (h : l.Nodup) :
    Mass.count l v = ∑ i ∈ l.toFinset, v i := by
  induction l with
  | nil => simp [Mass.count_nil]
  | cons i l ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp h
    rw [Mass.count_cons,ih b,List.toFinset_cons,Finset.sum_insert (by simpa using a)]

private theorem mapped {I J : Type} (l : List I) (m : I → J) (v : J → Rat) :
    Mass.count (l.map m) v = Mass.count l (fun i ↦ v (m i)) := by
  induction l with
  | nil => simp [Mass.count_nil]
  | cons i l ih => rw [List.map_cons,Mass.count_cons,ih,Mass.count_cons]

theorem sampling (Ω : Finset (Word n)) (U : Finset (Fin n)) (f : Labels n p)
    (B : Finset (Fin p)) (s : ℕ) (hs : s ≤ U.card) :
    probability Ω U f B s =
      (∑ x ∈ Ω, ((U.card.choose s : ℕ) : Rat)⁻¹ *
        ∑ T ∈ U.powersetCard s,
          (if (let y := fun i ↦ if i ∈ T then !(x i) else x i
               y ∈ Ω ∧ ∀ i ∉ B, f i y = f i x) then (1:Rat) else 0)) / Ω.card := by
  rw [uniform_formula Ω U f B hs,waysChoose,total _ _ Ω.nodup_toList,Finset.toList_toFinset]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro x _
  congr 1
  rw [←all_subsets,←total _ _ (no_repetitions U s),subsets,mapped]
  apply count_agree
  intro C _
  have e : changeBits x C = fun i ↦ if i ∈ C.toFinset then !(x i) else x i := by
    funext i
    simp [changeBits]
  rw [e]
  split
  · exact ind_on (by assumption)
  · exact ind_off (by assumption)

open Filter Real
open scoped Topology

/-- The original statement expressed with ordinary finite sums. -/
theorem many_changes (K₀ δ : ℝ) (_min : 1 ≤ K₀) (pos : 0 < δ) (_max : δ < 1) :
    ∃ C : ℕ, 0 < C ∧
      ∀ (p : ℕ → ℕ) (Ω : ∀ n, Finset (Fin n → Bool)) (U : ∀ n, Finset (Fin n))
        (f : ∀ n, Fin (p n) → (Fin n → Bool) → ℕ) (c : ∀ n, Fin (p n) → ℕ → Fin n → Option Bool),
      Tendsto p atTop atTop →
      Tendsto (fun n : ℕ ↦ ((n:ℝ) - logb 2 (Ω n).card) / n) atTop (𝓝 0) →
      (∀ᶠ n in atTop, (Ω n).Nonempty ∧ n ≤ 2*(U n).card ∧
        (∀ i, ∀ x ∈ Ω n, ∀ v e, c n i (f n i x) v = some e → x v = e) ∧
        (∀ i, ∀ x ∈ Ω n, ∀ y ∈ Ω n, f n i x < f n i y →
          ∃ v e, c n i (f n i x) v = some e ∧ y v ≠ e) ∧
        ∀ x ∈ Ω n, ((∑ i, (Finset.univ.filter fun v ↦
          (c n i (f n i x) v).isSome).card : ℕ) : ℝ) ≤ K₀*(U n).card) →
      ∃ (B : ∀ n, Finset (Fin (p n))) (j : ℕ → ℕ),
        Tendsto (fun n ↦ (j n : ℝ)/n) atTop (𝓝 0) ∧
        Tendsto (fun n : ℕ ↦ ((n:ℝ) - logb 2 (Ω n).card + Real.sqrt n)/j n)
          atTop (𝓝 0) ∧
        ∀ᶠ n in atTop, ((B n).card : ℝ) ≤ δ*p n ∧ 0 < j n ∧ j n ≤ (U n).card ∧
          ((2:Rat)^(C*j n))⁻¹ ≤
            (∑ x ∈ Ω n, (((U n).card.choose (j n) : ℕ) : Rat)⁻¹ *
              ∑ T ∈ (U n).powersetCard (j n),
                (if (let y := fun i ↦ if i ∈ T then !(x i) else x i
                     y ∈ Ω n ∧ ∀ i ∉ B n, f n i y = f n i x)
                  then (1:Rat) else 0)) / (Ω n).card := by
  obtain ⟨C,cp,h⟩ := lemma4 K₀ δ pos
  refine ⟨C,cp,?_⟩
  intro p Ω U f c many small raw
  obtain ⟨B,j,jlim,dlim,ev⟩ := h p Ω U f c many small (raw.mono fun n e ↦
    ⟨e.1,e.2.1,⟨e.2.2.1,e.2.2.2.1⟩,e.2.2.2.2⟩)
  refine ⟨B,j,jlim,dlim,?_⟩
  filter_upwards [ev] with n hn
  obtain ⟨cap,jp,ju,ok⟩ := hn
  rw [sampling _ _ _ _ _ ju] at ok
  exact ⟨cap,jp,ju,ok⟩

end Independent

#check Independent.sampling
#print axioms Independent.sampling
#check Independent.many_changes
#print axioms Independent.many_changes
