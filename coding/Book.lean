import LinearBits
/-! A reserved all-one prefix followed by a constant-weight word. -/
noncomputable section
namespace Branching.Program.Paper.Encoded.Coding
open Finset Witness TraceBias Real Filter
open scoped Classical Topology

variable {L B K : Type} {t m k d : ℕ}

structure Book (K L B : Type) (d : ℕ) where
  enc : K → L → Bool
  inj : Function.Injective enc
  val : B ↪ K
  readSet : B → Finset L
  cost : ∀ b, (readSet b).card ≤ d
  isolate : ∀ b x, (∀ j ∈ readSet b, enc x j = enc (val b) j) → x = val b

abbrev Layer (m k : ℕ) := ↥(powersetCard k (univ : Finset (Fin m)))
abbrev Slots (t m : ℕ) := Fin t ⊕ Fin m

theorem layer_card : Fintype.card (Layer m k) = m.choose k := by
  simp [Layer]

theorem reserve [Fintype K] (lo : 2^m ≤ Fintype.card K)
    (hi : Fintype.card K + 2^m ≤ 2^(t+m)) (k : ℕ) :
    Nonempty (Book K (Slots t m) (Layer m k) (t+k)) := by
  let full (f : Slots t m → Bool) := ∀ i, f (.inl i) = true
  let just (b : Layer m k) := (univ : Finset (Fin t)).disjSum b.val
  let word (b : Layer m k) (j : Slots t m) := decide (j ∈ just b)
  have size (b : Layer m k) : (just b).card = t+k := by
    simp [just,(mem_powersetCard.mp b.property).2]
  have cap : Fintype.card {f // full f} ≤ 2^m := by
    let r : {f // full f} → Fin m → Bool := fun f j ↦ f.val (.inr j)
    have h : Function.Injective r := by
      intro x y eq
      apply Subtype.ext
      funext j
      cases j with
      | inl i => exact (x.property i).trans (y.property i).symm
      | inr j => exact congrFun eq j
    simpa [Fintype.card_fun] using Fintype.card_le_of_injective r h
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card K ≤ Fintype.card {f // ¬full f} by
      rw [Fintype.card_subtype_compl]
      simp only [Fintype.card_fun,Fintype.card_bool,Slots,Fintype.card_sum,Fintype.card_fin]
      exact Nat.le_sub_of_add_le ((Nat.add_le_add_left cap _).trans hi))
  obtain ⟨v⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Layer m k) ≤ Fintype.card K by
      rw [layer_card]; exact (Nat.choose_le_two_pow ..).trans lo)
  let enc (x : K) := if h : ∃ b, v b = x then word h.choose else (f x).val
  have selected (b) : enc (v b) = word b := by
    have h : ∃ a, v a = v b := ⟨b,rfl⟩
    unfold enc
    rw [dite_eq_left h, v.injective h.choose_spec]
  have recoverWord (b) (x) (same : ∀ j ∈ just b, enc x j = enc (v b) j) : x = v b := by
    have g (j) (h : j ∈ just b) : enc x j = true := by rw [same j h,selected]; simp [word,h]
    by_cases u : ∃ a, v a = x
    · obtain ⟨a,rfl⟩ := u
      have sub : just b ⊆ just a := by
        intro j h
        have z := g j h
        simpa [selected,word] using z
      have eq := eq_of_subset_of_card_le sub (by rw [size,size])
      have e : a = b := by
        apply Subtype.ext
        ext j
        simpa [just] using (show Sum.inr j ∈ just a ↔ Sum.inr j ∈ just b by rw [eq])
      rw [e]
    · apply False.elim
      apply (f x).property
      intro i
      simpa only [enc,dite_eq_right u] using g (.inl i) (by simp [just])
  have inj : Function.Injective enc := by
    intro x y e
    by_cases a : ∃ b, v b = x
    · obtain ⟨b,rfl⟩ := a
      exact (recoverWord b y (fun j _ ↦ congrFun e.symm j)).symm
    by_cases b : ∃ b, v b = y
    · obtain ⟨v,rfl⟩ := b
      exact recoverWord v x (fun j _ ↦ congrFun e j)
    exact f.injective (Subtype.ext (by simpa only [enc,dite_eq_right a,dite_eq_right b] using e))
  exact ⟨⟨enc,inj,v,just,fun b ↦ (size b).le,recoverWord⟩⟩

end Branching.Program.Paper.Encoded.Coding
end
