import EncodedRate
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Restrict short bit patterns to any finite domain. A greedy span argument
counts the union using one monomial per set of queried bits. -/
noncomputable section
namespace Branching.Program.Encoded
open Finset Module Submodule
open scoped Classical

variable {X J : Type} [Fintype X] [Fintype J]

theorem sparse_cover (L : Finset X) (P : Submodule ℚ (X → ℚ)) (q : ℕ)
    (hit : ∀ x ∈ L, ∃ f ∈ P, f x ≠ 0 ∧ (L.filter fun y ↦ f y ≠ 0).card ≤ q) :
    L.card ≤ q * finrank ℚ P := by
  have aux (d : ℕ) (V : Submodule ℚ (X → ℚ)) (R : Finset X) (rp : R ⊆ L)
      (le : V ≤ P) (zero : ∀ x ∈ R, ∀ g ∈ V, g x = 0)
      (bound : finrank ℚ P ≤ finrank ℚ V + d) : R.card ≤ q*d := by
    induction d generalizing V R with
    | zero =>
      rcases R.eq_empty_or_nonempty with e|⟨x,hx⟩
      · simp [e]
      obtain ⟨f,hf,ne,_⟩ := hit x (rp hx)
      have lt : V < P := lt_of_le_not_ge le (fun h ↦ ne (zero x hx _ (h hf)))
      have := Submodule.finrank_lt_finrank_of_lt lt
      omega
    | succ d ih =>
      rcases R.eq_empty_or_nonempty with e|⟨x,hx⟩
      · simp [e]
      obtain ⟨f,hf,ne,cost⟩ := hit x (rp hx)
      let W := V ⊔ span ℚ {f}
      have le' : W ≤ P := sup_le le (span_le.mpr (Set.singleton_subset_iff.mpr hf))
      have lt : V < W := lt_of_le_not_ge le_sup_left (fun h ↦ ne
        (zero x hx _ (h ((show span ℚ {f} ≤ W from le_sup_right) (mem_span_of_mem (Set.mem_singleton f))))))
      have := Submodule.finrank_lt_finrank_of_lt lt
      have z (y) (hy : y ∈ R.filter (fun y ↦ ¬ f y ≠ 0)) : ∀ g ∈ W, g y = 0 := by
        obtain ⟨ry,h⟩ := mem_filter.mp hy
        let Z : Submodule ℚ (X → ℚ) :=
          { carrier := {g | g y = 0}
            zero_mem' := rfl
            add_mem' := fun {a b} ha hb ↦ by
              change a y = 0 at ha
              change b y = 0 at hb
              change a y + b y = 0
              rw [ha,hb,add_zero]
            smul_mem' := fun c a ha ↦ by
              change a y = 0 at ha
              change c * a y = 0
              rw [ha,mul_zero] }
        have a : W ≤ Z := sup_le (fun g hg ↦ zero y ry g hg)
          (span_le.mpr (Set.singleton_subset_iff.mpr (show f ∈ Z from not_not.mp h)))
        exact fun g hg ↦ a hg
      have b := ih W _ (fun _ h ↦ rp (mem_filter.mp h).1) le' z (by omega)
      have a : (R.filter fun y ↦ f y ≠ 0).card ≤ q :=
        (card_le_card (filter_subset_filter _ rp)).trans cost
      rw [Nat.mul_succ]
      have e := card_filter_add_card_filter_not (s:=R) (fun y ↦ f y ≠ 0)
      omega
  exact aux _ ⊥ L (Subset.refl _) bot_le
    (fun _ _ g hg ↦ by have t : g = 0 := hg; rw [t]; rfl) (Nat.le_add_left _ _)

def monomials (M T : ℕ) := ∑ k ∈ range (min T M + 1), M.choose k

def indices (J : Type) [Fintype J] (T : ℕ) :=
  (range (min T (Fintype.card J)+1)).biUnion (fun k ↦ powersetCard k (univ : Finset J))

variable (b : X → J → Bool)

def mon (s : Finset J) (x : X) : ℚ := if ∀ j ∈ s, b x j = true then 1 else 0

def polys (T : ℕ) := span ℚ (↑((indices J T).image (mon b)) : Set (X → ℚ))

theorem dim_le (T : ℕ) : finrank ℚ (polys b T) ≤ monomials (Fintype.card J) T := by
  unfold polys
  refine le_trans (finrank_span_le_card _) ?_
  rw [Finset.toFinset_coe]
  apply card_image_le.trans
  apply card_biUnion_le.trans
  simp [monomials]

def pattern (v : J → Bool) (s t : Finset J) (x : X) : ℚ :=
  if (∀ j ∈ s, b x j = v j) ∧ (∀ j ∈ t, b x j = true) then 1 else 0

theorem pattern_mem (v : J → Bool) (s t : Finset J) {T : ℕ} (h : s.card+t.card ≤ T) :
    pattern b v s t ∈ polys b T := by
  induction s using Finset.induction_on generalizing t with
  | empty =>
    have ht : t ∈ indices J T :=
      mem_biUnion.mpr ⟨t.card,mem_range.mpr (Nat.lt_succ_of_le
        (le_min (by simpa using h) (card_le_univ _))),mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩
    rw [show pattern b v ∅ t = mon b t by funext x; simp [pattern,mon]]
    exact mem_span_of_mem (mem_image_of_mem _ ht)
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi] at h
    have a := ih t (by omega)
    have c := ih (insert i t) (by have := card_insert_le i t; omega)
    cases e : v i with
    | true =>
      rw [show pattern b v (insert i s) t = pattern b v s (insert i t) by
        funext x
        simp only [pattern,forall_mem_insert,e]
        split_ifs <;> first | rfl | tauto]
      exact c
    | false =>
      have eq : pattern b v (insert i s) t = pattern b v s t - pattern b v s (insert i t) := by
        funext x
        simp only [pattern,Pi.sub_apply,forall_mem_insert,e]
        cases b x i <;> simp
      rw [eq]
      exact (polys b T).sub_mem a c

end Branching.Program.Encoded
end
