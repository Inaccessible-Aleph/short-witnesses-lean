import PaperTruncated

noncomputable section
namespace Branching.Program.Paper.ClockProof
open Finset Real Ordered History
open scoped Classical

/-! Count the Boolean differences that can occur in a truncated class. -/
namespace Model
variable {n p : ℕ} (M : Model n p) {t : ℝ}
def flip (x : W n) (C : Finset (Fin n)) : W n :=
  fun k ↦ if k ∈ C then !x k else x k

def diff (x y : W n) := univ.filter fun k ↦ x k ≠ y k

theorem undo (x y : W n) : flip x (diff x y) = y := by
  funext k
  simp only [flip,diff,mem_filter,mem_univ,true_and]
  cases x k <;> cases y k <;> simp

def good (B : List (Fin p)) (x : W n) (C : Finset (Fin n)) : Prop :=
  let y := flip x C
  y ∈ M.X ∧ ∀ i ∉ B.toFinset, M.f i y = M.f i x

def count (B : List (Fin p)) (x : W n) (j : ℕ) : ℝ :=
  ∑ C ∈ M.U.powersetCard j, if M.good B x C then 1 else 0

def probability (B : List (Fin p)) (j : ℕ) :=
  av M.X fun x ↦ ((M.U.card.choose j:ℕ):ℝ)⁻¹ * M.count B x j

def J (t : ℝ) := (range (M.U.card+1)).filter fun j : ℕ ↦ (j:ℝ) ≤ 2*M.size t

theorem prob_cap (B : List (Fin p)) {j : ℕ} (hj : j ≤ M.U.card) :
    M.probability B j ≤ 1 := by
  apply av_bound M.ne
  intro x _
  have h : M.count B x j ≤ (M.U.card.choose j:ℝ) := by
    unfold count
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast (card_filter_le _ _).trans_eq (card_powersetCard _ _)
  have z : (0:ℝ) < M.U.card.choose j := by exact_mod_cast Nat.choose_pos hj
  rwa [inv_mul_eq_div,div_le_one z]

def inc (D : List (Fin n)) (C : Finset (Fin n)) : ℝ := if ∀ i ∈ C, i ∈ D then 1 else 0

theorem inside_prob (t : ℝ) (C : Finset (Fin n)) (h : C ⊆ M.U) :
    E t M.U.toList (fun D ↦ inc D C) = t^C.card := by
  refine Eq.trans ?_ (inclusion t _ M.U.nodup_toList C
    (fun i hi ↦ mem_toList.mpr (h hi)))
  exact eqE _ _ fun D _ ↦ by unfold inc; split_ifs <;> rfl

def per (B : List (Fin p)) (x : W n) (D : List (Fin n)) (j : ℕ) :=
  ∑ C ∈ M.U.powersetCard j, inc D C * (if M.good B x C then 1 else 0)

theorem per_mean (t : ℝ) (B : List (Fin p)) (x : W n) (j : ℕ) :
    E t M.U.toList (fun D ↦ M.per B x D j) = t^j * M.count B x j := by
  unfold per count
  rw [liftSum,mul_sum]
  apply sum_congr rfl
  intro C h
  obtain ⟨sub,eq⟩ := mem_powersetCard.mp h
  rw [scale,M.inside_prob t C sub,eq]

theorem mass_cap {x : W n} (hx : x ∈ M.X) (B : List (Fin p)) (t : ℝ)
    (D : List (Fin n)) (hd : D.Sublist M.U.toList) :
    M.massAt t B D x ≤ 1 + ∑ j ∈ M.J t, M.per B x D j := by
  have nn (j) : 0 ≤ M.per B x D j := by
    apply sum_nonneg
    intro C _
    unfold inc
    split_ifs <;> norm_num
  unfold massAt
  split
  case isFalse => exact le_add_of_nonneg_right (sum_nonneg fun j _ ↦ nn j)
  next short =>
    let Y := M.Y D B x
    let S := M.J t
    let f := fun y ↦ (diff x y).card
    have sub (y : W n) (hy : y ∈ Y) : ∀ i ∈ diff x y, i ∈ D := by
      intro i hi
      exact Classical.byContradiction fun v ↦
        (mem_filter.mp hi).2 (((M.memY hx).mp hy).2.2 i v).symm
    have card (y) (hy : y ∈ Y) : f y ≤ D.length :=
      (card_le_card (show diff x y ⊆ D.toFinset from fun _ h ↦
        List.mem_toFinset.mpr (sub y hy _ h))).trans (List.toFinset_card_le D)
    have map (y) (hy : y ∈ Y) : f y ∈ S := by
      have h := hd.length_le
      rw [length_toList] at h
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ((card y hy).trans h)),
        (show (f y:ℝ) ≤ D.length by exact_mod_cast card y hy).trans short⟩
    apply le_add_of_nonneg_of_le zero_le_one
    change (Y.card:ℝ) ≤ ∑ j ∈ S, M.per B x D j
    rw [show (Y.card:ℝ) = ∑ _ ∈ Y, (1:ℝ) by simp,← sum_fiberwise_of_maps_to map]
    apply sum_le_sum
    intro j _
    let T := (M.U.powersetCard j).filter fun C ↦ (∀ i ∈ C, i ∈ D) ∧ M.good B x C
    have h : (Y.filter fun y ↦ f y = j).card ≤ T.card := by
      apply card_le_card_of_injOn (diff x)
      · intro y hy
        obtain ⟨v,w⟩ := mem_filter.mp hy
        have b := (M.memY hx).mp v
        refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨fun k hk ↦
          mem_toList.mp (hd.subset (sub y v k hk)),w⟩,sub y v,?_⟩
        unfold good
        rw [undo]
        exact ⟨b.1,fun i hi ↦ b.2.1 i (mt List.mem_toFinset.mpr hi)⟩
      intro y _ z _ e
      exact (undo x y).symm.trans ((congrArg (flip x) e).trans (undo x z))
    have e : M.per B x D j = (T.card:ℝ) := by
      rw [show (T.card:ℝ) = ∑ _ ∈ T, (1:ℝ) by simp]
      unfold T per
      rw [sum_filter]
      apply sum_congr rfl
      intro C _
      unfold inc
      split_ifs <;> norm_num <;> tauto
    rw [sum_const,nsmul_eq_mul,mul_one,e]
    exact_mod_cast h

end Model
end Branching.Program.Paper.ClockProof
