import OctaveGrid

/-! Uniform layers. Removing one uniformly chosen member lands uniformly on
the preceding layer. The same double count gives the mean retained load. -/
noncomputable section
namespace Branching.Program.Paper.ClockProof.Fixed
open Finset
open scoped Classical

variable {n : ℕ} (U : Finset (Fin n)) (i : ℕ)

theorem incidence (f : Finset (Fin n) → Fin n → ℝ) :
    (∑ D ∈ powersetCard (i+1) U, ∑ k ∈ D, f (D.erase k) k) =
    ∑ C ∈ powersetCard i U, ∑ k ∈ U \ C, f C k := by
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun z _ ↦ ⟨z.1.erase z.2,z.2⟩)
      (fun z _ ↦ ⟨insert z.2 z.1,z.2⟩) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨D,k⟩ h
    obtain ⟨a,b⟩ := mem_sigma.mp h
    obtain ⟨sub,c⟩ := mem_powersetCard.mp a
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr
      ⟨(erase_subset _ _).trans sub,by rw [card_erase_of_mem b,c,Nat.add_sub_cancel]⟩,
      mem_sdiff.mpr ⟨sub b,notMem_erase _ _⟩⟩
  · rintro ⟨C,k⟩ h
    obtain ⟨a,b⟩ := mem_sigma.mp h
    obtain ⟨sub,c⟩ := mem_powersetCard.mp a
    obtain ⟨ku,kn⟩ := mem_sdiff.mp b
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr
      ⟨insert_subset ku sub,by rw [card_insert_of_notMem kn,c]⟩,mem_insert_self _ _⟩
  · rintro ⟨D,k⟩ h
    simp [insert_erase (mem_sigma.mp h).2]
  · rintro ⟨C,k⟩ h
    simp [erase_insert (mem_sdiff.mp (mem_sigma.mp h).2).2]

theorem exists_layer (h : i ≤ U.card) : (powersetCard i U).Nonempty :=
  card_pos.mp (by rw [card_powersetCard]; exact Nat.choose_pos h)

theorem deletion (h : i < U.card) (f : Finset (Fin n) → ℝ) :
    av (powersetCard (i+1) U) (fun D ↦ ∑ k ∈ D, f (D.erase k)) =
      (i+1:ℕ) * av (powersetCard i U) f := by
  let A := powersetCard (i+1) U
  let B := powersetCard i U
  have ha : (A.card:ℝ) ≠ 0 := by exact_mod_cast (exists_layer U _ h).card_pos.ne'
  have hb : (B.card:ℝ) ≠ 0 := by exact_mod_cast (exists_layer U _ h.le).card_pos.ne'
  have a (g : Finset (Fin n) → ℝ) :
      (∑ D ∈ A, ∑ k ∈ D, g (D.erase k)) = ((U.card-i:ℕ):ℝ)*∑ C ∈ B, g C := by
    refine (incidence U i (fun C _ ↦ g C)).trans ?_
    rw [mul_sum]
    apply sum_congr rfl
    intro C hc
    obtain ⟨s,c⟩ := mem_powersetCard.mp hc
    rw [sum_const,card_sdiff_of_subset s,c,nsmul_eq_mul]
  have b : (A.card:ℝ)*((i+1:ℕ):ℝ) = ((U.card-i:ℕ):ℝ)*B.card := by
    have v := a (fun _ ↦ 1)
    have t : (∑ D ∈ A, ∑ _k ∈ D, (1:ℝ)) = ∑ _D ∈ A, ((i+1:ℕ):ℝ) := by
      refine sum_congr rfl (fun D hd ↦ ?_)
      rw [sum_const,nsmul_eq_mul,mul_one,(mem_powersetCard.mp hd).2]
    rw [t,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one] at v
    exact v
  change (∑ D ∈ A, ∑ k ∈ D, f (D.erase k)) / A.card = _ * ((∑ C ∈ B, f C) / B.card)
  rw [a f]
  field_simp
  linarith [congrArg (fun z : ℝ ↦ z * ∑ C ∈ B, f C) b]

theorem retained (h : i ≤ U.card) (w : Fin n → ℝ) :
    av (powersetCard i U) (fun D ↦ ∑ k ∈ D, w k) * U.card = i * ∑ k ∈ U, w k := by
  induction h using Nat.decreasingInduction with
  | self =>
    have e : powersetCard U.card U = {U} := by
      ext D
      rw [mem_powersetCard,mem_singleton]
      exact ⟨fun ⟨a,b⟩ ↦ eq_of_subset_of_card_le a b.ge,by rintro rfl; exact ⟨Subset.rfl,rfl⟩⟩
    rw [e]
    simp [av,mul_comm]
  | of_succ i hi ih =>
    have r := deletion U i hi (fun C ↦ ∑ k ∈ C, w k)
    have a : av (powersetCard (i+1) U) (fun D ↦ ∑ k ∈ D, ∑ j ∈ D.erase k, w j) =
        i * av (powersetCard (i+1) U) (fun D ↦ ∑ k ∈ D, w k) := by
      rw [← av_mul]
      apply av_eq
      intro D hd
      have b := (mem_powersetCard.mp hd).2
      calc
        _ = ∑ k ∈ D, ((∑ j ∈ D, w j)-w k) :=
          sum_congr rfl (fun k hk ↦ sum_erase_eq_sub hk)
        _ = _ := by rw [sum_sub_distrib,sum_const,nsmul_eq_mul,b,Nat.cast_succ]; ring
    rw [a] at r
    have pp : 0 < ((i+1:ℕ):ℝ) := by positivity
    apply (mul_left_cancel₀ pp.ne')
    rw [← mul_assoc,← r,mul_assoc,ih]
    ring

end Branching.Program.Paper.ClockProof.Fixed
end
