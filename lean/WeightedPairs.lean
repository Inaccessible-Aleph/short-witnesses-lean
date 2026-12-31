import SlopeRestoration
import SlopeClasses

/-! Weighted ordered restorations per wrong input. -/
noncomputable section
namespace Branching.Program.Encoded.Sylvester
open Finset Coding TraceBias Witness Reconstruction HarmonicBound HarmonicBound.Separation Real
open scoped Classical
set_option maxHeartbeats 2100000
variable {n q : ℕ} [Fact q.Prime]

private theorem spectral (d : ℕ) (hn : n = 2^d) (two : (2:ZMod q) ≠ 0)
    (P : Finset (Fin n → ZMod q)) (good : ∀ x ∈ P, quad (sylvester q n) x = 0)
    (y : Fin n → ZMod q) (hy : quad (sylvester q n) y ≠ 0) :
    let A := sylvester q n
    chargesAt A P y ≤ (volume (HarmonicBound.slope A y) ((2*quad A y)^2) +
      n*√(n:ℝ))/2 := by
  intro A
  let g := HarmonicBound.slope A y
  let : DecidableEq (ZMod q) := fun a b ↦ Classical.propDecidable (a = b)
  refine le_trans (b:=((∑ j, ((univ.filter fun i ↦ g i ≠ 0 ∧
    (g i)^2 = (2*quad A y/g j)^2).card:ℝ)) + n*√(n:ℝ))/2) ?_ ?_
  · unfold chargesAt
    apply le_trans _ (compatibleBound d hn two (HarmonicBound.slope A y)
      (fun j ↦ 2 * quad A y / HarmonicBound.slope A y j))
    refine sum_le_sum fun i _ ↦ ?_
    let : DecidableEq (Fin n) := fun a b ↦ Classical.propDecidable (a = b)
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (erase_subset i univ)
      (fun _ _ _ ↦ by split <;> norm_num))
    apply sum_le_sum
    intro j hj
    split
    · rename_i h
      have hit := restoration hy i j (mem_erase.mp hj).1.symm {i,j}
        (by intro k; simp) (good _ h)
      dsimp only at hit
      split
      · exact le_rfl
      · contradiction
    · split <;> norm_num
  · apply div_le_div_of_nonneg_right _ (by norm_num)
    apply add_le_add_left
    apply sum_le_sum
    intro j _
    apply Nat.cast_le.mpr
    apply card_le_card
    intro i hi
    obtain ⟨_,hi,h⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_univ _,compatibleSquare hi h⟩

private theorem onComplement (A : Fin n → Fin n → ZMod q)
    (P : Finset (Fin n → ZMod q)) (y : Fin n → ZMod q) (C : Finset (Fin n))
    (h : ∀ i j, i ≠ j → HarmonicBound.restore A y {i,j} ∈ P → i ∈ Cᶜ ∧ j ∈ Cᶜ) :
    chargesAt A P y ≤ ((n:ℝ)-C.card)^2 := by
  let v (i : Fin n) := if i ∈ Cᶜ then (1:ℝ) else 0
  have pos (i) : 0 ≤ v i := by unfold v; split <;> norm_num
  have sum : ∑ i, v i = (n:ℝ)-C.card := by
    unfold v
    rw [sum_boole,filter_mem_eq_inter,univ_inter,card_compl,Fintype.card_fin,
      Nat.cast_sub (by simpa using card_le_univ C)]
  rw [← sum,pow_two,sum_mul]
  refine sum_le_sum fun i _ ↦ ?_
  rw [mul_sum]
  let pair (j : Fin n) : Finset (Fin n) := {i,j}
  let : DecidableEq (Fin n) := fun a b ↦ Classical.propDecidable (a = b)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (erase_subset i univ)
    (fun j _ _ ↦ mul_nonneg (pos _) (pos j)))
  apply sum_le_sum
  intro j hj
  split
  · rename_i e
    have pass := h i j (mem_erase.mp hj).1.symm
    have pairEq : ({i,j} : Finset (Fin n)) =
        pair j := by ext; simp [pair]
    change HarmonicBound.restore A y (pair j) ∈ P → _ at pass
    rw [← pairEq] at pass
    obtain ⟨a,b⟩ := pass e
    simp only [v,ite_eq_left a,ite_eq_left b,mul_one,le_refl]
  · exact mul_nonneg (pos _) (pos _)

theorem weightedAt (d : ℕ) (hn : n = 2^d) (start : 2 ≤ n) (p : n < q)
    (P : Finset (Fin n → ZMod q)) (good : ∀ x ∈ P, quad (sylvester q n) x = 0)
    (y : Fin n → ZMod q) (hy : quad (sylvester q n) y ≠ 0) :
    let A := sylvester q n
    5/8*chargesAt A P y + 3/8*chargesAt A (P.filter (manyFlat A)) y ≤
      5/16*(n:ℝ)^2 + n*√(n:ℝ)/2 := by
  intro A
  let D := P.filter (manyFlat A)
  have sub : chargesAt A D y ≤ chargesAt A P y := by
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    split
    · rename_i e
      rw [ite_eq_left (filter_subset _ _ e)]
    · split <;> norm_num
  by_cases small : n ≤ 2
  · let : DecidableEq (Fin n) := fun a b ↦ Classical.propDecidable (a = b)
    have bound : chargesAt A P y ≤ ∑ i : Fin n, ∑ _ ∈ univ.erase i, (1:ℝ) := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      split <;> norm_num
    simp [show n = 2 by omega] at bound
    have t : √(2:ℝ) ≥ 1 := by norm_num
    rw [show (n:ℝ) = 2 by exact_mod_cast (show n = 2 by omega)]
    linarith only [t,sub,bound]
  have four : 4 ∣ n := by
    rcases d with _|_|d
    · simp at hn; omega
    · simp at hn; omega
    rw [hn,show d+1+1=d+2 by omega,pow_add]
    exact dvd_mul_left _ _
  have two : (2:ZMod q) ≠ 0 := by
    intro h
    have m := (CharP.cast_eq_zero_iff (ZMod q) q 2).mp (by simpa using h)
    exact (not_le_of_gt (show 2 < q by omega)) (Nat.le_of_dvd (by decide) m)
  have w : (2*quad A y)^2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero two hy)
  have spec := spectral d hn two P good y hy
  dsimp only at spec
  rcases concentration (HarmonicBound.slope A y) w with h|⟨z,hz,big,h⟩
  · linarith only [spec,h,sub]
  let : DecidableEq (ZMod q) := fun a b ↦ Classical.propDecidable (a = b)
  let C := univ.filter fun k ↦ (HarmonicBound.slope A y k)^2 = z
  have nz : z ≠ 0 := fun e ↦ w (by rw [← hz,e]; simp)
  have extra : chargesAt A D y ≤ ((n:ℝ)-C.card)^2 := by
    apply onComplement
    intro i j ne hit
    obtain ⟨a,b⟩ := mem_filter.mp hit
    exact outsideClass (by omega) four hy i j ne (good _ a) b z hz nz big
  have top : (C.card:ℝ) ≤ n := by exact_mod_cast (show C.card ≤ n by simpa using card_le_univ C)
  have lo : 3*(n:ℝ) < 4*C.card := by exact_mod_cast big
  have aux := mul_nonneg (sub_nonneg.mpr top)
    (show 0 ≤ 16*(C.card:ℝ)-6*n by linarith [Nat.cast_nonneg (α:=ℝ) n])
  linarith only [spec,h,extra,aux,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sqrt_nonneg n)]

end Branching.Program.Encoded.Sylvester
end
