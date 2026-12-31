import ComplementaryLabels
import DeterministicCover
import ErrorThreshold
import NineRowCutoff
import SubcubeEntropy

/-! Short witnesses and state prediction in Boolean branching programs. -/

noncomputable section
namespace Branching.Program.ColumnSampling
open Finset
open scoped Classical

variable {I X : Type} (s : Finset I) (Z : Finset X) [Fintype X] (f : I → X → ℝ)

/-- Squared norm of the sum of a collection of almost orthogonal signs. -/
theorem norm_bound (diag : ∀ i ∈ s, ∀ x, f i x ^ 2 = 1)
    (off : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∑ x, f i x * f j x ≤ Fintype.card X / (128:ℝ)) :
    ∑ x, (∑ i ∈ s, f i x)^2 ≤
      (s.card + (s.card:ℝ)^2/128) * Fintype.card X := by
  have row (i) (hi : i ∈ s) :
      ∑ j ∈ s, ∑ x, f i x * f j x ≤
        Fintype.card X + s.card * (Fintype.card X / (128:ℝ)) := by
    have one (j) (hj : j ∈ s) :
        ∑ x, f i x * f j x ≤ (if j = i then (Fintype.card X : ℝ) else 0)
          + Fintype.card X / (128:ℝ) := by
      by_cases e : i = j
      · subst j
        simp only [ite_true,← _root_.sq,diag _ hi,sum_const,card_univ,nsmul_eq_mul,mul_one]
        exact le_add_of_nonneg_right (by positivity)
      rw [ite_eq_right (Ne.symm e),zero_add]
      exact off i hi j hj e
    refine (sum_le_sum one).trans_eq ?_
    rw [sum_add_distrib]
    simp [hi]
  have ident : ∑ x, (∑ i ∈ s, f i x)^2 =
      ∑ i ∈ s, ∑ j ∈ s, ∑ x, f i x * f j x := by
    simp only [_root_.sq,Finset.sum_mul,Finset.mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ ↦ by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [ident]
  apply (sum_le_sum row).trans_eq
  rw [sum_const,nsmul_eq_mul]
  ring

/-- A pool of density at least one sixteenth cannot correlate with many masks.
    The proof uses only an upper bound on the off-diagonal inner products. -/
theorem exceptional (pool : 0 < Z.card) (size : Fintype.card X ≤ 16 * Z.card)
    (diag : ∀ i ∈ s, ∀ x, f i x ^ 2 = 1)
    (off : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∑ x, f i x * f j x ≤ Fintype.card X / (128:ℝ))
    (bias : ∀ i ∈ s, Z.card / (2:ℝ) ≤ ∑ x ∈ Z, f i x) :
    s.card ≤ 128 := by
  let g := fun x ↦ ∑ i ∈ s, f i x
  have lo : (s.card:ℝ) * (Z.card / (2:ℝ)) ≤ ∑ x ∈ Z, g x := by
    unfold g
    rw [sum_comm]
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum bias
  have cs : (∑ x ∈ Z, g x)^2 ≤ Z.card * (∑ x ∈ Z, (g x)^2) := by
    simpa using sum_mul_sq_le_sq_mul_sq Z (fun _ ↦ (1:ℝ)) g
  have hi : ∑ x ∈ Z, g x ^ 2 ≤ (s.card + (s.card:ℝ)^2/128) * (16*Z.card) := by
    apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ Z)
      (fun x _ _ ↦ _root_.sq_nonneg (g x)))
    exact (norm_bound s f diag off).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast size) (by positivity))
  have bound := (pow_le_pow_left₀ (by positivity) lo 2).trans
    (cs.trans (mul_le_mul_of_nonneg_left hi (by positivity)))
  have h : (s.card:ℝ)^2/4 ≤ (s.card + (s.card:ℝ)^2/128) * 16 := by
    apply le_of_mul_le_mul_right _ (show 0 < (Z.card:ℝ)^2 by positivity)
    linarith only [bound]
  have m : (s.card:ℝ) ≤ 128 := by nlinarith
  exact_mod_cast m

/-- Count the masks surviving all sampled columns, and interchange the two
    sums before applying a bound on the number of favorable columns. -/
theorem survivor_sum (good : I → X → Prop) (l : ℕ) :
    ∑ B ∈ Z.powersetCard l, (s.filter (fun i ↦ ∀ x ∈ B, good i x)).card =
    ∑ i ∈ s, ((Z.filter (good i)).card).choose l := by
  simp_rw [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← card_filter, ← card_filter, ← card_powersetCard]
  congr 1
  ext B
  simp only [mem_filter,mem_powersetCard,Finset.subset_iff]
  constructor
  · rintro ⟨⟨h,z⟩,a⟩
    exact ⟨fun x hx ↦ ⟨h hx,a x hx⟩,z⟩
  rintro ⟨h,z⟩
  exact ⟨⟨fun x hx ↦ (h hx).1,z⟩,fun x hx ↦ (h hx).2⟩


/-- Each nonexceptional row mask survives a sample of l columns with
    probability at most (3/4)^l. The inequality is in integer counts. -/
theorem sampling (good : I → X → Prop) {l : ℕ}
    (pool : 0 < Z.card) (size : Fintype.card X ≤ 16 * Z.card)
    (sign : ∀ i ∈ s, ∀ x, f i x = if good i x then 1 else -1)
    (off : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∑ x, f i x * f j x ≤ Fintype.card X / (128:ℝ)) :
    4^l * (∑ B ∈ Z.powersetCard l, (s.filter (fun i ↦ ∀ x ∈ B, good i x)).card) ≤
      (4^l * 128 + s.card * 3^l) * Z.card.choose l := by
  let a := fun i ↦ (Z.filter (good i)).card
  let E := s.filter (fun i ↦ 3*Z.card < 4*a i)
  have sub : E ⊆ s := filter_subset _ _
  have small : E.card ≤ 128 := by
    refine exceptional E Z f pool size ?_ (fun i hi j hj ↦ off i (sub hi) j (sub hj)) ?_
    · intro i hi x
      rw [sign i (sub hi) x]
      split <;> norm_num
    intro i hi
    have e : ∑ x ∈ Z, f i x = 2 * (a i : ℝ) - Z.card := by
      have h (x : X) : f i x = (if good i x then (2:ℝ) else 0) - 1 := by
        rw [sign i (sub hi) x]
        split <;> norm_num
      simp only [h,sum_sub_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      unfold a
      ring
    rw [e]
    have u : 3*(Z.card:ℝ) < 4*(a i:ℝ) := by
      exact_mod_cast (mem_filter.mp hi).2
    linarith
  rw [survivor_sum s Z good,Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ s, ((if i ∈ E then 4^l else 0) + 3^l) * Z.card.choose l := by
      apply sum_le_sum
      intro i hi
      have az : a i ≤ Z.card := card_filter_le _ _
      by_cases h : i ∈ E
      · rw [ite_eq_left h]
        exact Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.choose_le_choose _ az)
      rw [ite_eq_right h,zero_add]
      exact OrderedSlots.choose_ratio az (le_of_not_gt fun t ↦ h (mem_filter.mpr ⟨hi,t⟩)) _
    _ ≤ _ := by
      rw [← Finset.sum_mul,sum_add_distrib,← sum_filter,Finset.filter_mem_eq_inter,
        inter_eq_right.mpr sub,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_comm E.card]
      exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ small) _)

/-- At the column and row counts in the four-input estimate, the expected
    fraction of masks in the left kernel is at most 2^(-32 J). -/
theorem kernel_bound (good : I → X → Prop) {J : ℕ} (jp : 2 ≤ J)
    (rows : s.card = 2^(64*J)) (pool : 0 < Z.card) (size : Fintype.card X ≤ 16 * Z.card)
    (sign : ∀ i ∈ s, ∀ x, f i x = if good i x then 1 else -1)
    (off : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∑ x, f i x * f j x ≤ Fintype.card X / (128:ℝ)) :
    2^(32*J) * (∑ B ∈ Z.powersetCard (2048*J),
      (s.filter (fun i ↦ ∀ x ∈ B, good i x)).card) ≤ s.card * Z.card.choose (2048*J) := by
  have a := sampling s Z f good (l:=2048*J) pool size sign off
  let l := 2048*J
  have p : 2^(1+32*J) * 3^l ≤ 4^l := by
    calc
      _ ≤ 2^(512*J) * 3^l := Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (by decide) (by omega))
      _ = (2*3^4)^(512*J) := by rw [mul_pow,←pow_mul,show 4*(512*J)=l by unfold l; ring]
      _ ≤ (4^4)^(512*J) := Nat.pow_le_pow_left (by decide) _
      _ = 4^l := by rw [← pow_mul,show 4*(512*J)=l by unfold l; ring]
  have b : 2^(1+32*J)*128 ≤ s.card := by
    rw [rows,show (128:ℕ) = 2^7 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have c : 2^(32*J) * (4^l * 128 + s.card * 3^l) ≤ 4^l * s.card := by
    rw [pow_add,pow_one] at b p
    linarith only [Nat.mul_le_mul_left (4^l) b,Nat.mul_le_mul_left s.card p]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4^l by positivity)
  rw [mul_left_comm,← mul_assoc (4^l) s.card]
  exact (Nat.mul_le_mul_left _ a).trans
    (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ c)

end Branching.Program.ColumnSampling
end

noncomputable section
namespace Branching.Program.Selectors
open Branching.TraceBias Branching.TraceBias.Cube Branching.Program.Finite
open Family Family.Canonical Readout Witness
open scoped Classical
set_option exponentiation.threshold 700

/-- A one-state computation with no queries tests the bias of the entire cube. -/
theorem cube_balance {N : ℕ} (hn : 2^600 ≤ N) (b : Bool) :
    |2*((fiber N b).card:ℝ)/2^N-1| ≤ 10/(2:ℝ)^(N/2^600) := by
  let B := N/2^600
  have hb : 0 < B := by unfold B; omega
  have lo : 2^600 ≤ N/B := (Nat.le_div_iff_mul_le hb).mpr (Nat.mul_div_le N _)
  have hi : N/B < 2^(600+1) := by
    rw [Nat.div_lt_iff_lt_mul hb,pow_succ]
    unfold B
    omega
  have e : (N/B).log2 = 600 := (Nat.log2_eq_iff (by omega)).mpr ⟨lo,hi⟩
  let D : Machine (Fin N) Unit := ⟨(),fun _ ↦ none,fun _ ↦ true⟩
  have h : stateBias D (quartic N) 0 Finset.univ.toList ≤ 10*((2:ℚ)^B)⁻¹ := by
    apply le_of_not_gt
    intro v
    have u := MainTheorems.finite_bias (S:=0) (by omega : 0 < N) hb D (by simp) v
    simp only [zero_add,e,show Nat.log2 600 = 9 by decide] at u
    omega
  have one (c : Bool) : ((fiber N c).card:ℝ) - (fiber N (!c)).card ≤
      (2:ℝ)^N * (10 / 2^B) := by
    have a := (gap_le D (fun _ ↦ True) c 0).trans (mul_le_mul_of_nonneg_left h (by positivity))
    have q := (Rat.cast_le (K:=ℝ)).mpr a
    push_cast at q
    have m (t : Bool) : t ≠ c ↔ t = !c := by cases c <;> cases t <;> decide
    simpa only [selected,true_and,m,fiber,div_eq_mul_inv] using q
  have part : ((fiber N b).card:ℝ) + (fiber N (!b)).card = 2^(N:ℕ) := by
    let W := (Finset.univ : Finset (Bits (Fin N)))
    have u : (W.filter (fun x ↦ quartic N x = b)).card +
        (W.filter (fun x ↦ ¬ quartic N x = b)).card = W.card :=
      Finset.card_filter_add_card_filter_not (fun x ↦ quartic N x = b)
    have m (t : Bool) : ¬ t = b ↔ t = !b := by cases b <;> cases t <;> decide
    have a : (fiber N b).card + (fiber N (!b)).card = 2^N := by
      have v : (W.filter (fun x ↦ ¬ quartic N x = b)) = fiber N (!b) := by
        ext x
        simp only [fiber,events,W,Finset.mem_filter,m]
      rw [v] at u
      rw [show fiber N b = W.filter (fun x ↦ quartic N x = b) by
        ext x; simp only [fiber,events,W,Finset.mem_filter],u]
      simp [W,Bits]
    exact_mod_cast a
  have a := one (!b)
  rw [Bool.not_not] at a
  rw [div_sub_one (by positivity),abs_div,abs_of_pos (by positivity : (0:ℝ)<2^N),
    div_le_iff₀ (by positivity)]
  change |2*((fiber N b).card:ℝ) - 2^N| ≤ 10/(2:ℝ)^B * 2^N
  exact abs_le.mpr ⟨by linarith,by linarith [one b]⟩

end Branching.Program.Selectors
end

noncomputable section
namespace Branching.Program.SparseRows
open TraceBias Witness Witness.Graph Fast Family Family.Canonical Finset
open scoped Classical
set_option exponentiation.threshold 700

/-- The exact joint count after division by the target density.
    The error is uniform over the radius and both output bits. -/
theorem expansion {N : ℕ} {Q : Type} (G : Graph (Fin N) Q) (hn : 5 * 2^600 ≤ N)
    (b : Bool) (r : ℕ) (time : ∀ x T, G.Short T x ↔
      quartic N x = b ∧ N/5 + weightY x * (N-N/5) ≤ T) :
    |(2:ℝ)^(N/5) * (Time.quick G b (N/5+r*(N-N/5))).card / (fiber N b).card -
      ∑ A ∈ supports N r, (1 + imbalance b A)| ≤
      40*(supports N r).card / 2^(N/2^600) := by
  let S := supports N r
  let m := ∑ A ∈ S, (1 + imbalance b A)
  let h := ((Time.quick G b (N/5+r*(N-N/5))).card:ℝ)
  have eq : 2*h / 2^(N-N/5) = m := by
    have v := early_count G (by omega) b r time
    rw [← Nat.cast_sum,← supports_card] at v
    simpa only [m,S,h,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] using v
  have mp : 0 ≤ m := eq ▸ (by positivity : 0 ≤ 2*h / 2^(N-N/5))
  have bound : m ≤ S.card*2 := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro A ha
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp ha
    have card := layer_card A (mem_powersetCard.mp hi).1
    have u := card_filter_le (layer N A) (fun x ↦ quartic N x = b)
    rw [card] at u
    unfold imbalance
    rw [add_sub_cancel]
    rw [div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast u) (by positivity)
  have half : 10/(2:ℝ)^(N/2^600) ≤ 1/2 := by
    have h₀ := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show 5 ≤ N/2^600 by omega)
    rw [div_le_iff₀ (by positivity)]
    linarith
  have c := normalized mp (Selectors.cube_balance (by omega) b) half
    (show |2*h / 2^(N-N/5)-m| ≤ 0 by rw [eq,sub_self,abs_zero])
  have id : (2:ℝ)^(N/5)*h/(fiber N b).card =
      (2*h/2^(N-N/5))/(1+(2*((fiber N b).card:ℝ)/2^N-1)) := by
    rw [show 1+(2*((fiber N b).card:ℝ)/2^N-1)=2*((fiber N b).card:ℝ)/2^N by ring,
      div_div_eq_mul_div,div_mul_eq_mul_div]
    rw [show (2:ℝ)^N = 2^(N-N/5)*2^(N/5) by rw [←pow_add,Nat.sub_add_cancel (by omega)]]
    field_simp
  rw [id]
  refine c.trans ?_
  calc
    _ ≤ 2*(0+S.card*2*(10/(2:ℝ)^(N/2^600))) := by gcongr
    _ = _ := by unfold S; ring

/-- On a product of two uniform vectors, a nontrivial sign cancels
    by translation unless its first argument vanishes. -/
theorem product_sign {I : Type} [Fintype I] [Zero I] (f : I → I → ℝ)
    (unit : ∀ z, f 0 z = 1)
    (opp : ∀ i, i ≠ 0 → ∃ e : I ≃ I, ∀ z, f i (e z) = - f i z) :
    (∑ i, ∑ z, f i z) = Fintype.card I := by
  have cancel (i : I) (hi : i ≠ 0) : (∑ z, f i z) = 0 := by
    obtain ⟨e,flip⟩ := opp i hi
    have h := e.sum_comp (f i)
    simp only [flip, sum_neg_distrib] at h
    linarith
  rw [sum_eq_single 0 (fun i _ ne ↦ cancel i ne) (by simp)]
  simp [unit]

end Branching.Program.SparseRows
end
