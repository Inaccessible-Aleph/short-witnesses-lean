import ComplementaryLabels
import DeterministicCover
import ErrorThreshold
import NineRowCutoff
import SubcubeEntropy

/-!
# Short witnesses and state prediction in Boolean branching programs

The same finite field and input charts are used throughout. The following
guide includes the downstream results imported by `RandomWitnesses`.
* `three_return_bound` proves the common-deadline bound with a square root
  of the natural logarithm. It uses no estimate from the long appendix.
* `SuperlinearTime.midpoint_bound` and `word_predictions` concern the conditional laws at
  the halfway points of the walks. The latter fixes a large set of starts
  before the list predictor is supplied.
* `endpoint_tradeoff` and `endpoint_guards` allow groups of slots. The
  label condition is reachability of the mixed inputs within each capacity.
* `endpoint_fibres` and `joint_restriction` allow the choice of free
  positions after the pool and a subclass of starts have been identified.
* `trace_bound` supplies a character estimate for `fast_inputs`.
-/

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

/-! ## Binary coordinate blocks and the distribution of fast inputs -/

noncomputable section
namespace Branching.Program.SparseRows
open Branching.TraceBias Branching.TraceBias.Block Witness Family Family.Canonical
open Family.Formula UnitRow LinearSlice Finset
open scoped Classical
attribute [local instance] Canonical.irr Canonical.charTwo
variable {N : ℕ}

/-- The vector of reciprocal sums on a set of rows. -/
def imageOn (A : Finset (Fin N)) (s : List (Fin N)) (x : Bits (Fin N)) :
    ↥A → K N := fun i ↦ pole (table N).point i.val x s

/-- The reciprocal column indexed by one input coordinate. -/
def column (A : Finset (Fin N)) (k : Fin N) : ↥A → K N :=
  fun i ↦ Family.Formula.weight (table N).point i.val k

/-- The real sign of the trace pairing on a row support. -/
def character {A : Finset (Fin N)} (c u : ↥A → K N) : ℝ :=
  if tr (degree N) (∑ i, c i * u i) then -1 else 1

/-- Each nontrivial character sees a column of the specified block. -/
def separates (A : Finset (Fin N)) (s : List (Fin N)) : Prop :=
  ∀ c : ↥A → K N, c ≠ 0 → ∃ k ∈ s, character c (column A k) = -1

variable {A : Finset (Fin N)}

/-- Addition of evaluation vectors multiplies their signs. -/
theorem character_add (c u v : ↥A → K N) :
    character c (u+v) = character c u * character c v := by
  simp only [character,Pi.add_apply,mul_add,sum_add_distrib,tr_add (periodic N)]
  cases tr (degree N) (∑ i, c i * u i) <;>
    cases tr (degree N) (∑ i, c i * v i) <;> norm_num

/-- The trace pairing is symmetric. -/
theorem character_comm (c u : ↥A → K N) : character c u = character u c := by
  simp only [character,mul_comm]

/-- The zero character is constant. -/
theorem character_zero (c : ↥A → K N) : character 0 c = 1 := by
  simp [character,tr_zero (periodic N)]

/-- Flipping a coordinate adds precisely its column to the evaluation vector. -/
theorem image_flip (x : Bits (Fin N)) {k : Fin N} {s : List (Fin N)}
    (nd : s.Nodup) (hk : k ∈ s) :
    imageOn A s (UnitRow.flip k x) = imageOn A s x + column A k := by
  funext i
  exact change_pole _ _ _ _ nd hk

/-- A flip off the middle block preserves its prescribed support. -/
theorem layer_flip {k : Fin N} (off : k ∉ left N) (x : Bits (Fin N))
    (hx : x ∈ layer N A) : UnitRow.flip k x ∈ layer N A := by
  have e : supportY (UnitRow.flip k x) = supportY x := by
    ext j
    by_cases hj : j ∈ left N
    · have h : j ≠ k := fun a ↦ off (a ▸ hj)
      simp [supportY,UnitRow.flip,h]
    · simp [supportY,hj]
  exact mem_filter.mpr ⟨mem_univ _,e.trans (mem_filter.mp hx).2⟩

/-- Two flips of a bit cancel. -/
theorem flip_pair (k : Fin N) (x : Bits (Fin N)) :
    UnitRow.flip k (UnitRow.flip k x) = x := by
  funext j
  by_cases h : j = k <;> simp [UnitRow.flip,h]

/-- The parity of row traces is the trace of their sum on a list. -/
theorem sign_rows (l : List (Fin N)) (v : Fin N → K N) :
    parity l (fun i ↦ tr (degree N) (v i)) =
      tr (degree N) ((l.map v).sum) := by
  induction l with
  | nil => simp [parity,tr_zero (periodic N)]
  | cons i l ih => rw [parity,List.map_cons,List.sum_cons,tr_add (periodic N),ih]

/-- Evaluation on a fixed support is a single additive character. -/
theorem quartic_sign (hn : 4096 ≤ N/5) (x : Bits (Fin N)) (hx : x ∈ layer N A) :
    (if quartic N x then (-1:ℝ) else 1) =
      character (fun i ↦ (imageOn A (rows N) x i)^3) (imageOn A (right N) x) := by
  let v (i : Fin N) := pole (table N).point i x (right N) *
    (pole (table N).point i x (rows N))^3
  let g (i : Fin N) := if x i then v i else 0
  have eq : quartic N x = tr (degree N) (((left N).map g).sum) := by
    rw [linear_Y hn, ← sign_rows]
    apply same_parity
    intro k _
    cases h : x k <;> simp [h,row,hit,g,v,tr_zero (periodic N)]
  have nd := (List.nodup_append.mp (List.nodup_append.mp (ANF.blocks N)).2.1).1
  have t : ((left N).map g).sum = ∑ i : ↥A, v i.val := by
    rw [← List.sum_toFinset _ nd, ← sum_subtype A (fun i ↦ Iff.rfl) v]
    have e := (mem_filter.mp hx).2
    change supportY x = A at e
    rw [← e, supportY, sum_filter]
  rw [eq,t,character_comm]
  rfl

/-- A permutation of a finite set that reverses a real function makes its sum zero. -/
theorem cancels {I : Type} {s : Finset I} (f : I → ℝ) (e : I → I)
    (cl : ∀ x ∈ s, e x ∈ s) (inv : ∀ x ∈ s, e (e x) = x)
    (neg : ∀ x ∈ s, f (e x) = -f x) : ∑ x ∈ s, f x = 0 := by
  have h : ∑ x ∈ s, f x = ∑ x ∈ s, -f x := by
    apply sum_bij' (fun x _ ↦ e x) (fun x _ ↦ e x) cl cl inv inv
    intro x hx
    rw [neg x hx,neg_neg]
  rw [sum_neg_distrib] at h
  linarith

/-- Character orthogonality on the row space, with a witnessing translation. -/
theorem dual_sum [Fintype (K N)] (hu : separates A (rows N)) (u : ↥A → K N) :
    ∑ c : ↥A → K N, character u c =
      if u = 0 then (Fintype.card (↥A → K N) : ℝ) else 0 := by
  by_cases e : u = 0
  · simp [e,character_zero]
  rw [ite_eq_right e]
  obtain ⟨k,_,hk⟩ := hu u e
  have h := Equiv.sum_comp (Equiv.addRight (column A k)) (character u)
  change ∑ c, character u (c + column A k) = _ at h
  simp only [character_add,hk,mul_neg_one,sum_neg_distrib] at h
  linarith

/-- Orthogonality counts the zeros of the left evaluation map on a slice. -/
theorem support_zero_mass [Fintype (K N)] (hu : separates A (rows N)) :
    (Fintype.card (↥A → K N) : ℝ) *
      ∑ x ∈ layer N A, (if imageOn A (rows N) x = 0 then (1:ℝ) else 0) =
      (layer N A).card := by
  obtain ⟨nd,_,away⟩ := List.nodup_append.mp (ANF.blocks N)
  have h (c : ↥A → K N) (ne : c ≠ 0) :
      ∑ x ∈ layer N A, character (imageOn A (rows N) x) c = 0 := by
    obtain ⟨k,hk,q⟩ := hu c ne
    have off : k ∉ left N := fun h ↦ away k hk k (by simp [h]) rfl
    refine cancels _ (UnitRow.flip k) (layer_flip off) (fun x _ ↦ flip_pair k x) ?_
    intro x _
    rw [image_flip x nd hk, character_comm _ c, character_add,q, mul_neg_one,character_comm]
  rw [mul_sum]
  have a (x : Bits (Fin N)) : (Fintype.card (↥A → K N) : ℝ) *
      (if imageOn A (rows N) x = 0 then (1:ℝ) else 0) =
      ∑ c : ↥A → K N, character (imageOn A (rows N) x) c := by
    rw [dual_sum hu,mul_ite,mul_one,mul_zero]
  simp_rw [a]
  rw [sum_comm,sum_eq_single 0 (fun c _ ne ↦ h c ne) (by simp)]
  simp [character_comm _ (0 : ↥A → K N),character_zero]

/-- Translation in the right block cancels each nonzero left fibre. -/
theorem layer_sum (hn : 4096 ≤ N/5) (hz : separates A (right N)) :
    ∑ x ∈ layer N A, (if quartic N x then (-1:ℝ) else 1) =
      ∑ x ∈ layer N A, (if imageOn A (rows N) x = 0 then (1:ℝ) else 0) := by
  obtain ⟨_,dyz,away⟩ := List.nodup_append.mp (ANF.blocks N)
  obtain ⟨_,nd,sep⟩ := List.nodup_append.mp dyz
  let U := imageOn A (rows N)
  let Z := imageOn A (right N)
  let C (x : Bits (Fin N)) (i : ↥A) := (U x i)^3
  have choose_col (u : ↥A → K N) (ne : u ≠ 0) :
      ∃ k ∈ right N, character (fun i ↦ (u i)^3) (column A k) = -1 := by
    apply hz
    intro e
    apply ne
    funext i
    have w := congrFun e i
    simpa using w
  let k (x : Bits (Fin N)) := if h : U x = 0 then none
    else some (Classical.choose (choose_col (U x) h))
  let e (x : Bits (Fin N)) := (k x).elim x (fun j ↦ UnitRow.flip j x)
  have spec (x : Bits (Fin N)) (h : U x ≠ 0) :
      ∃ j ∈ right N, k x = some j ∧ character (C x) (column A j) = -1 := by
    obtain ⟨m,g⟩ := Classical.choose_spec (choose_col (U x) h)
    exact ⟨_,m,by simp [k,h],g⟩
  have idle (x : Bits (Fin N)) (h : U x = 0) : e x = x := by simp [e,k,h]
  have same (x : Bits (Fin N)) : U (e x) = U x := by
    by_cases h : U x = 0
    · rw [idle x h]
    obtain ⟨j,hj,q,_⟩ := spec x h
    have out : j ∉ rows N := fun m ↦ away j m j (by simp [hj]) rfl
    simp only [e,q,Option.elim_some]
    funext i
    exact miss out
  have inv (x : Bits (Fin N)) : e (e x) = x := by
    have eq : k (e x) = k x := by unfold k; rw [same x]
    by_cases h : U x = 0
    · rw [idle x h,idle x h]
    obtain ⟨j,_,q,_⟩ := spec x h
    change (k (e x)).elim (e x) (fun j ↦ UnitRow.flip j (e x)) = x
    rw [eq,q,Option.elim_some]
    simp only [e,q,Option.elim_some,flip_pair]
  have cl : ∀ x ∈ layer N A, e x ∈ layer N A := by
    intro x hx
    by_cases h : U x = 0
    · rwa [idle x h]
    obtain ⟨j,hj,q,_⟩ := spec x h
    simp only [e,q,Option.elim_some]
    exact layer_flip (fun m ↦ sep j m j hj rfl) x hx
  refine sub_eq_zero.mp ?_
  rw [← sum_sub_distrib]
  refine cancels _ e cl (fun x _ ↦ inv x) ?_
  · intro x hx
    rw [quartic_sign hn x hx]
    by_cases h : U x = 0
    · rw [idle x h,quartic_sign hn x hx]
      change character (C x) (Z x) - (if U x = 0 then 1 else 0) =
        -(character (C x) (Z x) - (if U x = 0 then 1 else 0))
      have q : C x = 0 := by funext i; simp [C,h]
      simp [q,character_zero,h]
    obtain ⟨j,hj,q,g⟩ := spec x h
    have hx' : e x ∈ layer N A := by
      simp only [e,q,Option.elim_some]
      exact layer_flip (fun m ↦ sep j m j hj rfl) x hx
    rw [quartic_sign hn _ hx']
    have eq : C (e x) = C x := by unfold C; rw [same x]
    have z : Z (e x) = Z x + column A j := by
      simp only [e,q,Option.elim_some]
      exact image_flip x nd hj
    change character (C (e x)) (Z (e x)) - (if U (e x) = 0 then 1 else 0) =
      -(character (C x) (Z x) - (if U x = 0 then 1 else 0))
    rw [eq,z,same,ite_eq_right h,character_add,g,mul_neg_one,sub_zero,sub_zero]

/-- The sign of the target is the only dependence on its value. -/
def orientation (b : Bool) : ℝ := if b then -1 else 1

/-- The signed excess of the target count equals the oriented phase sum. -/
theorem signed_count (b : Bool) :
    2 * (((layer N A).filter fun x ↦ quartic N x = b).card : ℝ) - (layer N A).card =
      orientation b * ∑ x ∈ layer N A, (if quartic N x then (-1:ℝ) else 1) := by
  let f (x : Bits (Fin N)) := if quartic N x = b then (1:ℝ) else 0
  have u : ∑ x ∈ layer N A, f x =
      (((layer N A).filter fun x ↦ quartic N x = b).card : ℝ) := by
    simp [f]
  have v : ∑ _x ∈ layer N A, (1:ℝ) = (layer N A).card := by simp
  rw [← u,← v,mul_sum,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl (fun x _ ↦ ?_)
  cases b <;> cases h : quartic N x <;> norm_num [orientation,f,h]

/-- Both evaluation maps together determine the exact signed bias on a slice. -/
theorem slice_bias (hn : 4096 ≤ N/5) (sub : A ⊆ (left N).toFinset)
    (hu : separates A (rows N)) (hz : separates A (right N)) (b : Bool) :
    imbalance b A = orientation b / ((2:ℝ)^degree N)^A.card := by
  let : _root_.Finite (K N) :=
    Finite.of_injective (ordered N).equivFun (ordered N).equivFun.injective
  let : Fintype (K N) := Fintype.ofFinite _
  have a := support_zero_mass hu
  have card : Fintype.card (K N) = 2^degree N := by
    rw [← Nat.card_eq_fintype_card, order_field]
  rw [Fintype.card_fun,card,Fintype.card_coe,← layer_sum hn hz] at a
  have ct := signed_count (A:=A) b
  rw [layer_card A sub] at ct a
  push_cast at ct a
  unfold imbalance
  rw [div_sub_one (by positivity),ct,div_eq_div_iff (by positivity) (by positivity),
    mul_assoc,mul_comm _ (((2:ℝ)^degree N)^A.card),a]

/-- The weighted Hamming-ball volume before normalization. -/
def volume (N r : ℕ) (b : Bool) :=
  ∑ j ∈ range (r+1), ((N/5).choose j : ℝ) *
    (1 + orientation b / ((2:ℝ)^degree N)^j)

/-- Sum the normalized slice counts by the size of their middle support. -/
theorem volume_sum (hn : 4096 ≤ N/5) (r : ℕ)
    (full : ∀ A ⊆ (left N).toFinset, A.card ≤ r →
      separates A (rows N) ∧ separates A (right N)) (b : Bool) :
    ∑ A ∈ supports N r, (1 + imbalance b A) = volume N r b := by
  have nd := (List.nodup_append.mp (List.nodup_append.mp (ANF.blocks N)).2.1).1
  unfold supports volume
  rw [sum_biUnion]
  · apply sum_congr rfl
    intro j hj
    let s := (left N).toFinset.powersetCard j
    have e : s.card = (N/5).choose j := by
      unfold s
      rw [card_powersetCard,List.toFinset_card_of_nodup nd,left_length]
    rw [← e,← nsmul_eq_mul,← sum_const]
    refine sum_congr rfl (fun A hA ↦ ?_)
    obtain ⟨p,c⟩ := mem_powersetCard.mp hA
    obtain ⟨u,z⟩ := full A p (by rw [c]; exact Nat.le_of_lt_succ (mem_range.mp hj))
    rw [slice_bias hn p u z,c]
  intro i _ j _ ne
  exact disjoint_left.mpr fun _ e f ↦
    ne ((mem_powersetCard.mp e).2.symm.trans (mem_powersetCard.mp f).2)

set_option exponentiation.threshold 2048

-- Starting the induction at 1400 absorbs the polynomial loss. Here 1206 = 2*601+4,
-- and 601 reserves half the exponent of the whole-cube bias estimate.
private theorem square_bound (j : ℕ) (hj : 1400 ≤ j) :
    (j+1)^2 * 2^1206 ≤ 2^j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j h ih =>
    have a : (j+1+1)^2 ≤ 2 * (j+1)^2 := by nlinarith
    rw [pow_succ]
    exact (Nat.mul_le_mul_right _ a).trans (by
      rw [mul_assoc,mul_comm 2]
      exact Nat.mul_le_mul_right 2 ih)

/-- The sum over the small supports does not consume the exponential margin. -/
theorem support_bound (hn : 2^1400 ≤ N) (r : ℕ) (hr : r*r ≤ N) :
    40 * (supports N r).card ≤ 2^(N/2^601) := by
  let j := N.log2
  have hj : 1400 ≤ j := (Nat.le_log2 (by omega : N ≠ 0)).mpr hn
  have lo : 2^j ≤ N := Nat.log2_self_le (by omega)
  have hi : N < 2^(j+1) := Nat.lt_log2_self
  have a : ((j+1)*(r+2)*2^601)^2 ≤ N^2 := by
    have v : (r+2)^2 ≤ 16*N := by
      have u : r ≤ N := by nlinarith
      nlinarith
    calc
      _ = (j+1)^2 * 2^1206 * (r+2)^2 / 16 := by
        rw [show (j+1)^2 * 2^1206 * (r+2)^2 = ((j+1)*(r+2)*2^601)^2 * 16 by ring]
        exact (Nat.mul_div_cancel _ (show 0 < 16 by decide)).symm
      _ ≤ N * (16*N) / 16 := Nat.div_le_div_right (Nat.mul_le_mul
        ((square_bound j hj).trans lo) v)
      _ = N^2 := by rw [show N*(16*N)=N^2*16 by ring,Nat.mul_div_cancel _ (by decide)]
  have z : (j+1)*(r+2) ≤ N/2^601 :=
    (Nat.le_div_iff_mul_le (by decide)).mpr (by nlinarith)
  have u : r+1 ≤ N := by
    by_cases h : r ≤ 1
    · omega
    nlinarith
  have card : (supports N r).card ≤ (r+1) * N^r := by
    rw [supports_card]
    calc
      _ ≤ ∑ _i ∈ range (r+1), N^r := by
        refine sum_le_sum (fun i hi ↦ ?_)
        exact (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left (by omega) i).trans
          (Nat.pow_le_pow_right (by omega) (by simpa using hi)))
      _ = _ := by simp
  calc
    _ ≤ N * (N * N^r) := Nat.mul_le_mul (by omega)
      (card.trans (Nat.mul_le_mul_right _ u))
    _ = N^(r+2) := by ring
    _ ≤ (2^(j+1))^(r+2) := Nat.pow_le_pow_left hi.le _
    _ = 2^((j+1)*(r+2)) := (pow_mul _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) z

/-- A simultaneous finite error estimate, charging only the deadline of the evaluator. -/
theorem volume_error {Q : Type} (G : Graph (Fin N) Q) (b : Bool) (hn : 2^1400 ≤ N)
    (time : ∀ x T, G.Short T x ↔ quartic N x = b ∧ N/5 + weightY x * (N-N/5) ≤ T)
    (r : ℕ) (hr : r*r ≤ N) (full : ∀ A ⊆ (left N).toFinset, A.card ≤ r →
      separates A (rows N) ∧ separates A (right N)) :
    |(2:ℝ)^(N/5) * (Time.quick G b (N/5+r*(N-N/5))).card / (fiber N b).card -
      volume N r b| ≤ 1/2^(N/2^601) := by
  rw [← volume_sum (by omega) r full b]
  apply (expansion G (by omega) b r time).trans
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have s : (40:ℝ) * (supports N r).card ≤ 2^(N/2^601) := by
    exact_mod_cast support_bound hn r hr
  refine (mul_le_mul_of_nonneg_right s (by positivity)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- The additive character of frequency l on the binary field. -/
def wave (l x : K N) : ℝ := if tr (degree N) (l * x) then -1 else 1

/-- Each scalar trace sign sends addition to multiplication. -/
theorem wave_add (l x y : K N) : wave l (x+y) = wave l x * wave l y := by
  simp only [wave,mul_add,tr_add (periodic N)]
  cases tr (degree N) (l*x) <;> cases tr (degree N) (l*y) <;> norm_num

/-- Completeness of the scalar trace characters, from a single nontrivial value. -/
theorem wave_complete [Fintype (K N)] (ne : ∃ a : K N, tr (degree N) a = true)
    (f : K N → ℝ) (one : f 0 = 1) (add : ∀ x y, f (x+y) = f x * f y) :
    ∃ l, f = wave l := by
  have orth (x : K N) (nx : x ≠ 0) : (∑ l : K N, wave l x) = 0 := by
    obtain ⟨a,ha⟩ := ne
    have u := Equiv.sum_comp (Equiv.addRight (a/x)) (fun l ↦ wave l x)
    change ∑ l : K N, wave (l+a/x) x = _ at u
    simp only [wave,add_mul,div_mul_cancel₀ _ nx,tr_add (periodic N),ha] at u
    have g (l : K N) :
        (if (tr (degree N) (l*x) ^^ true) then (-1:ℝ) else 1) = -wave l x := by
      unfold wave
      cases tr (degree N) (l*x) <;> norm_num
    simp only [g,sum_neg_distrib] at u
    unfold wave at *
    linarith
  have ex : ∃ l : K N, (∑ x, f x * wave l x) ≠ 0 := by
    by_contra! bad
    have h : ∑ x : K N, ∑ l, f x * wave l x = 0 := by
      rw [sum_comm]
      simp [bad]
    rw [sum_eq_single 0 (fun x _ hx ↦ by rw [← mul_sum,orth x hx,mul_zero]) (by simp)] at h
    simp [one,wave,tr_zero (periodic N),Fintype.card_ne_zero] at h
  obtain ⟨l,hl⟩ := ex
  refine ⟨l,?_⟩
  funext y
  have h := Equiv.sum_comp (Equiv.addRight y) (fun x ↦ f x * wave l x)
  change ∑ x : K N, f (x+y) * wave l (x+y) = _ at h
  have g (x : K N) : f (x+y) * wave l (x+y) = f x * wave l x * (f y * wave l y) := by
    rw [add,wave_add]; ring
  simp only [g,← sum_mul] at h
  have e : f y * wave l y = 1 := mul_left_cancel₀ hl (h.trans (mul_one _).symm)
  unfold wave at *
  cases hy : tr (degree N) (l*y) <;> simp [hy] at e ⊢ <;> linarith

/-- Conditioning on any set of binary digits preserves an unnormalized Fourier bound. -/
theorem restrict_sum [Fintype (K N)] (ne : ∃ a : K N, tr (degree N) a = true)
    (f : K N → ℝ) (b : ℝ) (bound : ∀ l, |∑ x, f x * wave l x| ≤ b)
    (z : K N) (s : Finset (Fin (degree N))) :
    |∑ x : K N, if ∀ j ∈ s, (ordered N).equivFun x j = (ordered N).equivFun z j
          then f x else 0| ≤ b := by
  let coord := (ordered N).equivFun
  have aux (u : Finset (Fin (degree N))) (g : K N → ℝ) (h0 : g 0 = 1)
      (ha : ∀ x y, g (x+y) = g x * g y) :
      |∑ x : K N, if ∀ j ∈ u, coord x j = coord z j then f x * g x else 0| ≤ b := by
    induction u using Finset.induction_on generalizing g with
    | empty =>
      obtain ⟨l,rfl⟩ := wave_complete ne g h0 ha
      simpa using bound l
    | @insert i u _ ih =>
      let sign := fun x : K N ↦ if coord x i = 0 then (1:ℝ) else -1
      have sg (x y : K N) : sign (x+y) = sign x * sign y := by
        unfold sign
        rw [map_add,Pi.add_apply]
        generalize coord x i = a
        generalize coord y i = a'
        have two : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
        rcases two a with rfl|rfl <;> rcases two a' with rfl|rfl <;>
          norm_num
        decide
      let p (x : K N) := ∀ j ∈ u, coord x j = coord z j
      have a := abs_le.mp (ih g h0 ha)
      have c := abs_le.mp (ih (fun x ↦ g x * sign x)
        (by simp [h0,sign]) (by intros; rw [ha,sg]; ring))
      have e (x : K N) : 2 * (if ∀ j ∈ insert i u, coord x j = coord z j
             then f x * g x else 0) =
          (if p x then f x * g x else 0) +
          sign z * (if p x then f x * (g x * sign x) else 0) := by
        simp only [forall_mem_insert,← show p x ↔ ∀ j ∈ u, coord x j = coord z j from Iff.rfl]
        by_cases h : p x
        · simp only [h,and_true,ite_true,sign]
          generalize coord x i = a
          generalize coord z i = a'
          have two : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
          rcases two a with rfl|rfl <;> rcases two a' with rfl|rfl <;> norm_num <;> ring
        · simp [h]
      have eq := sum_congr (Eq.refl (univ : Finset (K N))) (fun x _ ↦ e x)
      rw [← mul_sum,sum_add_distrib,← mul_sum] at eq
      change 2 * _ = (∑ x : K N, if ∀ j ∈ u, coord x j = coord z j then f x * g x else 0)
        + sign z * (∑ x : K N, if ∀ j ∈ u, coord x j = coord z j
                        then f x * (g x * sign x) else 0) at eq
      apply abs_le.mpr
      have hs : sign z = 1 ∨ sign z = -1 := by unfold sign; split <;> simp
      rcases hs with h | h <;> rw [h] at eq <;> constructor <;> linarith
  have hs := aux s (fun _ ↦ 1) rfl (by simp)
  simp only [mul_one] at hs
  exact hs

/-- The field points as an enumeration by binary vectors. -/
def enumerateField (N : ℕ) (k : Fin (2^degree N)) : K N :=
  (ordered N).equivFun.symm (digits (degree N) k)

/-- Binary enumeration visits every field point exactly once. -/
theorem full_list (N : ℕ) : Function.Bijective (enumerateField N) := by
  have hi : Function.Injective (enumerateField N) :=
    (ordered N).equivFun.symm.injective.comp (digits_injective le_rfl)
  let : _root_.Finite (K N) :=
    Finite.of_injective (ordered N).equivFun (ordered N).equivFun.injective
  let : Fintype (K N) := Fintype.ofFinite _
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  rw [Fintype.card_fin,←Nat.card_eq_fintype_card,order_field]
  exact ⟨hi,rfl⟩

/-- Fixing the high digits selects a single aligned interval. -/
theorem aligned {j : ℕ} (a b : Fin (2^degree N)) :
    (∀ k : Fin (degree N), j ≤ k.val →
      (ordered N).equivFun (enumerateField N a) k =
      (ordered N).equivFun (enumerateField N b) k) ↔
      a.val/2^j = b.val/2^j := by
  simp only [enumerateField,LinearEquiv.apply_symm_apply]
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_div_two_pow,Nat.testBit_div_two_pow]
    by_cases g : i+j < degree N
    · have e := h ⟨i+j,g⟩ (by simp)
      simp only [digits] at e
      cases t : a.val.testBit (i+j) <;> cases u : b.val.testBit (i+j) <;> simp_all
    · have k := Nat.pow_le_pow_right (n:=2) (by decide) (Nat.le_of_not_lt g)
      rw [Nat.testBit_lt_two_pow (a.isLt.trans_le k),Nat.testBit_lt_two_pow (b.isLt.trans_le k)]
  · intro h k hk
    have v := congrArg (fun t : ℕ ↦ t.testBit (k.val-j)) h
    simp only [Nat.testBit_div_two_pow,Nat.sub_add_cancel hk] at v
    simp [digits,v]

/-- Each outside block contains a consecutive interval of length N/5 rounded down. -/
theorem contains_interval (N : ℕ) (s : List (Fin N)) (hs : s = rows N ∨ s = right N) :
    ∃ a, a+N/5 ≤ N ∧ ∀ k : Fin N, a ≤ k.val → k.val < a+N/5 → k ∈ s := by
  rcases hs with rfl | rfl
  · refine ⟨0,by omega,fun k _ h ↦ ?_⟩
    rw [rows,List.mem_take_iff_getElem]
    refine ⟨k.val, by simp; omega,?_⟩
    simp
  · refine ⟨N-N/5,by omega,fun k h _ ↦ ?_⟩
    unfold right rest
    rw [List.drop_drop,List.mem_drop_iff_getElem]
    refine ⟨k.val-(N-2*(N/5)+N/5),by simp; omega,?_⟩
    rw [List.getElem_finRange]
    apply Fin.ext
    simp only [Fin.val_cast]
    omega

/-- A binary interval with six prescribed high bits fits twice in an outside block. -/
theorem block_width (hn : 128 ≤ N) :
    ∃ j, 2^degree N = 64 * 2^j ∧ 2*2^j ≤ N/5 := by
  have b : 6 ≤ degree N := by
    by_contra! q
    have := Nat.pow_le_pow_right (n:=2) (by decide) (show degree N ≤ 5 by omega)
    have := needed N
    omega
  have h : 2^degree N = 64 * 2^(degree N-6) := by
    rw [show 64 = 2^6 by decide,←pow_add,Nat.add_sub_of_le b]
  have v := Nat.log2_self_le (show N-1 ≠ 0 by omega)
  have a : 2^degree N ≤ 2*N := by rw [degree,pow_succ]; omega
  exact ⟨_,h,by omega⟩

/-- The complete character sum, including every linear twist, on the actual field. -/
def simplePoles {A : Finset (Fin N)} (c : ↥A → K N) (x : K N) :=
  character c (fun i ↦ 1 / ((table N).point i.val + x))

/-- Complete sums over at most r nonzero residues, with all linear twists. -/
def twistBound (N r : ℕ) : Prop := ∀ [Fintype (K N)],
  ∀ A ⊆ (left N).toFinset, A.card ≤ r → ∀ (c : ↥A → K N), c ≠ 0 →
  ∀ l : K N, |∑ x, simplePoles c x * wave l x| ≤ ((2:ℝ)^degree N)/128

/-- A character trivial on a pool would have excessive bias on an aligned block. -/
theorem block_separates {r : ℕ} (hn : 128 ≤ N) (ht : twistBound N r)
    (A : Finset (Fin N)) (sub : A ⊆ (left N).toFinset) (hr : A.card ≤ r)
    (s : List (Fin N)) (hs : s = rows N ∨ s = right N) : separates A s := by
  let : _root_.Finite (K N) :=
    Finite.of_injective (ordered N).equivFun (ordered N).equivFun.injective
  let : Fintype (K N) := Fintype.ofFinite _
  intro c nc
  have h := ht A sub hr c nc
  have nz : ∃ a : K N, tr (degree N) a = true := by
    by_contra! bad
    have bad' (a : K N) : tr (degree N) a = false := by simpa using bad a
    have k := h 0
    simp only [simplePoles,wave,character,bad',Bool.false_eq_true,ite_false,one_mul] at k
    rw [sum_const,card_univ,← Nat.card_eq_fintype_card,order_field] at k
    simp at k
    linarith [show 0 < (2:ℝ)^degree N by positivity]
  obtain ⟨a,ha,mem⟩ := contains_interval N s hs
  obtain ⟨j,hq,hw⟩ := block_width hn
  let w := 2^j
  let b := a / w + 1
  have wp : 0 < w := by unfold w; positivity
  have lo : a ≤ b*w := by
    dsimp [b]
    rw [Nat.add_mul,one_mul,mul_comm]
    have := Nat.div_add_mod a w
    have := Nat.mod_lt a wp
    omega
  have hi : b*w + w ≤ a + N/5 := by
    dsimp [b]
    rw [Nat.add_mul,one_mul]
    have := Nat.div_mul_le_self a w
    change 2*w ≤ _ at hw
    omega
  have cap := needed N
  let start : Fin (2^degree N) := ⟨b*w,by omega⟩
  let z := enumerateField N start
  let top := (univ : Finset (Fin (degree N))).filter fun i ↦ j ≤ i.val
  let block := (univ : Finset (K N)).filter fun x ↦
    ∀ i ∈ top, (ordered N).equivFun x i = (ordered N).equivFun z i
  have inblock (i : Fin (2^degree N)) : enumerateField N i ∈ block ↔ i.val/w = b := by
    simp only [block,top,z,mem_filter,mem_univ,true_and,aligned (j:=j)]
    change (i.val/w = b*w/w) ↔ _
    rw [Nat.mul_div_cancel _ wp]
  have lower : w ≤ block.card := by
    let idc (i : Fin w) : Fin (2^degree N) := ⟨b*w+i.val,by omega⟩
    let embed := enumerateField N ∘ idc
    have inj : Function.Injective embed := by
      intro x y eq
      have v := (full_list N).injective eq
      have e : b*w+x.val = b*w+y.val := congrArg Fin.val v
      exact Fin.ext (by omega)
    have sm : univ.image embed ⊆ block := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      apply (inblock (idc i)).mpr
      change (b*w+i.val)/w = _
      rw [mul_comm b w,Nat.mul_add_div wp,Nat.div_eq_of_lt i.isLt,Nat.add_zero]
    have v := card_le_card sm
    rwa [card_image_of_injective _ inj,card_univ,Fintype.card_fin] at v
  by_contra! bad
  have correct (x) (hx : x ∈ block) : simplePoles c x = 1 := by
    obtain ⟨i,rfl⟩ := (full_list N).surjective x
    have e := (inblock i).mp hx
    have v := Nat.div_add_mod i.val w
    have u := Nat.mod_lt i.val wp
    rw [e,mul_comm w b] at v
    let k : Fin N := ⟨i.val,by omega⟩
    have mk := mem k (show a ≤ i.val by omega) (show i.val < _ by omega)
    have t := bad k mk
    change character c (column A k) = 1
    unfold character at t ⊢
    split <;> rename_i e'
    · exact (t (ite_eq_left e')).elim
    · rfl
  have hres := restrict_sum nz _ _ h z top
  rw [← sum_filter] at hres
  change |∑ x ∈ block, simplePoles c x| ≤ _ at hres
  rw [sum_congr rfl correct,sum_const,nsmul_eq_mul,mul_one,abs_of_nonneg (by positivity)] at hres
  have cq : (2:ℝ)^degree N = 64 * w := by exact_mod_cast hq
  have le : (w:ℝ) ≤ block.card := by exact_mod_cast lower
  linarith [show 0 < (w:ℝ) by exact_mod_cast wp]

/-- The field radius used in the estimate is within the range for counting supports. -/
theorem radius_bound (hn : 128 ≤ N) {r : ℕ} (hr : (4096*r)^2 ≤ 2^degree N) :
    r*r ≤ N := by
  have v := Nat.log2_self_le (show N-1 ≠ 0 by omega)
  have a : 2^degree N ≤ 2*N := by rw [degree,pow_succ]; omega
  nlinarith

/-- One graph for all admissible radii. The factor 4096 in the graph size counts
states, independently of the radius cutoff. The only field estimate needed is the
complete sum, with no assumption on the rank of restricted evaluations. -/
theorem sparse_distribution (hn : 2^1400 ≤ N) (b : Bool)
    (ht : ∀ r, (4096*r)^2 ≤ 2^degree N → twistBound N r) :
    ∃ (Q : Type) (_inst : Fintype Q) (G : Graph (Fin N) Q) (ρ : Q → ℕ),
      (∀ a l d, G.edge a l d → ρ d < ρ a) ∧ Fintype.card Q ≤ 4096*N^4 ∧
      (∀ (x : Bits (Fin N)) a d e l r, G.edge a l d → G.edge a r e →
        (∀ u ∈ l, x u.1 = u.2) → (∀ u ∈ r, x u.1 = u.2) → l = r ∧ d = e) ∧
      (∀ x, G.Accepts x ↔ quartic N x = b) ∧
      (∀ x T, G.Short T x ↔ quartic N x = b ∧ N/5 + weightY x * (N-N/5) ≤ T) ∧
      (fiber N b).Nonempty ∧
      ∀ r, (4096*r)^2 ≤ 2^degree N →
        |(2:ℝ)^(N/5) * (Time.quick G b (N/5+r*(N-N/5))).card / (fiber N b).card -
          volume N r b| ≤ 1/2^(N/2^601) := by
  obtain ⟨Q,d,G,ρ,e,hq,det,acc,cut,pos,_⟩ :=
    sparse_evaluator (N:=N) (by omega) b
  refine ⟨Q,d,G,ρ,e,hq,det,acc,cut,pos,?_⟩
  intro r hr
  refine volume_error G b hn cut r (radius_bound (by omega) hr) ?_
  intro A sub hA
  have t := block_separates (by omega : 128 ≤ N) (ht r hr) A sub hA
  exact ⟨t _ (Or.inl rfl),t _ (Or.inr rfl)⟩

end Branching.Program.SparseRows
end

/-! ## Three returns at the same deadline -/

namespace Branching.Program.Witness.Graph
open TraceBias
variable {I Q : Type} {G : Graph I Q} {q : Q} {x : Bits I}

/-- Consecutive pieces with individual capacities and fixed endpoint records. -/
def timed (G : Graph I Q) (x : Bits I) : Q → List ℕ → List Q → Prop
  | q, [], ts => ts = [] ∧ q = G.sink
  | q, a::l, t::ts => (∃ v, G.Piece a q t v ∧ Fits x v) ∧ timed G x t l ts
  | _, _::_, [] => False

/-- Cut a matching walk at the prescribed test counts, including empty slots. -/
theorem segment_by_capacity {v : Word I} (walk : G.Walk q v G.sink)
    (fit : Fits x v) (l : List ℕ) (pos : l ≠ []) (cap : v.length ≤ l.sum) :
    ∃ ts, ts.length = l.length ∧ G.timed x q l ts := by
  induction l generalizing v q with
  | nil => contradiction
  | cons a l ih =>
    cases l with
    | nil =>
      exact ⟨[G.sink],rfl,⟨_,⟨walk,by simpa using cap⟩,fit⟩,rfl,rfl⟩
    | cons b l =>
      obtain ⟨t,left,right⟩ := walk.cut a
      have f := fits_append.mp (show Fits x (v.take a ++ v.drop a) by simpa using fit)
      rw [List.sum_cons] at cap
      have len : (v.drop a).length ≤ (b::l).sum := by rw [List.length_drop]; omega
      obtain ⟨ts,nt,h⟩ := ih right f.2 (by simp) len
      exact ⟨t::ts,by simp [nt],⟨_,⟨left,by simp⟩,f.1⟩,h⟩

/-- A common word for the two neighbors outside each slot color.
Slots are numbered by the remaining slot count. -/
def shared (G : Graph I Q) (z : Fin 3 → Bits I) (color : ℕ → Fin 3) :
    Q → List ℕ → List Q → Prop
  | q, [], ts => ts = [] ∧ q = G.sink
  | q, a::l, t::ts =>
      (∃ v, G.Piece a q t v ∧ ∀ i, i ≠ color l.length → Fits (z i) v) ∧
        shared G z color t l ts
  | _, _::_, [] => False

/-- Concatenate the words certified by pairs of neighbors with disjoint changes. -/
theorem shared_walk {z : Fin 3 → Bits I} {color : ℕ → Fin 3} {l : List ℕ} {ts : List Q}
    (away : ∀ i j, i ≠ j → ∀ k, x k = z i k ∨ x k = z j k)
    (agree : G.shared z color q l ts) :
    ∃ v, G.Walk q v G.sink ∧ Fits x v ∧ v.length ≤ l.sum := by
  induction l generalizing q ts with
  | nil =>
    rw [shared] at agree
    rw [agree.2]
    exact ⟨[],.empty _,by simp [Fits],by simp⟩
  | cons a l ih =>
    cases ts with
    | nil => simp [shared] at agree
    | cons t ts =>
      obtain ⟨⟨u,⟨w,le⟩,matchWord⟩,tail⟩ := agree
      obtain ⟨v,p,ok,cap⟩ := ih tail
      refine ⟨u++v,w.join p,fits_append.mpr ⟨?_,ok⟩,by rw [List.length_append,List.sum_cons]; omega⟩
      have two : ∀ c : Fin 3, ∃ i j : Fin 3, i ≠ c ∧ j ≠ c ∧ i ≠ j := by decide
      obtain ⟨i,j,hi,hj,ne⟩ := two (color l.length)
      intro bit member
      rcases away i j ne bit.1 with e|e
      · exact e.trans (matchWord i hi bit member)
      · exact e.trans (matchWord j hj bit member)

/-- The center has a witness by the original cutoff, even outside the endpoint class. -/
theorem splice_deadline {z : Fin 3 → Bits I} {color : ℕ → Fin 3} {l : List ℕ}
    {ts : List Q} {T : ℕ} (budget : l.sum = T)
    (away : ∀ i j, i ≠ j → ∀ k, x k = z i k ∨ x k = z j k)
    (agree : G.shared z color G.source l ts) : G.Short T x := by
  rw [← budget]
  exact shared_walk away agree

/-- Integer capacities can be balanced without rounding the total upwards. -/
theorem balanced_slots (T p : ℕ) (hp : 0 < p) :
    ∃ l : List ℕ, l.length = p ∧ l.sum = T ∧ ∀ a ∈ l, a ≤ (T+p-1)/p := by
  let b := T / p
  let r := T % p
  have hr : r < p := Nat.mod_lt _ hp
  have eq : r + p*b = T := Nat.mod_add_div T p
  refine ⟨List.replicate r (b+1) ++ List.replicate (p-r) b,by simp; omega,?_,?_⟩
  · simp only [List.sum_append,List.sum_replicate,smul_eq_mul]
    rw [Nat.sub_mul,Nat.mul_add,Nat.mul_one]
    have : r*b ≤ p*b := Nat.mul_le_mul_right _ hr.le
    omega
  · intro a ha
    apply (Nat.le_div_iff_mul_le hp).mpr
    rcases List.mem_append.mp ha with x|x
    · obtain ⟨u,rfl⟩ := List.mem_replicate.mp x
      rw [Nat.add_mul,Nat.one_mul,mul_comm b]
      omega
    · obtain ⟨_,rfl⟩ := List.mem_replicate.mp x
      rw [mul_comm b]
      omega
end Branching.Program.Witness.Graph

namespace Branching.ThreeReturns
variable {A B C : Type} {P : Mass A} {Q : Mass B} {R : Mass C}

/-- One application of Cauchy–Schwarz discards a bounded factor. -/
theorem remove_factor (p : IsAverage P) (f g : A → Rat) (h : ∀ a, sq (f a) ≤ 1) :
    sq (P fun a ↦ f a * g a) ≤ P (fun a ↦ sq (g a)) := by
  have u := P.cauchy f g
  exact Rat.le_trans u (by
    have v := Rat.mul_le_mul_of_nonneg_right (p.bound h) (P.nonneg fun a ↦ sq_nonneg (g a))
    simpa only [Rat.one_mul] using v)

/-- A product of bounded factors still has square at most one. -/
theorem pair_weight {a b : Rat} (h : sq a ≤ 1) (k : sq b ≤ 1) : sq (a*b) ≤ 1 := by
  rw [sq_mul]
  have u := product_mono (sq_nonneg a) (by decide : (0:Rat) ≤ 1) h k
  simpa using u

/-- Discard both one-variable factors in the two-direction box estimate. -/
theorem remove_pair (p : IsAverage P) (q : IsAverage Q) (f : A → Rat) (g : B → Rat)
    (hf : ∀ a, sq (f a) ≤ 1) (hg : ∀ b, sq (g b) ≤ 1) (k : A → B → Rat) :
    sq (sq (Mass.mixed P Q f g k)) ≤ Mass.box P Q k := by
  have u := Mass.box_cauchy p Q f g k
  have l := sq_mono (P.nonneg (fun a ↦ sq_nonneg (f a))) (p.bound hf)
  have r := sq_mono (Q.nonneg (fun b ↦ sq_nonneg (g b))) (q.bound hg)
  rw [show sq 1 = 1 from Rat.one_mul _] at l r
  have a := Rat.mul_le_mul_of_nonneg_right r (Mass.box_nonneg P Q k)
  rw [Rat.one_mul] at a
  have b := product_mono (sq_nonneg _) (Mass.box_nonneg P Q k) l a
  rw [Rat.one_mul] at b
  exact Rat.le_trans u b

/-- Three independent directions with one bounded function missing each direction.
The right side has only the eight copies of the common phase. -/
theorem cube (p : IsAverage P) (q : IsAverage Q) (r : IsAverage R)
    (f : B → C → Rat) (g : A → C → Rat) (h : A → B → Rat)
    (hf : ∀ b c, sq (f b c) ≤ 1) (hg : ∀ a c, sq (g a c) ≤ 1)
    (hh : ∀ a b, sq (h a b) ≤ 1) (k : A → B → C → Rat) :
    sq (sq (sq (Q fun b ↦ R fun c ↦ f b c *
      (P fun a ↦ h a b * g a c * k a b c)))) ≤
    (P.pair P fun a ↦ Mass.box Q R (fun b c ↦ k a.1 b c * k a.2 b c)) := by
  let inner (b : B) (c : C) (a : A) := h a b * g a c * k a b c
  let F (a : A × A) (b : B) := h a.1 b * h a.2 b
  let G (a : A × A) (c : C) := g a.1 c * g a.2 c
  let H (a : A × A) (b : B) (c : C) := k a.1 b c * k a.2 b c
  have step := remove_factor (q.pair r) (fun bc ↦ f bc.1 bc.2)
    (fun bc ↦ P (inner bc.1 bc.2)) (fun bc ↦ hf bc.1 bc.2)
  have e : (Q.pair R fun bc ↦ sq (P (inner bc.1 bc.2))) =
      (P.pair P fun a ↦ Mass.mixed Q R (F a) (G a) (H a)) := by
    simp only [Mass.expand P]
    rw [(q.pair r).swap (P.pair P)]
    apply (P.pair P).congr
    intro a
    apply Q.congr
    intro b
    rw [← R.scale]
    apply R.congr
    intro c
    unfold inner F G H
    ring
  rw [e] at step
  have u := sq_mono (sq_nonneg _) (sq_mono (sq_nonneg _) step)
  refine Rat.le_trans u (Rat.le_trans ((p.pair p).fourth _) ?_)
  apply (P.pair P).mono
  intro a
  exact remove_pair q r (F a) (G a) (fun b ↦ pair_weight (hh _ b) (hh _ b))
    (fun c ↦ pair_weight (hg _ c) (hg _ c)) (H a)

end Branching.ThreeReturns

noncomputable section
namespace Branching.ThreeReturns
/-- One of three colors at each successive slot. -/
abbrev Coloring := List (Fin 3)

/-- The uniform law on colorings. Membership outside a fixed color has parameter 2/3. -/
def mean : ℕ → (Coloring → ℝ) → ℝ
  | 0, f => f []
  | n+1, f => (mean n (fun s ↦ f (0::s)) + mean n (fun s ↦ f (1::s)) +
      mean n (fun s ↦ f (2::s))) / 3

/-- Number of differing positions in the common length of two lists. -/
def dist : Coloring → Coloring → ℝ
  | i::s, j::t => (if i = j then 0 else 1) + dist s t
  | _,_ => 0

/-- A pointwise upper bound with constant slack survives the uniform average. -/
theorem mean_le {n : ℕ} {f g : Coloring → ℝ} {u : ℝ}
    (h : ∀ s, s.length = n → f s ≤ g s + u) : mean n f ≤ mean n g + u := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    have a (i : Fin 3) := ih (f:=fun s ↦ f (i::s)) (g:=fun s ↦ g (i::s))
      (fun s e ↦ h _ (by simp [e]))
    simp only [mean]
    linarith [a 0,a 1,a 2]

/-- Uniform averaging respects affine combinations of payoffs. -/
theorem mean_affine (n : ℕ) (f g : Coloring → ℝ) (a b c : ℝ) :
    mean n (fun s ↦ a*f s + b*g s + c) = a*mean n f + b*mean n g + c := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    have e (i : Fin 3) := ih (fun s ↦ f (i::s)) (fun s ↦ g (i::s))
    simp only [mean,e]
    ring

/-- The variance of a one-Lipschitz payoff on colorings is at most the slot count. -/
theorem color_variance (n : ℕ) (f : Coloring → ℝ)
    (lip : ∀ s t, s.length = n → t.length = n → f s ≤ f t + dist s t) :
    mean n (fun s ↦ f s ^ 2) ≤ mean n f ^ 2 + n := by
  induction n generalizing f with
  | zero => simp [mean]
  | succ n ih =>
    let g (i : Fin 3) (s : Coloring) := f (i::s)
    have a (i : Fin 3) := ih (g i) (by
      intro s t u v
      simpa [dist,g] using lip (i::s) (i::t) (by simp [u]) (by simp [v]))
    have dz (s : Coloring) : dist s s = 0 := by
      induction s with
      | nil => rfl
      | cons _ _ ih' => simp [dist,ih']
    have b (i j : Fin 3) : mean n (g i) ≤ mean n (g j) + 1 := by
      apply mean_le
      intro s u
      have t := lip (i::s) (j::s) (by simp [u]) (by simp [u])
      by_cases e : i = j
      · rw [e]; linarith
      · simpa [g,dist,dz,e] using t
    have c (i j : Fin 3) : (mean n (g i) - mean n (g j)) ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg (by linarith [b i j] : 0 ≤ 1-(mean n (g i)-mean n (g j)))
        (by linarith [b j i] : 0 ≤ 1+(mean n (g i)-mean n (g j)))]
    simp only [mean,Nat.cast_succ]
    dsimp [g] at a c
    linarith [a 0,a 1,a 2,c 0 1,c 1 2,c 0 2]

/-- Mean distance to a family of probability at least one eighth. -/
theorem distance_bound (n : ℕ) (f : Coloring → ℝ) (bad : Coloring → Prop)
    [DecidablePred bad]
    (mass : 1/8 ≤ mean n (fun s ↦ if bad s then 1 else 0))
    (zero : ∀ s, s.length = n → bad s → f s = 0)
    (lip : ∀ s t, s.length = n → t.length = n → f s ≤ f t + dist s t) :
    mean n f ^ 2 ≤ 8 * n := by
  let u := mean n f
  let b (s : Coloring) : ℝ := if bad s then 1 else 0
  have v := mean_le (n:=n) (f:=fun s ↦ u^2*b s + 0*b s + 0)
    (g:=fun s ↦ 1 * f s ^ 2 + (-2*u)*f s + u^2) (u:=0) (by
      intro s l
      by_cases e : bad s
      · simp [b,e,zero _ l e]
      · simp [b,e]; nlinarith [_root_.sq_nonneg (f s-u)])
  rw [mean_affine,mean_affine n (fun s ↦ f s ^ 2) f] at v
  have w := mul_le_mul_of_nonneg_left (show 1/8 ≤ mean n b from mass) (_root_.sq_nonneg u)
  dsimp [u] at v w
  linarith [color_variance n f lip]

end Branching.ThreeReturns
end

noncomputable section
namespace Branching.ThreeReturns
open Finset
open scoped Classical

/-- A coloring has distance zero to itself. -/
theorem dist_self (x : Coloring) : dist x x = 0 := by
  induction x with
  | nil => rfl
  | cons _ _ ih => simp [dist,ih]

/-- A count of changed slots is nonnegative. -/
theorem dist_nn (x y : Coloring) : 0 ≤ dist x y := by
  induction x generalizing y with
  | nil => simp [dist]
  | cons i x ih =>
    cases y with
    | nil => simp [dist]
    | cons j y =>
      rw [dist]
      exact add_nonneg (by split <;> norm_num) (ih _)

/-- Hamming distance on lists of the same length satisfies the triangle inequality. -/
theorem triangle (x y z : Coloring) (e : x.length = y.length) :
    dist x z ≤ dist x y + dist y z := by
  induction x generalizing y z with
  | nil => simp [dist]; exact dist_nn y z
  | cons i x ih =>
    cases y with
    | nil => simp at e
    | cons j y =>
      cases z with
      | nil =>
        simp only [show dist (i::x) [] = 0 from rfl,show dist (j::y) [] = 0 from rfl,add_zero]
        exact dist_nn _ _
      | cons k z =>
        have h := ih y z (by simpa using e)
        simp only [dist]
        split_ifs <;> first | linarith | grind

/-- Select a closest member of a bad family. For a disclosure set use its preimage
in the length-n colorings under deletion of the chosen color. All comparisons then
have equal lengths. Recoloring a slot changes its disclosure status at most once. -/
theorem nearest (n : ℕ) (B : Finset Coloring)
    (mass : 1/8 ≤ mean n (fun x ↦ if x ∈ B then 1 else 0)) :
    ∃ choose : Coloring → Coloring,
      (∀ x, choose x ∈ B ∧ ∀ y ∈ B, dist x (choose x) ≤ dist x y) ∧
      mean n (fun x ↦ dist x (choose x)) ^ 2 ≤ 8*n := by
  have ne : B.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h] at mass
    have z : mean n (fun _ ↦ 0) = 0 := by
      clear mass h
      induction n with
      | zero => rfl
      | succ n ih => simp [mean,ih]
    norm_num [z] at mass
  choose f good opt using fun x : Coloring ↦ B.exists_min_image (dist x) ne
  refine ⟨f,fun s ↦ ⟨good s,opt s⟩,?_⟩
  apply distance_bound n _ (fun x ↦ x ∈ B) mass
  · intro s _ mem
    exact le_antisymm ((opt s s mem).trans_eq (dist_self s)) (dist_nn _ _)
  intro s t hs ht
  exact (opt s (f t) (good t)).trans
    ((triangle s t (f t) (hs.trans ht.symm)).trans_eq (add_comm _ _))

end Branching.ThreeReturns
end

noncomputable section
namespace Branching.ThreeReturns
open Finset
open scoped Classical
variable {I Z : Type}

/-- Multiply the chosen row signs, retaining all repetitions in the word. -/
def wordSign (v : I → Z → ℝ) {n : ℕ} (s : Fin n → I) (z : Z) : ℝ :=
  ∏ i, v (s i) z

/-- The binary sum of the chosen rows induces the trivial character. -/
def vanishes (v : I → Z → ℝ) {n : ℕ} (s : Fin n → I) : Prop :=
  ∀ z, wordSign v s z = 1

/-- A nontrivial word character cancels under a translation of the column vector. -/
theorem row_orthogonal [Fintype Z] [AddGroup Z] (v : I → Z → ℝ)
    (add : ∀ i x y, v i (x+y) = v i x * v i y)
    {n : ℕ} (s : Fin n → I) :
    ∑ z, wordSign v s z = if vanishes v s then (Fintype.card Z : ℝ) else 0 := by
  by_cases e : vanishes v s
  · simp [e,show ∀ z, wordSign v s z = 1 from e]
  rw [ite_eq_right e]
  unfold vanishes at e
  obtain ⟨y,h⟩ := not_forall.mp e
  have eq := Equiv.sum_comp (Equiv.addRight y) (wordSign v s)
  change (∑ z, wordSign v s (z+y)) = _ at eq
  have step (z) : wordSign v s (z+y) = wordSign v s z * wordSign v s y := by
    simp only [wordSign,add,Finset.prod_mul_distrib]
  simp only [step,←sum_mul] at eq
  by_contra ne
  exact h (mul_left_cancel₀ ne (eq.trans (mul_one _).symm))

/-- Expanding the n-th power counts words with identically trivial character.
For n = 4t and nonempty I, divide by the group order and the number of words
to obtain the normalized row moment. -/
theorem row_moment [Fintype I] [Fintype Z] [AddGroup Z] (v : I → Z → ℝ)
    (add : ∀ i x y, v i (x+y) = v i x * v i y)
    (n : ℕ) :
    (∑ z, (∑ i, v i z)^n) =
    (Fintype.card Z : ℝ) * (univ.filter (fun s : Fin n → I ↦ vanishes v s)).card := by
  have h (z : Z) : (∑ i, v i z)^n = ∑ s : Fin n → I, wordSign v s z := by
    simpa [wordSign] using (Fintype.prod_sum (fun _ : Fin n ↦ fun i ↦ v i z))
  simp_rw [h]
  rw [sum_comm]
  simp_rw [row_orthogonal v add]
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_comm]

end Branching.ThreeReturns
end

namespace Branching.ThreeReturns
open Real

/-- Inverting the comparison of the two moments costs no logarithmic factor. -/
theorem square_root_rate {N T : ℕ} {c G t : ℝ} (n : 0 < N) (c₀ : 0 < c)
    (width : 4*c^2 ≤ G) (live : 0 < t)
    (comparison : exp (-(c^2 * ((T:ℝ)/N + 1)^2 * t)) ≤ exp (-(G*t))) :
    N * √G / (2*c) ≤ T := by
  have u := exp_le_exp.mp comparison
  have w : G ≤ c^2 * ((T:ℝ)/N + 1)^2 :=
    le_of_mul_le_mul_right (by linarith) live
  have v : √G ≤ c * ((T:ℝ)/N+1) :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by rw [mul_pow]; exact w⟩
  have l : 2*c ≤ √G := by
    rw [Real.le_sqrt (by positivity) (by linarith [_root_.sq_nonneg c])]
    nlinarith
  have k : √G ≤ 2*c*((T:ℝ)/N) := by linarith
  rw [div_le_iff₀ (by positivity)]
  rw [←mul_div_assoc,le_div_iff₀ (by positivity)] at k
  linarith
end Branching.ThreeReturns

namespace Branching.ThreeReturns
open Finset

/-- Pass to a uniform mask of prescribed size. The loss is at most two bits,
independent of the ambient number of coordinates. -/
theorem prescribed_size {n t : ℕ} (p h : ℕ → ℝ) (ht : 0 < t)
    (pos : ∀ i ∈ range (n+1), 0 ≤ p i) (mass : ∑ i ∈ range (n+1), p i = 1)
    (variance : ∑ i ∈ range (n+1), p i * ((i:ℝ)-t/2)^2 ≤ (t:ℝ)/2)
    (more : Monotone h) (nn : 0 ≤ h t) (cap : ∀ i ∈ range (n+1), h i ≤ i) :
    ∑ i ∈ range (n+1), p i * h i ≤ h t + 2 := by
  have tp : 0 < (t:ℝ) := by positivity
  have step (i : ℕ) (mem : i ∈ range (n+1)) :
      h i ≤ h t + 4/(t:ℝ) * ((i:ℝ)-t/2)^2 := by
    rcases le_total i t with hi|hi
    · exact (more hi).trans (le_add_of_nonneg_right (by positivity))
    have v : (t:ℝ) ≤ i := by exact_mod_cast hi
    have b : (i:ℝ) ≤ 4/(t:ℝ) * ((i:ℝ)-t/2)^2 := by
      rw [div_mul_eq_mul_div,le_div_iff₀ tp]
      nlinarith [mul_nonneg (sub_nonneg.mpr v) (show 0 ≤ 4*(i:ℝ)-t by linarith)]
    exact (cap i mem).trans (b.trans (le_add_of_nonneg_left nn))
  have w : ∑ i ∈ range (n+1), p i * h i ≤
      ∑ i ∈ range (n+1), (p i * h t + 4/(t:ℝ) * (p i * ((i:ℝ)-t/2)^2)) := by
    refine sum_le_sum (fun i hi ↦ ?_)
    exact (mul_le_mul_of_nonneg_left (step i hi) (pos i hi)).trans_eq (by ring)
  rw [sum_add_distrib,←sum_mul,←mul_sum,mass,one_mul] at w
  refine w.trans (add_le_add le_rfl ?_)
  rw [div_mul_eq_mul_div,div_le_iff₀ tp]
  linarith

end Branching.ThreeReturns

noncomputable section
namespace Branching.Program.Protection.Schedule
open Real Set ClockEntropy
set_option exponentiation.threshold 600
variable {n p : ℕ} (M : Model n p)

/-- Monotonicity for the normalized entropy, including the retention endpoint. -/
theorem density_mono (hU : 0 < M.U.card) {s a b : ℝ} (hs : 0 ≤ s) (ab : a ≤ b)
    (nb : b ≤ 0) : M.F s (exp a) ≤ M.F s (exp b) := by
  rcases ab.eq_or_lt with e|lt
  · rw [e]
  obtain ⟨x,hx,h⟩ := exists_hasDerivAt_eq_slope
    (fun u ↦ M.F s (exp u)) (fun u ↦ M.G s (exp u)) lt
    (fun u _ ↦ (M.derivative hU s u).continuousAt.continuousWithinAt)
    (fun u _ ↦ M.derivative hU s u)
  have nn := (M.bounds hs (exp_pos x) (exp_le_one_iff.mpr (hx.2.le.trans nb)) hU).2.2
  rw [h] at nn
  have hh := (le_div_iff₀ (sub_pos.mpr lt)).mp nn
  linarith

/-- Start the dyadic schedule at a time chosen backwards from T. The two output
parameters are specified before any clock, report or mask is sampled.
The density and entropy exponents 274 and 155 add ten to the exponents 264 and 145
in the iteration, since rounding the number of doublings costs a factor of 1024. -/
theorem prescribedTime {K T θ : ℝ} (nU : 0 < M.U.card) (hk : 0 < K)
    (big : 1 ≤ 16*K*T) (ht : 0 < θ) (cap : θ ≤ 1)
    (bu : av M.X (fun x ↦ ∑ k ∈ M.U, M.degree x k) ≤ K*M.U.card)
    (init : 8*M.delta ≤ M.size θ * exp (-(2^274*(K*T)^2))) :
    exp (-(2^155*(K*T)^2)) ≤ M.F T θ := by
  obtain ⟨k,lo,hi⟩ := choose big
  have l : (4:ℝ)^k ≤ 1024*(K*T)^2 := by
    have e := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 2^k) hi 2
    rw [← pow_mul,mul_comm k,pow_mul,show (2:ℝ)^2=4 by norm_num] at e
    linarith only [e]
  have tp : 0 < T := by
    by_contra! ne
    linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 16*K by positivity) ne]
  let v := T/2^k
  let a := log θ + -(2^274*(K*T)^2)
  have neg : log θ ≤ 0 := log_nonpos ht.le cap
  have a₀ : a ≤ 0 := add_nonpos neg (by exact neg_nonpos.mpr (by positivity))
  have vp : 0 < v := by unfold v; positivity
  have m : 0 < M.size (exp a) := by unfold Model.size; positivity
  have u : 8*M.delta ≤ M.size (exp a) := by
    unfold a Model.size
    rw [exp_add,exp_log ht,←mul_assoc]
    exact init
  have i : 1/2 ≤ M.F v (exp a) := by
    have j := meanStart M vp.le (exp_pos a).le (exp_le_one_iff.mpr a₀) bu
    have r : 3*v*K ≤ 3/16 := by
      unfold v
      rw [←mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      linarith
    rw [Model.F,le_div_iff₀ m]
    linarith only [j,u,m,mul_le_mul_of_nonneg_right r m.le]
  have room : a+2^264*4^k ≤ log θ := by unfold a; linarith only [l]
  obtain ⟨x,hx,f⟩ := iterate M (k:=k) nU vp neg room i
  rw [show 2^k*v = T by unfold v; field_simp] at f
  have h := density_mono M nU tp.le hx.2 neg
  rw [exp_log ht] at h
  exact (exp_le_exp.mpr (by linarith only [l])).trans (f.trans h)

end Branching.Program.Protection.Schedule
end

/-! ## Simple-pole trace sums and the early volume of the deterministic evaluator -/

noncomputable section
namespace Branching.Program.PoleEstimate
open Polynomial Finset
open scoped Classical
variable {F : Type} [Field F]

/-- The degree cap on coefficients in the auxiliary indeterminate. -/
def width (d : ℕ) (p : F[X][X]) := ∀ j, (p.coeff j).natDegree ≤ d

variable {a b : ℕ} {p q : F[X][X]}

/-- Relax the coefficient bound. -/
theorem width.mono (h : width a p) (le : a ≤ b) : width b p :=
  fun j ↦ (h j).trans le

/-- Addition preserves a common coefficient bound. -/
theorem width.add (h : width a p) (k : width a q) : width a (p+q) := by
  intro j
  rw [coeff_add]
  exact (natDegree_add_le _ _).trans (max_le (h _) (k _))

/-- Subtraction preserves a common coefficient bound. -/
theorem width.sub (h : width a p) (k : width a q) : width a (p-q) := by
  intro j
  rw [coeff_sub]
  exact (natDegree_sub_le _ _).trans (max_le (h _) (k _))

/-- The coefficient bound is subadditive under multiplication. -/
theorem width.mul (h : width a p) (k : width b q) : width (a+b) (p*q) := by
  intro j
  rw [coeff_mul]
  exact natDegree_sum_le_of_forall_le _ _ fun i _ ↦
    (natDegree_mul_le).trans (Nat.add_le_add (h _) (k _))

/-- Regard an ordinary polynomial as constant in the second variable. -/
theorem width.const {x : F[X]} (hx : x.natDegree ≤ a) : width a (C x) := by
  intro j
  rw [coeff_C]
  split <;> simp [hx]

/-- Bound a power by repeated multiplication. -/
theorem width.pow (h : width a p) (n : ℕ) : width (n*a) (p^n) := by
  induction n with
  | zero =>
    rw [pow_zero,←C_1]
    exact width.const (by simp)
  | succ n ih => rw [pow_succ,Nat.succ_mul]; exact ih.mul h

/-- A finite sum preserves a common coefficient bound. -/
theorem width.sum {I : Type} {s : Finset I} {f : I → F[X][X]}
    (h : ∀ i ∈ s, width a (f i)) : width a (∑ i ∈ s, f i) := by
  intro j
  rw [finsetSum_coeff]
  exact natDegree_sum_le_of_forall_le _ _ fun i hi ↦ h i hi _

/-- Express the second argument as the first plus a formal increment. -/
def shift (p : F[X]) : F[X][X] :=
  ∑ i ∈ range (p.natDegree+1), C (C (p.coeff i)) * (C X + X)^i

/-- Translation does not increase the bound on coefficient degrees. -/
theorem shift_width {f : F[X]} (hf : f.natDegree ≤ a) : width a (shift f) := by
  refine width.sum (fun i hi ↦ ?_)
  have u : width 1 (X : F[X][X]) := by
    intro j
    rw [coeff_X]
    split <;> simp
  have v : width 1 (C (X : F[X])) := width.const (by simp)
  have w : width 0 (C (C (f.coeff i))) := width.const (by simp)
  exact (w.mul ((v.add u).pow i)).mono (by simp at hi ⊢; omega)

/-- Set the formal increment to the Frobenius displacement. -/
def specialize (n : ℕ) : F[X][X] →+* F[X] := evalRingHom (X^n-X)

/-- Specializing a translated polynomial gives composition with a power. -/
theorem shift_spec (n : ℕ) (p : F[X]) : specialize n (shift p) = p.comp (X^n) := by
  have e (x : F[X]) : specialize n (C x) = x := by simp [specialize]
  have h : specialize n (X : F[X][X]) = X^n-X := by simp [specialize]
  conv => rhs; lhs; rw [as_sum_range_C_mul_X_pow p]
  simp only [shift,map_sum,map_mul,e,map_pow,map_add,h,add_sub_cancel,
    Polynomial.sum_comp,mul_comp,C_comp,pow_comp,X_comp]

end Branching.Program.PoleEstimate
end

noncomputable section
namespace Branching.Program.PoleEstimate
open Polynomial Finset
open scoped Classical
variable {F : Type} [Field F]

variable {k j n d : ℕ}

/-- The two ranges of monomial exponents in the interpolation rectangle. -/
abbrev Grid (k j : ℕ) := Fin k × Fin j

/-- Exponent of a specialized monomial in the local parameter. -/
def index (n : ℕ) (t : Grid k j) := t.1.val + n*t.2.val

/-- A polynomial with given coefficients in the basis centered at a pole. -/
def rectangle (a : F) (u : Grid k j → F) : F[X][X] :=
  ∑ t, C (C (u t)) * C (X-C a)^t.1.val * (C (X-C a)+X)^t.2.val

/-- Bound coefficient degrees by the sum of the two side lengths. -/
theorem rect_width (a : F) (u : Grid k j → F) (h : k+j ≤ d+2) :
    width d (rectangle a u) := by
  refine width.sum (fun t _ ↦ ?_)
  have c : width 0 (C (C (u t))) := width.const (by simp)
  have x : width 1 (C (X-C a)) := width.const (by simp)
  have z : width 1 (X : F[X][X]) := by intro i; rw [coeff_X]; split <;> simp
  exact ((c.mul (x.pow _)).mul ((x.add z).pow _)).mono
    (by simp; have := t.1.isLt; have := t.2.isLt; omega)

/-- The map from the coefficient grid to polynomials is additive. -/
theorem rect_sub (a : F) (u v : Grid k j → F) :
    rectangle a (u-v) = rectangle a u - rectangle a v := by
  simp only [rectangle,Pi.sub_apply,map_sub,sub_mul,sum_sub_distrib]

/-- Specialization fixes the coefficient ring. -/
theorem sp_const (n : ℕ) (x : F[X]) : specialize n (C x) = x := by simp [specialize]

/-- Compute all exponents after specializing at a field point. -/
theorem rect_spec [CharP F 2] {m : ℕ} (a : F) (ha : a^(2^m) = a)
    (u : Grid k j → F) :
    specialize (2^m) (rectangle a u) = ∑ t, C (u t) * (X-C a)^index (2^m) t := by
  have h : specialize (2^m) (C (X-C a)+X) = (X-C a)^(2^m) := by
    rw [map_add,sp_const,sub_pow_char_pow X (C a) m (p:=2),←map_pow,ha]
    have v : specialize (2^m) (X : F[X][X]) = X^(2^m)-X := by simp [specialize]
    rw [v]; ring
  rw [rectangle,map_sum]
  apply sum_congr rfl
  intro t _
  rw [map_mul,map_mul,map_pow,map_pow,h,sp_const,sp_const,index,pow_add,pow_mul,mul_assoc]

/-- Bound the degree of a specialized rectangle. -/
theorem rect_degree [CharP F 2] {m : ℕ} (a : F) (ha : a^(2^m) = a)
    (u : Grid k j → F) :
    (specialize (2^m) (rectangle a u)).natDegree ≤ k + 2^m*(j-1) := by
  rw [rect_spec a ha]
  refine natDegree_sum_le_of_forall_le _ _ fun t _ ↦ ?_
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_pow,natDegree_X_sub_C,mul_one]
  exact Nat.add_le_add t.1.isLt.le (Nat.mul_le_mul_left _ (by omega))

/-- The lower exponent can be recovered modulo the field size. -/
theorem index_unique (h : k ≤ n) : Function.Injective (index (k:=k) (j:=j) n) := by
  intro t u e
  have lt (x : Grid k j) : x.1.val < n := x.1.isLt.trans_le h
  have g (x : Grid k j) : index n x / n = x.2.val := by
    rw [index,add_comm,Nat.mul_add_div (show 0 < n by have := lt x; omega),
      Nat.div_eq_of_lt (lt x),add_zero]
  have b : t.2 = u.2 := Fin.ext (by rw [←g t,←g u,e])
  rw [index,index,b] at e
  exact Prod.ext (Fin.ext (Nat.add_right_cancel e)) b

end Branching.Program.PoleEstimate
end

noncomputable section
namespace Branching.Program.PoleEstimate
open Polynomial Finset
open scoped Classical
variable {F : Type} [Field F]

variable [CharP F 2] {m k j : ℕ} {a : F}
/-- The first nonzero term has order in the lower half of the residue classes. -/
theorem rect_order (ha : a^(2^m) = a) (hk : k ≤ 2^m) {u : Grid k j → F}
    (nu : u ≠ 0) :
    specialize (2^m) (rectangle a u) ≠ 0 ∧
    rootMultiplicity a (specialize (2^m) (rectangle a u)) % (2^m) < k := by
  let P := specialize (2^m) (rectangle a u)
  let Q := P.comp (X+C a)
  have e (i : ℕ) : Q.coeff i =
      ∑ t, if i = index (2^m) t then u t else 0 := by
    unfold Q P
    rw [rect_spec a ha,Polynomial.sum_comp,finsetSum_coeff]
    apply sum_congr rfl
    intro t _
    rw [mul_comp,C_comp,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right,
        coeff_C_mul_X_pow]
  have g : Q ≠ 0 := by
    intro bad
    apply nu
    funext t
    have c := e (index (2^m) t)
    rw [bad,coeff_zero,sum_eq_single t,ite_eq_left rfl] at c
    · exact c.symm
    · intro i _ ne
      exact ite_eq_right (fun eq ↦ ne (index_unique hk eq.symm))
    · simp
  have z : P ≠ 0 := fun b ↦ g (by simp [Q,b])
  refine ⟨z,?_⟩
  rw [rootMultiplicity_eq_natTrailingDegree]
  change Q.natTrailingDegree % (2^m) < k
  have w := coeff_natTrailingDegree_ne_zero.mpr g
  rw [e] at w
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero w
  split at hi
  next hv =>
    rw [hv,index,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (i.1.isLt.trans_le hk)]
    exact i.1.isLt
  next => contradiction

/-- A pole shifts the two possible orders into disjoint residue classes. -/
theorem rect_nonzero (ha : a^(2^m) = a) (hk : k+k = 2^m)
    {d t : F[X]} (hd : d ≠ 0) (dd : rootMultiplicity a d = k)
    (ht : t.eval a ≠ 0) (u v : Grid k j → F) (ne : u ≠ 0 ∨ v ≠ 0) :
    specialize (2^m) (rectangle a u) * d - specialize (2^m) (rectangle a v) * t ≠ 0 := by
  have nt : t ≠ 0 := fun e ↦ ht (by simp [e])
  have h₁ (w : Grid k j → F) := @rect_order F _ _ m k j a ha (by omega) w
  intro h
  rw [sub_eq_zero] at h
  have h₂ (w : Grid k j → F) :
      specialize (2^m) (rectangle a w) = 0 ↔ w = 0 := by
    constructor
    · intro e
      by_contra y
      exact (h₁ w y).1 e
    · rintro rfl
      simp [rectangle]
  have eq : u = 0 ↔ v = 0 := by
    rw [← h₂ u,← h₂ v,← mul_eq_zero_iff_right hd,h,mul_eq_zero_iff_right nt]
  have a₁ : u ≠ 0 := by tauto
  have b₁ : v ≠ 0 := by tauto
  obtain ⟨ua,ia⟩ := h₁ u a₁
  obtain ⟨vb,ib⟩ := h₁ v b₁
  have f := congrArg (fun p ↦ rootMultiplicity a p % (2^m)) h
  simp only [rootMultiplicity_mul (mul_ne_zero ua hd),
    rootMultiplicity_mul (mul_ne_zero vb nt),dd,rootMultiplicity_eq_zero ht,add_zero] at f
  rw [Nat.add_mod,Nat.mod_eq_of_lt (show k < 2^m by omega),
    Nat.mod_eq_of_lt (show rootMultiplicity a _ % (2^m)+k < 2^m by
      exact (Nat.add_lt_add_right ia k).trans_eq hk)] at f
  omega

end Branching.Program.PoleEstimate
end

noncomputable section
namespace Branching.Program.PoleEstimate
open Polynomial Finset
open scoped Classical
variable {F : Type} [Field F]

variable {j k M b : ℕ}

/-- The finite set of coefficients constrained by interpolation. -/
def lowCoeffs (M b : ℕ) (p : F[X][X]) (i : Grid M b) :=
  (p.coeff i.1.val).coeff i.2.val

/-- Coincidence on the grid forces divisibility by the increment power. -/
theorem low_zero {u v : F[X][X]} (h : lowCoeffs M (b+1) u = lowCoeffs M (b+1) v)
    (w : width b (u-v)) : X^M ∣ (u-v) := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  ext d
  by_cases hd : d ≤ b
  · have t := congrFun h (⟨i,hi⟩,⟨d,by omega⟩)
    rw [coeff_sub,coeff_sub,coeff_zero,sub_eq_zero]
    exact t
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (w i) (by omega)),coeff_zero]

/-- Two coefficient arrays agreeing on all constraints give a nontrivial solution. -/
theorem interpolate [Fintype F] (a : F) {A B : F[X][X]} (u : width b A)
    (v : width b B) (large : M*(k+j+b+1) < k*j + k*j) :
    ∃ s t : Grid k j → F, (s ≠ 0 ∨ t ≠ 0) ∧
        X^M ∣ rectangle a s * A - rectangle a t * B := by
  let V := Grid k j → F
  let Q := Fintype.card F
  let P (p : V × V) := rectangle a p.1 * A - rectangle a p.2 * B
  have count : Fintype.card (Grid M (k+j+b+1) → F) < Fintype.card (V × V) := by
    have c : 1 < Q := Fintype.one_lt_card
    simp only [V,Grid,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,←pow_add]
    exact pow_lt_pow_right₀ c large
  obtain ⟨x,y,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun x ↦ lowCoeffs M (k+j+b+1) (P x)) count
  have good (x : V × V) : width (k+j+b) (P x) :=
    ((rect_width a x.1 (by omega : k+j ≤ k+j+2)).mul u).sub
      ((rect_width a x.2 (by omega : k+j ≤ k+j+2)).mul v)
  have div := low_zero eq ((good x).sub (good y))
  refine ⟨x.1-y.1,x.2-y.2,?_,?_⟩
  · by_contra! bad
    exact ne (Prod.ext (sub_eq_zero.mp bad.1) (sub_eq_zero.mp bad.2))
  · rw [rect_sub,rect_sub,sub_mul,sub_mul,sub_sub_sub_comm]
    exact div

end Branching.Program.PoleEstimate
end

noncomputable section
namespace Branching.Program.PoleEstimate
open Polynomial Finset
open scoped Classical
variable {F : Type} [Field F]

variable {M m : ℕ} {x : F} {p q : F[X]}

/-- The polynomial agrees with its value to the specified multiplicity. -/
def flat (M : ℕ) (x : F) (p : F[X]) :=
  (X-C x)^M ∣ p-C (p.eval x)

/-- Products of locally constant polynomials remain locally constant. -/
theorem flat.mul (u : flat M x p) (v : flat M x q) : flat M x (p*q) := by
  unfold flat
  rw [eval_mul,map_mul,show p*q-C (eval x p)*C (eval x q) =
       (p-C (eval x p))*q+C (eval x p)*(q-C (eval x q)) by ring]
  exact dvd_add (dvd_mul_of_dvd_left u _) (dvd_mul_of_dvd_right v _)

/-- Sums preserve agreement to a prescribed order. -/
theorem flat.add (u : flat M x p) (v : flat M x q) : flat M x (p+q) := by
  unfold flat
  rw [eval_add,map_add,show p+q-(C (eval x p)+C (eval x q)) =
       (p-C (eval x p))+(q-C (eval x q)) by ring]
  exact dvd_add u v

/-- Constants agree to every order. -/
theorem flat.const (t : F) : flat M x (C t) := by simp [flat]

/-- Sum the local congruences. -/
theorem flat.sum (s : Finset ℕ) (f : ℕ → F[X]) (h : ∀ i ∈ s, flat M x (f i)) :
    flat M x (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp [flat]
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj ↦ h j (by simp [hj])))

/-- Local agreement at a zero gives the required divisibility. -/
theorem flat.zero (h : flat M x p) (e : p.eval x = 0) : (X-C x)^M ∣ p := by
  simpa [flat,e] using h

variable [CharP F 2]
/-- A sufficiently high Frobenius power has no low order variation. -/
theorem flat.frob (x : F) (p : F[X]) (h : M ≤ 2^m) : flat M x (p^(2^m)) := by
  unfold flat
  rw [eval_pow,map_pow,←sub_pow_char_pow _ _ m (p:=2)]
  exact (pow_dvd_pow _ h).trans (pow_dvd_pow_of_dvd X_sub_C_dvd_sub_C_eval _)

/-- Composition with Frobenius is constant to low order at a field point. -/
theorem flat.lift (h : M ≤ 2^m) (hx : x^(2^m) = x) (p : F[X]) :
    flat M x (p.comp (X^(2^m))) := by
  have d : (X-C x).comp (X^(2^m)) ∣ (p-C (p.eval x)).comp (X^(2^m)) := by
    obtain ⟨w,e⟩ := X_sub_C_dvd_sub_C_eval (a:=x) (p:=p)
    rw [e,mul_comp]
    exact dvd_mul_right _ _
  rw [sub_comp,sub_comp,C_comp,C_comp,X_comp] at d
  unfold flat
  rw [eval_comp,eval_pow,eval_X,hx]
  refine (pow_dvd_pow _ h).trans ?_
  rw [sub_pow_char_pow _ _ _ (p:=2),←map_pow,hx]
  exact d

omit [CharP F 2] in
/-- Sum the root multiplicities at distinct points. -/
theorem vanishing_bound (s : Finset F) (hp : p ≠ 0) (m : ℕ)
    (h : ∀ x ∈ s, (X-C x)^m ∣ p) : m*s.card ≤ p.natDegree := by
  have u (x : F) (mem : x ∈ s) : m ≤ p.roots.count x := by
    rw [count_roots]
    exact (le_rootMultiplicity_iff hp).mpr (h x mem)
  calc
    _ = ∑ _x ∈ s, m := by simp [mul_comm]
    _ ≤ ∑ x ∈ s, p.roots.count x := sum_le_sum u
    _ ≤ ∑ x ∈ s ∪ p.roots.toFinset, p.roots.count x :=
      sum_le_sum_of_subset_of_nonneg subset_union_left (by intros; omega)
    _ = ∑ x ∈ p.roots.toFinset, p.roots.count x := by
      symm
      apply sum_subset subset_union_right
      intro x _ hx
      exact Multiset.count_eq_zero.mpr (fun h ↦ hx (Multiset.mem_toFinset.mpr h))
    _ ≤ _ := by rw [Multiset.toFinset_sum_count_eq]; exact card_roots' _

end Branching.Program.PoleEstimate
end

noncomputable section
namespace Branching.Program.PoleEstimate
open Polynomial Finset
open scoped Classical
variable {F : Type} [Field F]

variable [CharP F 2] {k m M j h : ℕ} {D L H : F[X]}

/-- Pass the interpolation congruence to the specialized numerator at a nonpole. -/
theorem jet (per : ∀ x : F, x^(2^m) = x) (mk : M ≤ k) (kk : k+k = 2^m)
    (A B : F[X]) (x : F) (dx : D.eval x ≠ 0)
    (hd : flat M x (D^k)) (hh : flat M x H)
    (root : eval x (L*D^(k-M)+H) = 0)
    (div : (X-C x)^M ∣ A*(D^M*(D^M).comp (X^(2^m))) -
      B*(L*(D^M).comp (X^(2^m))-D^M*L.comp (X^(2^m))))
    (ne : A*D^k - B*(L*D^(k-M)+H) ≠ 0) :
    (X-C x)^M ∣ A*D^k-B*(L*D^(k-M)+H) := by
  let E := (D^M).comp (X^(2^m))
  let W := L.comp (X^(2^m))
  have ex : E.eval x = D.eval x ^ M := by unfold E; rw [eval_comp,eval_pow,eval_pow,eval_X,per]
  have wx : W.eval x = L.eval x := by unfold W; rw [eval_comp,eval_pow,eval_X,per]
  have mlo : M ≤ 2^m := by omega
  have flatE : flat M x E := flat.lift mlo (per x) _
  have flatW : flat M x W := flat.lift mlo (per x) _
  have dk : D^M * D^(k-M) = D^k := by rw [←pow_add,Nat.add_sub_of_le mk]
  have v : (X-C x)^M ∣ E*H + W*D^k := by
    apply ((flatE.mul hh).add (flatW.mul hd)).zero
    rw [eval_add,eval_mul,eval_mul,ex,wx,←dk,eval_mul,eval_pow]
    rw [eval_add,eval_mul] at root
    linear_combination (D.eval x)^M * root
  have u : (X-C x)^M ∣ (A*D^k-B*(L*D^(k-M)+H))*E := by
    refine (dvd_sub (dvd_mul_of_dvd_left div (D^(k-M))) (dvd_mul_of_dvd_right v B)).trans ?_
    apply dvd_of_eq
    change (A*(D^M*E)-B*(L*E-D^M*W))*D^(k-M)-B*(E*H+W*D^k) = _
    rw [←dk]; ring
  have en : E.eval x ≠ 0 := by rw [ex]; exact pow_ne_zero _ dx
  have en' : E ≠ 0 := fun e ↦ en (by simp [e])
  have b := (le_rootMultiplicity_iff (mul_ne_zero ne en')).mpr u
  rw [rootMultiplicity_mul (mul_ne_zero ne en'),rootMultiplicity_eq_zero en,add_zero] at b
  exact (le_rootMultiplicity_iff ne).mp b

end Branching.Program.PoleEstimate
end

noncomputable section
namespace Branching.Program.PoleEstimate
open Polynomial Finset
open scoped Classical
variable {F : Type} [Field F]

variable [CharP F 2] [Fintype F] {k m M j h : ℕ} {D L H : F[X]}

/-- Combine interpolation, nonvanishing and root counting. -/
theorem auxiliary (per : ∀ x : F, x^(2^m) = x)
    (mk : M ≤ k) (kk : k+k = 2^m)
    (dim : M*(k+j+(h*M+(h+1)*M)+1) < k*j + k*j)
    (dd : D.natDegree ≤ h) (dl : L.natDegree ≤ (h+1)*M)
    (dt : (L*D^(k-M)+H).natDegree ≤ (h+1)*k)
    (fh : ∀ x : F, flat M x H) (fd : ∀ x : F, flat M x (D^k))
    (a : F) (da : D^k ≠ 0) (ra : rootMultiplicity a (D^k) = k)
    (na : eval a (L*D^(k-M)+H) ≠ 0)
    (S : Finset F) (nz : ∀ x ∈ S, D.eval x ≠ 0)
    (rt : ∀ x ∈ S, eval x (L*D^(k-M)+H) = 0) :
    M*S.card ≤ k+2^m*(j-1)+(h+1)*k := by
  have dm : (D^M).natDegree ≤ h*M := by
    rw [natDegree_pow,mul_comm]
    exact Nat.mul_le_mul_right _ dd
  have dk : (D^k).natDegree ≤ (h+1)*k := by
    rw [natDegree_pow,mul_comm]
    exact Nat.mul_le_mul_right _ (by omega)
  have x := width.const dm
  have y := shift_width dm
  have high := ((width.const dl).mul y).mono (le_of_eq (add_comm _ _))
  have bound := high.sub (x.mul (shift_width dl))
  have b : h*M+(h*M) ≤ h*M+(h+1)*M :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  obtain ⟨u,v,ne,div⟩ := interpolate a ((x.mul y).mono b) bound dim
  let A := specialize (2^m) (rectangle a u)
  let B := specialize (2^m) (rectangle a v)
  have nn := rect_nonzero (per a) kk da ra na u v ne
  apply (vanishing_bound S nn M ?_).trans
  · apply (natDegree_sub_le _ _).trans
    exact max_le (natDegree_mul_le.trans (Nat.add_le_add (rect_degree a (per a) u) dk))
      (natDegree_mul_le.trans (Nat.add_le_add (rect_degree a (per a) v) dt))
  intro x hx
  have e := _root_.map_dvd (specialize (2^m) (F:=F)) div
  have g : specialize (2^m) (X : F[X][X]) = X^(2^m)-X := by simp [specialize]
  simp only [map_pow,g,map_sub,map_mul,sp_const,shift_spec] at e
  have f : X-C x ∣ (X^(2^m)-X : F[X]) := by
    rw [dvd_iff_isRoot,IsRoot.def,eval_sub,eval_pow,eval_X,per,sub_self]
  exact jet per mk kk A B x (nz x hx) (fd x) (fh x) (rt x hx)
    ((pow_dvd_pow_of_dvd f M).trans e) nn

end Branching.Program.PoleEstimate
end

noncomputable section
namespace Branching.Program.PoleEstimate
open Polynomial Finset
open scoped Classical
variable {F : Type} [Field F]

variable {m M h : ℕ} {P D : F[X]}

/-- One term in the trace after clearing the common denominator. -/
def term (P D : F[X]) (k i : ℕ) := P^(2^i) * D^(k-2^i)

/-- Low Frobenius powers with the smaller denominator. -/
def smallPart (P D : F[X]) (M m : ℕ) :=
  ∑ i ∈ range (m+1) with 2^i < M, term P D M i

/-- High Frobenius powers and the chosen trace value. -/
def largePart (P D : F[X]) (M m : ℕ) (c : F) :=
  (∑ i ∈ range (m+1) with ¬ 2^i < M, term P D (2^m) i) + C c * D^(2^m)

/-- Trace numerator shifted by a constant. -/
def numerator (P D : F[X]) (m : ℕ) (c : F) :=
  (∑ i ∈ range (m+1), term P D (2^m) i) + C c * D^(2^m)

/-- Recombine the two ranges of powers. -/
theorem split_trace (P D : F[X]) (mk : M ≤ 2^m) (c : F) :
    smallPart P D M m * D^(2^m-M) + largePart P D M m c = numerator P D m c := by
  rw [smallPart,largePart,numerator,sum_mul,←add_assoc]
  congr 1
  conv => rhs; rw [←sum_filter_add_sum_filter_not _ (fun i ↦ 2^i < M)]
  congr 1
  apply sum_congr rfl
  intro i hi
  obtain ⟨_,lt⟩ := mem_filter.mp hi
  rw [term,term,mul_assoc,←pow_add,show M-2^i+(2^m-M) = 2^m-2^i by omega]

/-- Degree bound for a single cleared summand. -/
theorem deg_term (pd : P.natDegree ≤ h+1) (dd : D.natDegree ≤ h)
    {i k : ℕ} (ik : 2^i ≤ k) : (term P D k i).natDegree ≤ (h+1)*k := by
  refine natDegree_mul_le.trans ?_
  rw [natDegree_pow,natDegree_pow]
  calc
    _ ≤ 2^i*(h+1) + (k-2^i)*(h+1) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ pd) (Nat.mul_le_mul_left _ (by omega))
    _ = _ := by rw [←add_mul,Nat.add_sub_of_le ik,mul_comm]

/-- Degree bound for the low powers used in interpolation. -/
theorem deg_low (pd : P.natDegree ≤ h+1) (dd : D.natDegree ≤ h) (M m : ℕ) :
    (smallPart P D M m).natDegree ≤ (h+1)*M :=
  natDegree_sum_le_of_forall_le _ _ fun _ hi ↦
    deg_term pd dd (Nat.le_of_lt (mem_filter.mp hi).2)

/-- Degree bound for the full cleared trace. -/
theorem deg_num (pd : P.natDegree ≤ h+1) (dd : D.natDegree ≤ h) (m : ℕ) (c : F) :
    (numerator P D m c).natDegree ≤ (h+1)*2^m := by
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact natDegree_sum_le_of_forall_le _ _ fun i hi ↦
      deg_term pd dd (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ (mem_range.mp hi)))
  · refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_pow,mul_comm]
    exact Nat.mul_le_mul_right _ (by omega)

/-- Only the highest Frobenius power survives at a genuine pole. -/
theorem value_at_pole {x : F} (dx : D.eval x = 0) (px : P.eval x ≠ 0) (m : ℕ) (c : F) :
    eval x (numerator P D m c) ≠ 0 := by
  rw [numerator,eval_add,eval_mul,eval_pow,dx,zero_pow (by positivity : 2^m ≠ 0),
    mul_zero,add_zero,eval_finsetSum,sum_eq_single m]
  · simpa [term] using pow_ne_zero (2^m) px
  · intro i hi ne
    have lt := Nat.pow_lt_pow_right (by decide : 1 < 2)
      (by have := mem_range.mp hi; omega : i < m)
    rw [term,eval_mul,eval_pow (2^m-2^i),dx,zero_pow (by omega),mul_zero]
  · simp

/-- Evaluate the cleared expression away from the denominator zeros. -/
theorem value_off {x : F} (dx : D.eval x ≠ 0) (m : ℕ) (c : F) :
    eval x (numerator P D m c) =
      ((∑ i ∈ range (m+1), (P.eval x / D.eval x)^(2^i)) + c) * (D.eval x)^(2^m) := by
  rw [numerator,eval_add,eval_mul,eval_C,eval_pow,eval_finsetSum,add_mul,sum_mul]
  congr 1
  apply sum_congr rfl
  intro i hi
  have le := Nat.pow_le_pow_right (n:=2) (by decide) (Nat.le_of_lt_succ (mem_range.mp hi))
  rw [term,eval_mul,eval_pow,eval_pow,div_pow,div_mul_eq_mul_div,
    eq_div_iff (pow_ne_zero _ dx),mul_assoc,←pow_add,Nat.sub_add_cancel le]

/-- The omitted powers are constant to the interpolation order. -/
theorem high_flat [CharP F 2] (P D : F[X]) (mk : M ≤ 2^m) (c x : F) :
    flat M x (largePart P D M m c) := by
  refine flat.add (flat.sum _ _ ?_) ((flat.const c).mul (flat.frob _ _ mk))
  intro i hi
  have ⟨a,b⟩ := mem_filter.mp hi
  have dv : 2^i ∣ 2^m := Nat.pow_dvd_pow 2 (Nat.le_of_lt_succ (mem_range.mp a))
  obtain ⟨t,e⟩ := Nat.dvd_sub dv (dvd_refl (2^i))
  rw [term,e,mul_comm (2^i) t,pow_mul]
  exact (flat.frob _ _ (le_of_not_gt b)).mul (flat.frob _ _ (le_of_not_gt b))

end Branching.Program.PoleEstimate
end

noncomputable section
namespace Branching.Program.PoleEstimate
open Polynomial Finset
open scoped Classical
variable {F : Type} [Field F]

variable [CharP F 2] [Fintype F] {m h : ℕ} {P D : F[X]}

/-- Check the strict dimension inequality for the specified rectangle. -/
theorem parameter_count {k h : ℕ} (hp : 1 ≤ h) (small : (4096*h)^2 ≤ k+k) :
    512*h*(k+257*h+(h*(512*h)+(h+1)*(512*h))+1) < k*(257*h) + k*(257*h) := by
  have hm : h ≤ h^2 := by nlinarith
  have hh : 1 ≤ h^2 := by omega
  have v : 512*(257*h+(h*(512*h)+(h+1)*(512*h))+1) < 2*k := by nlinarith
  nlinarith only [Nat.mul_lt_mul_of_pos_left v (by omega : 0 < h)]

/-- Count nonpoles of a given trace and allow for the excluded field elements. -/
theorem count_zeros (per : ∀ z : F, z^(2^(m+1)) = z)
    (hp : 1 ≤ h) (small : (4096*h)^2 ≤ 2^(m+1))
    (dd : D.natDegree ≤ h) (pd : P.natDegree ≤ h+1)
    {a : F} (dn : D ≠ 0) (dx : D.eval a = 0)
    (order : rootMultiplicity a (D^(2^m)) = 2^m) (px : P.eval a ≠ 0)
    (c : F) (S : Finset F) (nz : ∀ x ∈ S, D.eval x ≠ 0)
    (rt : ∀ x ∈ S, eval x (numerator P D m c) = 0) :
    128*(S.card+h) ≤ 129*2^m := by
  have kk : 2^m+2^m = 2^(m+1) := by ring
  rw [←kk] at small
  have hM : 512*h ≤ 2^m := by nlinarith
  have dim := parameter_count hp small
  have d := deg_num pd dd m c
  have t := value_at_pole dx px m c
  rw [←split_trace P D hM c] at d t
  have u := auxiliary per hM kk dim dd (deg_low pd dd _ _) d
    (high_flat P D hM c) (fun x ↦ flat.frob x D hM)
    a (pow_ne_zero _ dn) order t S nz
    (fun x hx ↦ by rw [split_trace P D hM c]; exact rt x hx)
  rw [←kk,Nat.mul_sub,Nat.mul_one] at u
  have cap : 2^m+2^m ≤ (2^m+2^m)*(257*h) := Nat.le_mul_of_pos_right _ (by omega)
  have b : 512*S.card ≤ 515*2^m := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < h)
    have := Nat.sub_add_cancel cap
    nlinarith
  omega

end Branching.Program.PoleEstimate
end

noncomputable section
namespace Branching.Program.PoleEstimate
open Polynomial Finset
open scoped Classical
variable {F : Type} [Field F]

variable {I : Type} [Fintype I]

/-- Product of the distinct linear factors indexed by a row set. -/
def denominator (a : I → F) (s : Finset I) : F[X] :=
  ∏ i ∈ s, (X-C (a i))

/-- Numerator of the simple-pole sum with a linear twist. -/
def fraction (a c : I → F) (l : F) : F[X] :=
  C l * X * denominator a univ + ∑ i, C (c i) * denominator a (univ.erase i)

omit [Fintype I] in
/-- Each denominator factor increases the degree by at most one. -/
theorem deg_den (a : I → F) (s : Finset I) : (denominator a s).natDegree ≤ s.card := by
  apply (natDegree_prod_le s (fun i ↦ X-C (a i))).trans
  exact (sum_congr (Eq.refl s) (fun i _ ↦ natDegree_X_sub_C (a i))).le.trans (by simp)

/-- The linear twist costs one additional degree. -/
theorem deg_frac (a c : I → F) (l : F) :
    (fraction a c l).natDegree ≤ Fintype.card I+1 := by
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · refine natDegree_mul_le.trans ?_
    have u := (natDegree_C_mul_le l X).trans (natDegree_X.le)
    have v := deg_den a univ
    rw [card_univ] at v
    omega
  · refine natDegree_sum_le_of_forall_le _ _ fun i _ ↦ ?_
    exact (natDegree_C_mul_le _ _).trans ((deg_den a _).trans
      ((card_le_univ _).trans (Nat.le_succ _)))

omit [Fintype I] in
/-- The common denominator is nonzero as a polynomial. -/
theorem den_ne (a : I → F) (s : Finset I) : denominator a s ≠ 0 :=
  prod_ne_zero_iff.mpr (fun _ _ ↦ X_sub_C_ne_zero _)

/-- Isolate the factor at a specified pole. -/
theorem den_split (a : I → F) (i : I) :
    (X-C (a i))*denominator a (univ.erase i) = denominator a univ :=
  mul_prod_erase _ _ (mem_univ i)

/-- The common denominator vanishes at every candidate pole. -/
theorem den_vanish (a : I → F) (i : I) : eval (a i) (denominator a univ) = 0 := by
  rw [←den_split a i,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul]

/-- The remaining factors are units at a distinct pole. -/
theorem residue {a : I → F} (hi : Function.Injective a) (i : I) :
    eval (a i) (denominator a (univ.erase i)) ≠ 0 := by
  rw [denominator,eval_prod]
  apply prod_ne_zero_iff.mpr
  intro j hj
  rw [eval_sub,eval_X,eval_C]
  exact sub_ne_zero.mpr (fun e ↦ (mem_erase.mp hj).1 (hi e.symm))

/-- The order of the powered denominator at a simple pole is exact. -/
theorem denominator_order {a : I → F} (hi : Function.Injective a) (i : I) (k : ℕ) :
    rootMultiplicity (a i) ((denominator a univ)^k) = k := by
  have u : eval (a i) (denominator a (univ.erase i)^k) ≠ 0 := by
    rw [eval_pow]
    exact pow_ne_zero _ (residue hi i)
  have b := pow_ne_zero k (den_ne a univ)
  rw [←den_split a i,mul_pow] at b ⊢
  rw [rootMultiplicity_mul b,rootMultiplicity_X_sub_C_pow,rootMultiplicity_eq_zero u,add_zero]

/-- A single nonzero residue suffices, even if other poles cancel. -/
theorem frac_pole {a c : I → F} (hi : Function.Injective a) {i : I} (hc : c i ≠ 0)
    (l : F) : eval (a i) (fraction a c l) ≠ 0 := by
  rw [fraction,eval_add,eval_mul,den_vanish,mul_zero,zero_add,eval_finsetSum,
    sum_eq_single i,eval_mul,eval_C]
  · exact mul_ne_zero hc (residue hi i)
  · intro j _ ne
    rw [eval_mul,denominator,eval_prod,
      prod_eq_zero (i:=i) (by simp [ne.symm]) (by simp),mul_zero]
  · simp

/-- Recover the rational sum away from the listed points. -/
theorem frac_eval [CharP F 2] (a c : I → F) (l x : F)
    (nz : eval x (denominator a univ) ≠ 0) :
    eval x (fraction a c l) / eval x (denominator a univ) =
      (∑ i, c i * (1/(a i+x))) + l*x := by
  rw [fraction,eval_add,eval_mul,eval_mul,eval_C,eval_X,eval_finsetSum,add_div,
    mul_div_cancel_right₀ _ nz,add_comm,sum_div]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [eval_mul,eval_C]
  have dx : eval x (denominator a univ) =
      (a i+x) * eval x (denominator a (univ.erase i)) := by
    rw [←den_split a i,eval_mul,eval_sub,eval_X,eval_C,CharTwo.sub_eq_add,add_comm]
  rw [div_eq_iff nz]
  rw [dx] at nz ⊢
  have ne := left_ne_zero_of_mul nz
  field_simp

end Branching.Program.PoleEstimate
end

noncomputable section
namespace Branching.Program.PoleEstimate
open Polynomial Finset
open scoped Classical
variable {F : Type} [Field F]

open TraceBias TraceBias.Block
variable [CharP F 2] [Fintype F] {I : Type} [Fintype I] {m : ℕ}

/-- Absolute trace with a linear twist, using zero for the inverse of zero. -/
def testBitAt (m : ℕ) (a c : I → F) (l x : F) :=
  tr m ((∑ i, c i * (1/(a i+x))) + l*x)

/-- Bound either trace fiber, counting every listed pole in its favor. -/
theorem trace_count (per : ∀ z : F, z^(2^(m+1)) = z) {a c : I → F}
    (hi : Function.Injective a) (hc : c ≠ 0)
    (small : (4096*Fintype.card I)^2 ≤ 2^(m+1)) (l : F) (b : Bool) :
    128 * (univ.filter fun x ↦ testBitAt (m+1) a c l x = b).card ≤ 129*2^m := by
  obtain ⟨i,ci⟩ : ∃ i, c i ≠ 0 := by
    by_contra! bad
    exact hc (funext bad)
  let D := denominator a univ
  let P := fraction a c l
  let s := univ.filter (fun x ↦ testBitAt (m+1) a c l x = b)
  let good := s.filter (fun x ↦ D.eval x ≠ 0)
  have hp : 1 ≤ Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
  have dd : D.natDegree ≤ Fintype.card I := by simpa using deg_den a univ
  have d := den_ne a univ
  let e : F := TraceBias.value b
  have nz (x) (h : x ∈ good) : D.eval x ≠ 0 := (mem_filter.mp h).2
  have rt (x) (h : x ∈ good) : eval x (numerator P D m e) = 0 := by
    have eq := (mem_filter.mp (mem_filter.mp h).1).2
    have r := tr_value per ((∑ j, c j * (1/(a j+x))) + l*x)
    rw [Weighted.trace,BinaryRank.sum_tot] at r
    rw [value_off (nz x h),show P = fraction a c l by rfl,
      show D = denominator a univ by rfl,frac_eval a c l x (nz x h),←r]
    change (TraceBias.value (testBitAt (m+1) a c l x) + e) * _ = _
    rw [eq,show TraceBias.value b = e by rfl,CharTwo.add_self_eq_zero,zero_mul]
  have upper := count_zeros per hp small dd (deg_frac a c l) d
    (den_vanish a i) (denominator_order hi i _) (frac_pole hi ci l) e good nz rt
  have h : s ⊆ good ∪ D.roots.toFinset := by
    intro x hx
    by_cases t : D.eval x = 0
    · exact mem_union_right _ (Multiset.mem_toFinset.mpr ((mem_roots d).mpr t))
    exact mem_union_left _ (mem_filter.mpr ⟨hx,t⟩)
  have u := ((card_le_card h).trans (card_union_le _ _)).trans
    (Nat.add_le_add_left (D.roots.toFinset_card_le.trans ((card_roots' _).trans dd)) _)
  exact (Nat.mul_le_mul_left 128 u).trans upper

/-- Uniform signed character sum for all linear twists and nonzero residue vectors. -/
theorem trace_bound (per : ∀ z : F, z^(2^(m+1)) = z) (size : Fintype.card F = 2^(m+1))
    {a c : I → F} (hi : Function.Injective a) (hc : c ≠ 0)
    (small : (4096*Fintype.card I)^2 ≤ 2^(m+1)) (l : F) :
    |∑ x, if testBitAt (m+1) a c l x then (-1:ℝ) else 1| ≤ (2:ℝ)^(m+1) / 128 := by
  let p (x : F) := testBitAt (m+1) a c l x = true
  have s : (univ.filter p).card + (univ.filter fun x ↦ ¬p x).card = 2^(m+1) := by
    rw [card_filter_add_card_filter_not,card_univ,size]
  have x := trace_count per hi hc small l true
  have y := trace_count per hi hc small l false
  have eq : univ.filter (fun x ↦ testBitAt (m+1) a c l x = false) =
      univ.filter (fun x ↦ ¬p x) := by ext x; simp [p]
  rw [eq] at y
  change 128*(univ.filter p).card ≤ _ at x
  change |∑ i, if p i then (-1:ℝ) else 1| ≤ _
  rw [sum_ite,sum_const,sum_const]
  simp only [nsmul_eq_mul,mul_one,mul_neg_one]
  rw [pow_succ] at s ⊢
  apply abs_le.mpr
  have x' : 128*((univ.filter p).card : ℝ) ≤ 129*2^m := by exact_mod_cast x
  have y' : 128*((univ.filter fun x ↦ ¬p x).card : ℝ) ≤ 129*2^m := by exact_mod_cast y
  have s' : ((univ.filter p).card : ℝ) + (univ.filter fun x ↦ ¬p x).card =
      2^m * 2 := by exact_mod_cast s
  constructor <;> linarith only [x',y',s']

end Branching.Program.PoleEstimate
end

noncomputable section
namespace Branching.Program.SparseRows
open Branching.TraceBias Branching.TraceBias.Block Witness Family Family.Canonical
open Family.Formula UnitRow LinearSlice Finset
open scoped Classical
attribute [local instance] Canonical.irr Canonical.charTwo
variable {N : ℕ}

/-- Apply the simple-pole estimate to the canonical coordinate table. -/
theorem complete_sum (r : ℕ) (hr : (4096*r)^2 ≤ 2^degree N) : twistBound N r := by
  intro ft A _ ha c nc l
  let a : ↥A → K N := fun i ↦ (table N).point i.val
  have hi : Function.Injective a := (table N).inj.comp Subtype.val_injective
  have card : Fintype.card (K N) = 2^degree N := by
    rw [← Nat.card_eq_fintype_card, order_field]
  have small : (4096*Fintype.card (↥A))^2 ≤ 2^degree N := by
    rw [Fintype.card_coe]
    exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ ha) _).trans hr
  have e (x : K N) : simplePoles c x * wave l x =
      if PoleEstimate.testBitAt (degree N) a c l x then (-1:ℝ) else 1 := by
    unfold simplePoles wave character PoleEstimate.testBitAt
    rw [tr_add (periodic N)]
    dsimp only [a]
    cases tr (degree N) (∑ i, c i * (1 / ((table N).point i.val + x))) <;>
      cases tr (degree N) (l*x) <;> norm_num
  simp_rw [e]
  exact PoleEstimate.trace_bound (m:=(N-1).log2) (periodic N) card hi nc small l

/-- One acyclic deterministic graph realizes the volume formula at every admissible radius.
The large starting length is used in support counting and in the normalization
by the target probability. The evaluator itself exists once N/5 is at least 4096. -/
theorem fast_inputs (hn : 2^1400 ≤ N) (b : Bool) :
    ∃ (Q : Type) (_inst : Fintype Q) (G : Graph (Fin N) Q) (ρ : Q → ℕ),
      (∀ a l d, G.edge a l d → ρ d < ρ a) ∧ Fintype.card Q ≤ 4096*N^4 ∧
      (∀ (x : Bits (Fin N)) a d e l r, G.edge a l d → G.edge a r e →
        (∀ u ∈ l, x u.1 = u.2) → (∀ u ∈ r, x u.1 = u.2) → l = r ∧ d = e) ∧
      (∀ x, G.Accepts x ↔ quartic N x = b) ∧
      (∀ x T, G.Short T x ↔ quartic N x = b ∧ N/5 + weightY x * (N-N/5) ≤ T) ∧
      (fiber N b).Nonempty ∧
      ∀ r, (4096*r)^2 ≤ 2^degree N →
        |(2:ℝ)^(N/5) * (Time.quick G b (N/5+r*(N-N/5))).card / (fiber N b).card -
          volume N r b| ≤ 1/2^(N/2^601) :=
  sparse_distribution hn b (fun r hr ↦ complete_sum r hr)
end Branching.Program.SparseRows
end

/-! ## From a signed rectangle to a bound for every error exponent -/

noncomputable section
namespace Branching.Program.Columns
open Branching TraceBias TraceBias.Block TraceBias.Cube Sample Witness Finset
open scoped Classical
variable {K I : Type}

/-- Impose independent flip tests one at a time, leaving the signed mean unchanged. -/
theorem restrict_mean (xs : List K) (f : Bits K → ℚ) (a : I → K) (ha : ∀ i, a i ∈ xs)
    (t : I → Bits K → Prop) (inv : ∀ i j x, t i (Cube.flip (a j) x) ↔ t i x)
    (neg : ∀ j x, ¬ t j x → f (Cube.flip (a j) x) = -f x) (s : Finset I) :
    law xs f = law xs (fun x ↦ if ∀ i ∈ s, t i x then f x else 0) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s _ ih =>
    let g (x : Bits K) := if ∀ i ∈ s, t i x then f x else 0
    let h (x : Bits K) := if ∀ i ∈ insert j s, t i x then f x else 0
    let d := Cube.flip (a j)
    have e : (fun x ↦ g x + g (d x)) = (fun x ↦ h x + h (d x)) := by
      funext x
      simp only [h,g,d,inv,Finset.forall_mem_insert]
      by_cases b : t j x
      · simp [b]
      simp [b,neg j x b]
      split <;> simp_all
    have y := congrArg (law xs).eval e
    rw [Mass.add,Mass.add,preserves xs (a j) (ha j) g,preserves xs (a j) (ha j) h] at y
    rw [ih]
    change law xs g = law xs h
    linarith

/-- A mass commutes with finite summation. -/
theorem sum_mean (μ : Mass K) (f : I → K → ℚ) (s : Finset I) :
    μ (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, μ (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [Mass.zero]
  | @insert j s h ih => simp only [sum_insert h,Mass.add,ih]

end Branching.Program.Columns
end

noncomputable section
namespace Branching.Program.Columns
open Branching TraceBias TraceBias.Block TraceBias.Cube Sample Witness Finset
open scoped Classical
variable {K I : Type} [Field K] [CharP K 2] [Fintype I] {m : ℕ}

/-- Residues of a character indexed by a binary mask. -/
def residue (w : I → K) (f : Bits I) (i : I) : K := if f i then w i else 0

/-- Trace of the sum of the selected coordinates. -/
def phase (m : ℕ) (w : I → K) (f : Bits I) (p : I → K) :=
  tr m (∑ i, residue w f i * p i)

/-- Changing one mask bit adds one row test to the phase. -/
theorem switch (per : ∀ x : K, x^(2^m) = x) (w p : I → K) (f : Bits I) (j : I) :
    phase m w (Cube.flip j f) p = (phase m w f p ^^ tr m (w j * p j)) := by
  have eq (i : I) : residue w (Cube.flip j f) i * p i =
      residue w f i * p i + if i = j then w j * p j else 0 := by
    by_cases h : i = j
    · subst i
      cases e : f j <;> simp [residue,Cube.flip,e,CharTwo.add_self_eq_zero]
    simp [residue,Cube.flip,h]
  simp only [phase,eq,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,tr_add per]

/-- Orthogonality expresses the event of simultaneous cancellation as a mask sum. -/
theorem character_sum [DecidableEq I] (per : ∀ x : K, x^(2^m) = x) (w p : I → K) :
    (∑ f : Bits I, Polar.sign (phase m w f p)) =
      if ∀ i, tr m (w i * p i) = false then
        ((univ : Finset (Bits I)).card : ℚ) else 0 := by
  split
  next h =>
    have vanish (f : Bits I) (s : Finset I) :
        tr m (∑ i ∈ s, residue w f i * p i) = false := by
      induction s using Finset.induction_on with
      | empty => rw [sum_empty,tr_zero per]
      | @insert i s hi ih =>
        rw [sum_insert hi,tr_add per,ih]
        cases e : f i <;> simp [residue,e,tr_zero per,h]
    simp [phase,vanish,Polar.sign]
  next h =>
    push Not at h
    obtain ⟨i,hi⟩ := h
    let g (f : Bits I) := Polar.sign (phase m w f p)
    have t : ∑ f, g (Cube.flip i f) = ∑ f, g f :=
      Equiv.sum_comp (Equiv.mk _ _ (Cube.flip_flip i) (Cube.flip_flip i)) g
    have q (f : Bits I) : g (Cube.flip i f) = -g f := by
      unfold g
      rw [switch per,Bool.eq_true_of_not_eq_false hi,Polar.sign_mul]
      simp [Polar.sign]
    simp_rw [q,sum_neg_distrib] at t
    change ∑ f, g f = 0
    linarith
end Branching.Program.Columns
end

noncomputable section
namespace Branching.Program.Columns
open Branching TraceBias TraceBias.Block TraceBias.Cube Sample Witness Finset
open scoped Classical
variable {K I : Type} [Field K] [CharP K 2] [Fintype I] {m : ℕ}

/-- Column test for membership in the left kernel. -/
def vanishes (m : ℕ) (a w : I → K) (f : Bits I) (k : K) : Prop :=
  phase m w f (fun i ↦ 1/(a i+k)) = false

/-- A sampled column with nonzero trace cancels the whole character average. -/
theorem column_mean (P : Parts K) (per : ∀ x : K, x^(2^m) = x) (a w : I → K)
    (f : Bits I) {z : List K} (hz : z.Sublist P.z) :
    (law P.all fun x ↦ Polar.sign (phase m w f (fun i ↦ poles P.z x (a i)))) ≤
      if ∀ k ∈ z.toFinset, vanishes m a w f k then 1 else 0 := by
  split
  · apply (law_avg _).bound
    intro x
    unfold Polar.sign
    split <;> norm_num
  next h =>
    push Not at h
    obtain ⟨k,mem,fail⟩ := h
    have hk := hz.subset (List.mem_toFinset.mp mem)
    have t : phase m w f (fun i ↦ 1/(a i+k)) = true := Bool.eq_true_of_not_eq_false fail
    let g (x : Bits K) := Polar.sign (phase m w f (fun i ↦ poles P.z x (a i)))
    have neg (x : Bits K) : g (Cube.flip k x) = -1 * g x := by
      have u (i : I) : poles P.z (Cube.flip k x) (a i) =
          poles P.z x (a i) + 1/(a i+k) := by
        rw [show Cube.flip k x = UnitRow.flip k x by
          ext i
          by_cases b : i = k <;> simp [UnitRow.flip,Cube.flip,b]]
        exact UnitRow.change_pole (fun t : K ↦ t) (a i) k x P.hz hk
      unfold g phase
      unfold phase at t
      simp only [u,mul_add,sum_add_distrib,tr_add per,t,Polar.sign_mul]
      rw [mul_comm]
      rfl
    have e := preserves P.all k (P.az hk) g
    simp_rw [neg,Mass.scale] at e
    change law P.all g ≤ 0
    linarith
end Branching.Program.Columns
end

noncomputable section
namespace Branching.Program.Columns
open Branching TraceBias TraceBias.Block TraceBias.Cube Sample Witness Finset
open scoped Classical
variable {K I : Type} [Field K] [CharP K 2] [Fintype I] {m : ℕ}

/-- Flipping an active row preserves all the gates. Its only effect is the row sign. -/
theorem row_average [DecidableEq I] (P : Parts K) (per : ∀ x : K, x^(2^m) = x)
    (a : I → K) (r : P.Four) (w : I → K) (hw : ∀ i, w i = Pole.weight (P.dx r) (P.dy r) (a i))
    (b : Bool) {y z : List K} (hy : y.Sublist P.y) (ha : ∀ i, a i ∈ y)
    {G : Bits K → Bool} (blind : Blind (y++z) G) (hz : z.Sublist P.z) :
    ((univ : Finset (Bits I)).card:ℚ) * signed_rectangle P b r m G ≤
      (univ.filter fun f ↦ ∀ k ∈ z.toFinset, vanishes m a w f k).card := by
  let g (x : Bits K) := Leaf.bit (gates P G r x) * P.product m r x
  let t (i : I) (x : Bits K) := tr m (w i * poles P.z x (a i)) = false
  have mem (i : I) := hy.subset (ha i)
  have eq (j : I) (x : Bits K) : poles P.z (Cube.flip (a j) x) = poles P.z x := by
    funext k
    unfold poles linear
    congr 1
    apply List.map_congr_left
    intro i hi
    have h : i ≠ a j := fun e ↦ P.yz (a j) (mem j) (e ▸ hi)
    simp [Cube.flip,h]
  have inv (i j : I) (x : Bits K) : t i (Cube.flip (a j) x) ↔ t i x := by
    simp only [t,eq]
  have neg (j : I) (x : Bits K) (h : ¬t j x) : g (Cube.flip (a j) x) = -g x := by
    have e (u v : P.Dir) : G (P.shifted u v (Cube.flip (a j) x)) = G (P.shifted u v x) := by
      apply blind
      intro i hi
      have neq : i ≠ a j := by rintro rfl; exact hi (List.mem_append_left z (ha j))
      simp only [Parts.shifted,turnList,Cube.flip,ite_eq_right neq]
    have fail := Bool.eq_true_of_not_eq_false h
    rw [hw] at fail
    simp only [g,gates,e,P.product_eq per,Parts.interaction,eq,tr_dot per]
    rw [dot_on P.y P.hy _ _ _ (mem j),fail,Polar.sign_mul]
    simp [Polar.sign]
  have h : signed_rectangle P b r m G = law P.all g := by
    simp only [signed_rectangle,four_eq,g]
  rw [h,restrict_mean P.all g a (fun i ↦ P.ay (mem i)) t inv neg univ,← Mass.scale]
  let E (f : Bits I) (x : Bits K) := Polar.sign (phase m w f (fun i ↦ poles P.z x (a i)))
  refine le_trans ((law P.all).mono _ (fun x ↦ ∑ f, E f x) ?_) ?_
  · intro x
    unfold E
    rw [character_sum per]
    simp only [mem_univ,forall_const,t]
    split
    · have ub : g x ≤ 1 := by
        unfold g
        rw [P.product_eq per]
        unfold Leaf.bit Polar.sign
        split_ifs <;> norm_num
      exact (mul_le_mul_of_nonneg_left ub (by positivity)).trans_eq (mul_one _)
    · simp
  rw [sum_mean]
  have bnd := Finset.sum_le_sum (s:=univ) (fun i _ ↦ column_mean P per a w i hz)
  refine bnd.trans ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
end Branching.Program.Columns
end

noncomputable section
namespace Branching.Program.Columns
open Branching TraceBias TraceBias.Block TraceBias.Cube Sample Witness Finset
open scoped Classical
variable {K I : Type}

/-- The order of a sublist of a duplicate-free list is determined by the ambient list. -/
theorem ordered {l z : List K} (nd : l.Nodup) (sub : z.Sublist l) :
    l.filter (fun i ↦ decide (i ∈ z.toFinset)) = z := by
  let p := fun i ↦ decide (i ∈ z.toFinset)
  have h := sub.filter p
  rw [List.filter_eq_self.mpr (show ∀ i ∈ z, p i = true by simp [p])] at h
  have t : (l.filter p).toFinset = z.toFinset := by
    ext i
    simp [p]
    exact fun e ↦ sub.subset e
  symm
  apply h.eq_of_length
  rw [← List.toFinset_card_of_nodup (List.filter_sublist.nodup nd),t,
    List.toFinset_card_of_nodup (sub.nodup nd)]

/-- Replace ordered samples by subsets of the same size without a factorial factor. -/
theorem ordered_sum {l : List K} (nd : l.Nodup) (u : ℕ) (f : Finset K → ℚ) :
    ∑ z ∈ (choices l u).toFinset, f z.toFinset =
      ∑ B ∈ l.toFinset.powersetCard u, f B := by
  have sub {z} (h : z ∈ (choices l u).toFinset) :=
    mem_choices.mp (List.mem_toFinset.mp h)
  refine sum_bij (fun z _ ↦ z.toFinset) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro z h
    rw [mem_powersetCard,List.toFinset_card_of_nodup ((sub h).1.nodup nd)]
    exact ⟨fun _ e ↦ List.mem_toFinset.mpr ((sub h).1.subset (List.mem_toFinset.mp e)),
      (sub h).2⟩
  · intro a ha b hb h
    rw [← ordered nd (sub ha).1,h,ordered nd (sub hb).1]
  · intro b h
    obtain ⟨hb,sz⟩ := mem_powersetCard.mp h
    let z := l.filter (fun i ↦ decide (i ∈ b))
    have e : z.toFinset = b := by
      ext i
      simp [z]
      exact fun hi ↦ List.mem_toFinset.mp (hb hi)
    refine ⟨z,List.mem_toFinset.mpr (mem_choices.mpr ⟨List.filter_sublist,?_⟩),e⟩
    rw [← List.toFinset_card_of_nodup (List.filter_sublist.nodup nd),e,sz]

end Branching.Program.Columns
end

noncomputable section
namespace Branching.Program.Columns
open Branching TraceBias TraceBias.Block TraceBias.Cube Sample Witness Finset
open scoped Classical
variable {K I : Type} [Field K] [CharP K 2] [Fintype I] {m : ℕ}

/-- Two distinct masks give a nonzero rational phase with a simple pole. -/
theorem separated [Fintype K] (per : ∀ x : K, x^(2^(m+1)) = x)
    (size : Fintype.card K = 2^(m+1)) {a w : I → K} (hi : Function.Injective a)
    (hw : ∀ i, w i ≠ 0) (small : (4096*Fintype.card I)^2 ≤ 2^(m+1))
    (f g : Bits I) (ne : f ≠ g) :
    ∑ x, (if vanishes (m+1) a w f x then (1:ℝ) else -1) *
      (if vanishes (m+1) a w g x then (1:ℝ) else -1) ≤ Fintype.card K / (128:ℝ) := by
  let c (i : I) := residue w f i + residue w g i
  have nz : c ≠ 0 := by
    intro h
    apply ne
    funext i
    have e := congrFun h i
    cases u : f i <;> cases v : g i <;> first | rfl | simp [c,residue,u,v,hw] at e
  have t := le_trans (le_abs_self _) (PoleEstimate.trace_bound per size hi nz small 0)
  rw [size,Nat.cast_pow,Nat.cast_ofNat]
  refine le_trans (le_of_eq (sum_congr rfl ?_)) t
  intro x _
  simp only [PoleEstimate.testBitAt,c,add_mul,sum_add_distrib,zero_mul,add_zero,
    tr_add per,vanishes,phase]
  cases tr (m+1) (∑ i, residue w f i * (1 / (a i + x))) <;>
    cases tr (m+1) (∑ i, residue w g i * (1 / (a i + x))) <;> norm_num

/-- A good rectangle leaves at least 64J live row coordinates. -/
theorem active (P : Parts K) {y : List K} (hy : y.Sublist P.y) {s j : ℕ}
    (len : y.length = 2048*j) (hs : 2*s ≤ j) (r : P.Four) (h : sized P s r)
    (hr : P.Good r) :
    ∃ a : Fin (64*j) → K, Function.Injective a ∧ (∀ i, a i ∈ y) ∧
      ∀ i, Pole.weight (P.dx r) (P.dy r) (a i) ≠ 0 := by
  have sep (x : K) (hx : x ∈ y) : x ∉ P.dx r ∧ x ∉ P.dy r := by
    have out (u : P.Dir) : x ∉ u.val :=
      fun h ↦ P.yu x (hy.subset hx) (u.property.subset h)
    exact ⟨Pole.delta_out (out _) (out _),Pole.delta_out (out _) (out _)⟩
  obtain ⟨v,hv,good,lenv⟩ := Pole.live_rows (P.dx r) (P.dy r) y
    (Pole.delta_nodup _ _ (r.2.2.property.nodup P.hu))
    (Pole.delta_nodup _ _ (r.1.2.property.nodup P.hu)) hr.1 hr.2.1 hr.2.2 (hy.nodup P.hy) sep
  have x : (P.dx r).length ≤ 2*s := by
    refine Nat.le_trans (Pole.delta_length _ _) ?_
    rw [h.2.2.1,h.2.2.2]
    omega
  have q : (P.dy r).length ≤ 2*s := by
    refine Nat.le_trans (Pole.delta_length _ _) ?_
    rw [h.1,h.2.1]
    omega
  let k (i : Fin (64*j)) : Fin v.length := ⟨i.val,by omega⟩
  refine ⟨fun i ↦ v.get (k i),?_,fun i ↦ hv.subset (v.get_mem _),fun i ↦ good _ (v.get_mem _)⟩
  intro i j h
  exact Fin.ext (congrArg (@Fin.val v.length) ((hv.nodup (hy.nodup P.hy)).get_inj_iff.mp h))
end Branching.Program.Columns
end

noncomputable section
namespace Branching.Program.Columns
open Branching TraceBias TraceBias.Block TraceBias.Cube Sample Witness Finset
open scoped Classical
variable {K I : Type} [Field K] [CharP K 2] [Fintype I] {m : ℕ}

/-- Express an unnormalized sample count by summing over its support. -/
theorem support_sum {X : Type} [DecidableEq X] {l : List X} (nd : l.Nodup) (f : X → ℚ) :
    Mass.count l f = ∑ z ∈ l.toFinset, f z := by
  induction l with
  | nil => simp [Mass.count_nil]
  | cons a l ih =>
    obtain ⟨ha,h⟩ := List.nodup_cons.mp nd
    rw [Mass.count_cons,ih h,List.toFinset_cons,sum_insert (by simpa)]

/-- The canonical trace bound rules out a large signed average for every residual gate. -/
theorem sample_bound [Fintype K] (P : Parts K)
    (per : ∀ x : K, x^(2^(m+1)) = x) (size : Fintype.card K = 2^(m+1))
    {j : ℕ} (jp : 2 ≤ j) (small : (2^18*j)^2 ≤ 2^(m+1))
    (pool : Fintype.card K ≤ 16*P.z.length) : ¬ ColumnExcess P (m+1) j := by
  rintro ⟨s,b,r,y,G,hz,hs,hr,h,hy,len,blind,ex⟩
  obtain ⟨a,hi,ha,hw⟩ := active P hy len hs r h hr
  let w (i : Fin (64*j)) := Pole.weight (P.dx r) (P.dy r) (a i)
  let u : Finset (Bits (Fin (64*j))) := univ
  let v := P.z.toFinset
  let good := vanishes (m+1) a w
  let f (i : Bits (Fin (64*j))) (x : K) := if good i x then (1:ℝ) else -1
  let cnt (B : Finset K) := (u.filter fun i ↦ ∀ k ∈ B, good i k).card
  have card : u.card = 2^(64*j) := by
    simp [u,Bits]
  have z : v.card = P.z.length := List.toFinset_card_of_nodup P.hz
  have sz : (4096*Fintype.card (Fin (64*j)))^2 ≤ 2^(m+1) := by
    rw [Fintype.card_fin,← mul_assoc]
    exact small
  have est : 2^(32*j) * (∑ B ∈ v.powersetCard (2048*j), cnt B) ≤
      u.card * v.card.choose (2048*j) :=
    ColumnSampling.kernel_bound u v f good jp card (by omega) (by rwa [z])
      (fun _ _ _ ↦ rfl) (fun i _ l _ ne ↦ separated per size hi hw sz i l ne)
  let l := choices P.z (2048*j)
  have nd : l.Nodup := choices_nodup P.hz _
  have eq : Mass.size l = v.card.choose (2048*j) := by
    unfold Mass.size
    rw [support_sum nd]
    unfold l
    rw [ordered_sum P.hz (2048*j) (fun _ ↦ 1),sum_const,card_powersetCard]
    simp [v]
  have pos : (0:ℚ) < Mass.size l := by
    rw [eq]
    exact_mod_cast Nat.choose_pos (by omega)
  have up : (u.card:ℚ) * Mass.count l (fun z ↦ signed_rectangle P b r (m+1) (G z)) ≤
      ∑ B ∈ v.powersetCard (2048*j), (cnt B:ℚ) := by
    rw [support_sum nd]
    unfold l
    rw [mul_sum,← ordered_sum P.hz (2048*j) (fun B ↦ (cnt B:ℚ))]
    refine Finset.sum_le_sum (s:=(choices P.z (2048*j)).toFinset) ?_
    intro z h
    have hh := row_average P per a r w (fun _ ↦ rfl) b hy ha (blind z)
      (mem_choices.mp (List.mem_toFinset.mp h)).1
    unfold cnt u good
    apply le_trans hh
    apply le_of_eq
    congr 2
    ext i
    simp only [mem_filter,mem_univ,true_and]
  have tot : (2:ℚ)^(32*j) * (∑ B ∈ v.powersetCard (2048*j), (cnt B:ℚ)) ≤
      u.card * Mass.size l := by rw [eq]; exact_mod_cast est
  have ub := (mul_le_mul_of_nonneg_left up (by positivity : (0:ℚ) ≤ 2^(32*j))).trans tot
  apply (not_le.mpr ex)
  rw [draw, Mass.uniform_eval,Dyadic.tiny,Dyadic.big]
  have pu : (0:ℚ) < u.card := by rw [card]; positivity
  change (Mass.size l)⁻¹ * Mass.count l _ ≤ _
  rw [inv_mul_le_iff₀ pos,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ pu
  linarith only [ub]
end Branching.Program.Columns
end

noncomputable section
namespace Branching.Program.SuperlinearTime
open Branching.Program Family Family.Canonical Strong Witness Witness.Graph
open scoped Classical
attribute [local instance] Canonical.irr Canonical.charTwo
set_option exponentiation.threshold 400

/-- The canonical table admits no exceptional rectangle, at any length. -/
theorem no_excess (N : ℕ) : ¬ excess N := by
  rintro ⟨J,jp,small,ex⟩
  have ge : 5 ≤ N := by
    by_contra! e
    have b : (2^18*2)^2 ≤ (2^18*J)^2 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_left _ jp) 2
    have h : 2^degree N ≤ 4 := by interval_cases N <;> decide
    omega
  let := Nat.finite_of_card_ne_zero (by rw [order_field]; positivity : Nat.card (K N) ≠ 0)
  let := Fintype.ofFinite (K N)
  have card : Fintype.card (K N) = 2^degree N := by
    rw [← Nat.card_eq_fintype_card,order_field]
  exact Columns.sample_bound (m:=(N-1).log2) (table N).parts (UnitRow.periodic N)
    card jp small (by rw [card,Chart.right_count]; exact Family.room ge) ex

/-- All error budgets, for an arbitrary nonempty set of short correct inputs.
    Here B is D in the paper, and budgetRatio is D divided by S plus the deficit plus two.
The two-color argument gives rootRate x = sqrt(log x) / log(log x).
The absolute loss comes from the scale inversion and rounding in deadline_alternative. -/
theorem full_budget :
    ∃ R₀ : ℝ, ∀ {N B T : ℕ} {Q : Type} [Fintype Q] (G : Graph (Fin N) Q)
      (b : Bool) (S : ℝ), B ≤ N → (Fintype.card Q : ℝ) ≤ (2:ℝ)^S →
      ((events (fun x ↦ G.Short T x ∧ quartic N x ≠ b)).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-B) →
      ∀ L : Finset (Fin N → Bool), L.Nonempty →
      (∀ x ∈ L, quartic N x = b ∧ G.Short T x) → R₀ ≤ budgetRatio N B S L.card →
      (N:ℝ) * rootRate (budgetRatio N B S L.card) / 2^301 ≤ T := by
  obtain ⟨r,h⟩ := deadline_alternative
  refine ⟨r,?_⟩
  intro N B T Q fq G b S cap sz err L ne ok large
  exact (h G b S cap sz err L ne ok large).resolve_right (no_excess N)

end Branching.Program.SuperlinearTime
end

/-! ## Trace-matrix moments and tagged returns -/

noncomputable section
namespace Branching.ThreeReturns
open Branching TraceBias TraceBias.Block TraceBias.Cube Finset Real
open scoped Classical
variable {Z K : Type} [Fintype Z] {n : ℕ}

/-- Counting measure used for row translations. -/
def counting (Z : Type) [Fintype Z] : Mass Z where
  eval f := ∑ z, f z
  add _ _ := sum_add_distrib
  scale _ _ := (mul_sum ..).symm
  mono _ _ h := sum_le_sum fun i _ ↦ h i

/-- A map preserving all rational sums is a permutation. -/
theorem permutation (u : Z → Z) (h : Preserves (counting Z) u) :
    Function.Bijective u := by
  apply Finite.surjective_iff_bijective.mp
  intro y
  by_contra e
  push Not at e
  have p := h (fun t ↦ if t = y then 1 else 0)
  simp [counting,e] at p

/-- Exponential moment of a fair sign. -/
theorem exp_pair (x : ℝ) : exp x + exp (-x) ≤ 2*exp (x^2) := by
  rcases le_or_gt |x| 1 with h | h
  · have a := (abs_le.mp (abs_exp_sub_one_sub_id_le h)).2
    have b := (abs_le.mp (abs_exp_sub_one_sub_id_le (x:=-x) (by rwa [abs_neg]))).2
    linarith only [a,b,Real.add_one_le_exp (x^2)]
  have a : |x| ≤ x^2 := by nlinarith [sq_abs x]
  rw [two_mul]
  exact add_le_add (exp_le_exp.mpr ((le_abs_self x).trans a))
    (exp_le_exp.mpr ((neg_le_abs x).trans a))

/-- Encode a parity test as a real character. -/
def parity (b : Bool) : ℝ := if b then -1 else 1

end Branching.ThreeReturns
end

noncomputable section
namespace Branching.ThreeReturns
open Branching TraceBias TraceBias.Block TraceBias.Cube Finset Real
open scoped Classical
variable {Z K : Type} [Fintype Z] {n : ℕ}

/-- Upper triangular pivot actions suffice for a bound on the exponential moment. -/
theorem pivot_moment (h : Z → Fin n → Bool) (v : Bias.Toggles (counting Z) h) (x : ℝ) :
    (∑ z, exp (x*(∑ i, parity (h z i)) - n*x^2)) ≤ Fintype.card Z := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨u,hu,e,t⟩ := v 0
    let g := Equiv.ofBijective u (permutation u hu)
    let f (z : Z) := exp (x * (∑ i, parity (h z i)) - (↑(n+1):ℝ)*x^2)
    let b (z : Z) := exp (x * (∑ i : Fin n, parity (h z i.succ)) - n*x^2)
    have p (z : Z) : f z + f (g z) ≤ 2*b z := by
      have en : exp (x*parity (h z 0)) + exp (x*parity (!(h z 0))) ≤ 2*exp (x^2) := by
        cases h z 0 <;> simp [parity] <;> linarith [exp_pair x]
      change f z + f (u z) ≤ _
      unfold f
      rw [Fin.sum_univ_succ,Fin.sum_univ_succ,e]
      simp only [t z _ (Fin.succ_pos _),mul_add,add_sub_assoc]
      rw [Real.exp_add,Real.exp_add,← add_mul]
      refine le_trans (mul_le_mul_of_nonneg_right en (exp_pos _).le) ?_
      rw [mul_assoc,← Real.exp_add]
      unfold b
      push_cast
      exact le_of_eq (by ring_nf)
    have a := sum_le_sum (s:=univ) fun z _ ↦ p z
    rw [sum_add_distrib,Equiv.sum_comp g f,← mul_sum] at a
    have q : ∑ z, b z ≤ (Fintype.card Z : ℝ) := ih _ (Bias.toggle_tail v)
    change ∑ z, f z ≤ _
    linarith

end Branching.ThreeReturns
end

noncomputable section
namespace Branching.ThreeReturns
open Branching TraceBias TraceBias.Block TraceBias.Cube Finset Real
open scoped Classical
variable {Z K : Type} [Fintype Z] {n : ℕ}

/-- If some pivot index were repeated, one action would both fix and flip it. -/
theorem distinct [Nonempty Z] (h : Z → K → Bool) (a : Fin n → K)
    (v : Bias.Toggles (counting Z) (fun z i ↦ h z (a i))) : Function.Injective a := by
  have ne (i j : Fin n) (ij : i < j) (e : a i = a j) : False := by
    obtain ⟨u,_,p,q⟩ := v i
    obtain ⟨z⟩ := ‹Nonempty Z›
    have b := p z
    dsimp at b q
    rw [e,q z j ij] at b
    cases r : h z (a j) <;> simp [r] at b
  intro i j e
  rcases lt_trichotomy i j with u|u|u
  · exact (ne _ _ u e).elim
  · exact u
  · exact (ne _ _ u e.symm).elim

/-- Extract a group of rows with triangular translations from a trace matrix. -/
theorem group_of_rows [Nonempty Z] [Field K] [CharP K 2] {m : ℕ}
    (per : ∀ z : K, z^(2^m) = z) (h : Z → K → Bool) (w : K → K)
    (s c : Finset K) (sep : Disjoint s c) (size : s.card ≤ c.card)
    (cap : c.card ≤ 2^m)
    (move : ∀ k ∈ c, ∃ u : Z ≃ Z, ∀ z i, i ∈ s →
      h (u z) i = (h z i ^^ tr m (w i/(i+k))))
    (large : 256 * 2^m ≤ s.card * s.card)
    (nz : 2*(s.filter fun i ↦ w i = 0).card ≤ s.card) :
    ∃ b : Finset K, b ⊆ s ∧ s.card ≤ 64*b.card ∧
      ∀ x : ℝ, (∑ z, exp (x*(∑ i ∈ b, parity (h z i)) - b.card*x^2)) ≤ Fintype.card Z := by
  let r := s.filter (fun i ↦ w i ≠ 0)
  have inc : r ⊆ s := filter_subset _ _
  have count : s.card ≤ 2*r.card := by
    have t : (s.filter fun i ↦ w i = 0).card + r.card = s.card :=
      card_filter_add_card_filter_not (fun i ↦ w i = 0)
    omega
  obtain ⟨d,dc,cd⟩ := exists_subset_card_eq ((card_le_card inc).trans size)
  let B : Block K m r.card :=
    ⟨r.toList,d.toList,nodup_toList _,nodup_toList _,length_toList _,by rw [length_toList,cd],
      fun a ha hb ↦ disjoint_left.mp sep (inc (mem_toList.mp ha)) (dc (mem_toList.mp hb)),
      w,fun _ hi ↦ (mem_filter.mp (mem_toList.mp hi)).2,
      (card_le_card inc).trans (size.trans cap),by nlinarith [Nat.mul_le_mul count count],per⟩
  have act : Actions (counting Z) B.xs B.ys B.matrix h (fun _ ↦ ()) := by
    intro k hk
    obtain ⟨u,e⟩ := move k (dc (mem_toList.mp hk))
    exact ⟨u,fun f ↦ Equiv.sum_comp u f,fun _ ↦ rfl,
      fun z i hi ↦ e z i (inc (mem_toList.mp hi))⟩
  obtain ⟨a,ha,v⟩ := B.pivot_labels h act
  have inj := distinct h a v
  refine ⟨univ.image a,?_,?_,?_⟩
  · intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact inc (mem_toList.mp (ha j))
  · rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]
    omega
  · intro x
    simp only [sum_image inj.injOn,card_image_of_injective _ inj,card_univ,Fintype.card_fin]
    exact pivot_moment _ v x

end Branching.ThreeReturns
end

noncomputable section
namespace Branching.ThreeReturns
open Branching TraceBias TraceBias.Block TraceBias.Cube Finset Real
open scoped Classical
variable {Z K : Type} [Fintype Z] {n : ℕ}

/-- Combine a pivot group with the remaining rows by convexity.
The weight 1/128 is half the guaranteed fraction of pivots.
For b ≤ 63a, the quadratic cost 128a + 256(128/127)b is at most 256(a+b). -/
theorem join_groups (f g : Z → ℝ) {a b : ℕ} (size : b ≤ 63*a) (L : ℝ)
    (first : ∀ x : ℝ, (∑ z, exp (x*f z - a*x^2)) ≤ Fintype.card Z)
    (tail : ∀ x : ℝ, (∑ z, exp (x*g z - (256*b*x^2 + L*|x|))) ≤ Fintype.card Z)
    (x : ℝ) :
    (∑ z, exp (x*(g z+f z) - (256*(b+a:ℝ)*x^2 + L*|x|))) ≤ Fintype.card Z := by
  let u (z : Z) := (128*x)*f z - a*(128*x)^2
  let v (z : Z) := (128/127*x)*g z - (256*b*(128/127*x)^2 + L*|128/127*x|)
  have c : (b:ℝ) ≤ 63*a := by exact_mod_cast size
  have step (z : Z) : exp (x*(g z+f z) - (256*(b+a:ℝ)*x^2 + L*|x|)) ≤
      1/128*exp (u z) + 127/128*exp (v z) := by
    have convex := convexOn_exp.2 (Set.mem_univ (u z)) (Set.mem_univ (v z))
      (by norm_num : (0:ℝ) ≤ 1/128) (by norm_num : (0:ℝ) ≤ 127/128) (by norm_num)
    refine le_trans (exp_le_exp.mpr ?_) convex
    unfold u v
    simp only [smul_eq_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 128/127)]
    linarith only [mul_le_mul_of_nonneg_right c (_root_.sq_nonneg x),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) a) (_root_.sq_nonneg x)]
  refine le_trans (sum_le_sum (s:=univ) fun z _ ↦ step z) ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  have e : ∑ z, exp (u z) ≤ Fintype.card Z := first _
  have d : ∑ z, exp (v z) ≤ Fintype.card Z := tail _
  linarith only [e,d]

/-- Peel groups of independent rows. The estimates hold without any
independence between the groups. At most L rows are left untreated. -/
theorem peel (h : Z → K → Bool) (s : Finset K) (L : ℝ)
    (large : ∀ r ⊆ s, L < r.card →
      ∃ b : Finset K, b ⊆ r ∧ r.card ≤ 64*b.card ∧
        ∀ x : ℝ, (∑ z, exp (x*(∑ i ∈ b, parity (h z i)) - b.card*x^2)) ≤ Fintype.card Z)
    (pos : 0 ≤ L) (x : ℝ) :
    (∑ z, exp (x*(∑ i ∈ s, parity (h z i)) - (256*s.card*x^2 + L*|x|))) ≤
      Fintype.card Z := by
  induction s using Finset.strongInductionOn generalizing x with
  | _ s ih =>
    rcases le_or_gt (s.card:ℝ) L with low | high
    · calc
        _ ≤ ∑ _z : Z, (1:ℝ) := by
          refine sum_le_sum fun z _ ↦ exp_le_one_iff.mpr ?_
          have b : |∑ i ∈ s, parity (h z i)| ≤ (s.card:ℝ) := by
            refine (abs_sum_le_sum_abs _ _).trans ?_
            simp [parity,apply_ite abs]
          have u := mul_le_mul_of_nonneg_left (b.trans low) (abs_nonneg x)
          rw [← abs_mul] at u
          exact sub_nonpos.mpr ((le_abs_self _).trans (u.trans (by
            rw [mul_comm _ L]; exact le_add_of_nonneg_left (by positivity))))
        _ = _ := by simp
    obtain ⟨b,sub,card,moment⟩ := large s (Subset.refl s) high
    have bpos : 0 < s.card := by exact_mod_cast (pos.trans_lt high)
    have sub' : s \ b ⊆ s := sdiff_subset
    have eq : (s \ b).card + b.card = s.card := by
      rw [card_sdiff_of_subset sub,Nat.sub_add_cancel (card_le_card sub)]
    have lt : s \ b ⊂ s := ssubset_iff_of_subset sub' |>.mpr (by
      obtain ⟨i,hi⟩ := card_pos.mp (show 0 < b.card by omega)
      exact ⟨i,sub hi,fun h ↦ (mem_sdiff.mp h).2 hi⟩)
    have v := join_groups (fun z ↦ ∑ i ∈ b, parity (h z i))
      (fun z ↦ ∑ i ∈ s \ b, parity (h z i)) (b:=(s \ b).card) (a:=b.card)
      (by omega) L moment (fun u ↦ ih _ lt (fun r hr ↦ large r (hr.trans sub')) u) x
    simpa only [sum_sdiff sub,← Nat.cast_add,eq] using v

end Branching.ThreeReturns
end

noncomputable section
namespace Branching.ThreeReturns
open Branching TraceBias TraceBias.Block TraceBias.Cube Finset Real
open scoped Classical
variable {Z K : Type} [Fintype Z] {n : ℕ}

/-- A two-sided exponential estimate bounds the even moment. -/
theorem even_power {x : ℝ} {d : ℕ} (dx : 0 < x) (hd : 0 < d) (f : Z → ℝ)
    {c : ℝ} (p : (∑ z, exp (x*f z-c)) ≤ Fintype.card Z)
    (q : (∑ z, exp (-x*f z-c)) ≤ Fintype.card Z) :
    ∑ z, (f z)^d ≤ 2*Fintype.card Z*exp c*((d:ℝ)/x)^d := by
  have pd : (0:ℝ) < d := by positivity
  have w (z : Z) : f z ^ d ≤ (exp (x*f z-c)+exp (-x*f z-c))*exp c*((d:ℝ)/x)^d := by
    have key : |f z| ≤ exp (x*|f z|/d) * ((d:ℝ)/x) := by
      have e : |f z| = (x*|f z|/d) * ((d:ℝ)/x) := by field_simp
      exact e.trans_le (mul_le_mul_of_nonneg_right
        (le_trans (le_add_of_nonneg_right zero_le_one) (add_one_le_exp _)) (by positivity))
    refine (le_abs_self _).trans ?_
    rw [abs_pow]
    refine (pow_le_pow_left₀ (abs_nonneg _) key _).trans ?_
    rw [mul_pow,← Real.exp_nat_mul,mul_div_cancel₀ _ pd.ne',add_mul,
      ← exp_add,← exp_add,sub_add_cancel,sub_add_cancel]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rcases le_total 0 (f z) with h|h
    · rw [abs_of_nonneg h]
      exact le_add_of_nonneg_right (exp_pos _).le
    rw [abs_of_nonpos h,mul_neg,neg_mul]
    exact le_add_of_nonneg_left (exp_pos _).le
  refine (sum_le_sum (s:=univ) fun z _ ↦ w z).trans ?_
  rw [← sum_mul,← sum_mul,sum_add_distrib,two_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (add_le_add p q) (exp_pos _).le) (by positivity)

/-- Moment bound with the field size and exceptional rows already accounted for.
At x = sqrt(t/n) the log cost is at most (256+32+64)t. -/
theorem trace_moment [Nonempty Z] [Field K] [CharP K 2] {m t : ℕ}
    (per : ∀ z : K, z^(2^m) = z) (h : Z → K → Bool) (w : K → K)
    (s c : Finset K) (sep : Disjoint s c) (size : s.card ≤ c.card)
    (cap : c.card ≤ 2^m) (pool : 2^m ≤ 16*s.card)
    (move : ∀ k ∈ c, ∃ u : Z ≃ Z, ∀ z i, i ∈ s →
      h (u z) i = (h z i ^^ tr m (w i/(i+k))))
    (tp : 0 < t) (tn : t ≤ s.card) (bad : (s.filter fun i ↦ w i = 0).card ≤ 16*t) :
    ∑ z, (∑ i ∈ s, parity (h z i))^(4*t) ≤
      2*Fintype.card Z*exp (352*t:ℝ)*(16*(s.card:ℝ)*t)^(2*t) := by
  let a := (s.card:ℝ)
  let L := 32*(t:ℝ) + 64*√a
  have pp : (0:ℝ) < t := by positivity
  have atn : (t:ℝ) ≤ a := by unfold a; exact_mod_cast tn
  have ap := pp.trans_le atn
  let f (z : Z) := ∑ i ∈ s, parity (h z i)
  have est (x : ℝ) : ∑ z, exp (x*f z - (256*a*x^2 + L*|x|)) ≤ Fintype.card Z := by
    refine peel h s L ?_ (by unfold L; positivity) _
    intro r rs large
    apply group_of_rows per h w r c (Disjoint.mono_left rs sep) ((card_le_card rs).trans size)
      cap (fun k hk ↦ ?_)
    · have q : (256:ℝ)*(2:ℝ)^m ≤ (r.card:ℝ)*r.card := by
        have le : (2:ℝ)^m ≤ 16*a := by unfold a; exact_mod_cast pool
        unfold L at large
        have h : 64*√a ≤ r.card := by linarith
        nlinarith [sq_sqrt ap.le,mul_self_le_mul_self (by positivity) h]
      exact_mod_cast q
    · have sub := card_le_card (filter_subset_filter (fun i ↦ w i = 0) rs)
      have b : 32*(t:ℝ) ≤ r.card := by unfold L at large; linarith [sqrt_nonneg a]
      have d : 32*t ≤ r.card := by exact_mod_cast b
      omega
    · obtain ⟨u,e⟩ := move k hk
      exact ⟨u,fun z i hi ↦ e z i (rs hi)⟩
  let x := √((t:ℝ)/a)
  have xp : 0 < x := by unfold x; positivity
  have xx : x^2 = t/a := sq_sqrt (by positivity)
  have x1 : x ≤ 1 := by nlinarith [(div_le_one ap).mpr atn]
  have xa : √a*x = √(t:ℝ) := by
    rw [show x = √((t:ℝ)/a) from rfl,← sqrt_mul ap.le,mul_div_cancel₀ _ ap.ne']
  have small : 256*a*x^2 + L*|x| ≤ 352*(t:ℝ) := by
    rw [xx,mul_assoc,mul_div_cancel₀ _ ap.ne',abs_of_pos xp]
    unfold L
    have b : √(t:ℝ) ≤ t := by
      rw [Real.sqrt_le_iff]
      exact ⟨pp.le,by nlinarith [show 1 ≤ (t:ℝ) by exact_mod_cast tp]⟩
    nlinarith
  have b := est (-x)
  rw [neg_sq,abs_neg] at b
  have ub := even_power xp (by omega : 0 < 4*t) f (est x) b
  rw [show 4*t=2*(2*t) by omega,pow_mul] at ub
  have sq : (((2*(2*t):ℕ):ℝ)/x)^2 = 16*a*t := by
    rw [div_pow,xx]
    push_cast
    field_simp
    ring
  rw [sq,show 2*(2*t)=4*t by omega] at ub
  exact ub.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr small) (by positivity)) (by positivity))

end Branching.ThreeReturns
end

noncomputable section
namespace Branching.ThreeReturns
open Branching TraceBias TraceBias.Block TraceBias.Cube Finset Real
open scoped Classical
variable {Z K : Type} [Fintype Z] {n : ℕ}

variable [Field K] [CharP K 2] {m : ℕ}

/-- Evaluate a weighted trace row against a binary vector on the column pool. -/
def rowTrace (m : ℕ) (c : Finset K) (w : K → K) (i : K) (z : ↥c → ZMod 2) :=
  tr m (∑ k : ↥c, if z k = 0 then 0 else w i / (i + k.val))

/-- Row evaluations respect addition of column vectors. -/
theorem rowTrace_add (per : ∀ x : K, x^(2^m) = x) (c : Finset K) (w : K → K) (i : K)
    (z y : ↥c → ZMod 2) :
    rowTrace m c w i (z+y) = (rowTrace m c w i z ^^ rowTrace m c w i y) := by
  unfold rowTrace
  rw [← tr_add per,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro k _
  simp only [Pi.add_apply]
  have aux (a b : ZMod 2) (v : K) :
      (if a+b = 0 then 0 else v) = (if a = 0 then 0 else v) + if b = 0 then 0 else v := by
    have vals (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide
    rcases vals a with rfl|rfl <;> rcases vals b with rfl|rfl <;>
      simp [CharTwo.add_self_eq_zero]
  exact aux (z k) (y k) _

/-- Flipping a unit vector translates all row evaluations by the indicated column. -/
theorem rowTrace_move (per : ∀ x : K, x^(2^m) = x)
    (c s : Finset K) (w : K → K) (k : K) (hk : k ∈ c) :
    ∃ u : (↥c → ZMod 2) ≃ (↥c → ZMod 2), ∀ z i, i ∈ s →
      rowTrace m c w i (u z) = (rowTrace m c w i z ^^ tr m (w i/(i+k))) := by
  let j : ↥c := ⟨k,hk⟩
  let e : ↥c → ZMod 2 := Pi.single j 1
  refine ⟨Equiv.addRight e,?_⟩
  intro z i _
  change rowTrace m c w i (z+e) = _
  rw [rowTrace_add per]
  have a : rowTrace m c w i e = tr m (w i/(i+k)) := by
    unfold rowTrace
    rw [sum_eq_single j]
    · simp [e,j]
    · intro l _ ne
      simp [e,Pi.single_eq_of_ne ne]
    · simp
  rw [a]

end Branching.ThreeReturns
end

noncomputable section
namespace Branching.ThreeReturns
open Branching TraceBias TraceBias.Block TraceBias.Cube Finset Real
open scoped Classical
variable {Z K : Type} [Fintype Z] {n : ℕ}

variable [Field K] [CharP K 2] {m t : ℕ}

/-- The kernel event for a word of rows, with all repetitions counted. -/
def null_word (m : ℕ) (s c : Finset K) (p q : List K) (a : Fin (4*t) → ↥s) :=
  vanishes (fun (i : ↥s) z ↦ parity (rowTrace m c (Pole.weight p q) i.val z)) a

/-- Count length-4t words in the left kernel of the mixed difference matrix.
Only distinct nonempty directions and the canonical size inequalities are needed. -/
theorem kernel_words (per : ∀ x : K, x^(2^m) = x)
    (s c : Finset K) (sc : Disjoint s c) (size : s.card = c.card)
    (cap : c.card ≤ 2^m) (pool : 2^m ≤ 16*s.card) (tp : 0 < t) (tn : t ≤ s.card)
    (p q : List K) (hp : p.Nodup) (hq : q.Nodup) (np : p ≠ []) (nq : q ≠ [])
    (nd : Pole.delta p q ≠ []) (lp : p.length ≤ 4*t) (lq : q.length ≤ 4*t)
    (sep : ∀ i ∈ s, i ∉ p ∧ i ∉ q) :
    ((univ.filter (null_word (t:=t) m s c p q)).card : ℝ) ≤
      2*exp (352*t:ℝ)*(16*(s.card:ℝ)*t)^(2*t) := by
  let w := Pole.weight p q
  let v (i : ↥s) (z : ↥c → ZMod 2) := parity (rowTrace m c w i.val z)
  have add (i : ↥s) (z y : ↥c → ZMod 2) : v i (z+y) = v i z * v i y := by
    unfold v
    rw [rowTrace_add per]
    cases rowTrace m c w i.val z <;> cases rowTrace m c w i.val y <;> simp [parity]
  obtain ⟨l,sub,good,len⟩ := Pole.live_rows p q s.toList hp hq np nq nd (nodup_toList _)
    (fun i hi ↦ sep i (mem_toList.mp hi))
  have is : l.toFinset ⊆ s.filter (fun i ↦ w i ≠ 0) := by
    intro i hi
    have e := List.mem_toFinset.mp hi
    exact mem_filter.mpr ⟨mem_toList.mp (sub.subset e),good i e⟩
  have bad : (s.filter fun i ↦ w i = 0).card ≤ 16*t := by
    have u := card_le_card is
    rw [List.toFinset_card_of_nodup (sub.nodup (nodup_toList _))] at u
    have eq : (s.filter fun i ↦ w i = 0).card + (s.filter fun i ↦ w i ≠ 0).card = s.card :=
      card_filter_add_card_filter_not (fun i ↦ w i = 0)
    rw [length_toList] at len
    omega
  let h (z : ↥c → ZMod 2) (i : K) := rowTrace m c w i z
  have u := trace_moment per h w s c sc size.le cap pool (rowTrace_move per c s w) tp tn bad
  have sum (z : ↥c → ZMod 2) : (∑ i ∈ s, parity (h z i)) = ∑ i, v i z := by
    rw [← sum_attach s]
    rfl
  simp_rw [sum] at u
  rw [row_moment v add] at u
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < Fintype.card (↥c → ZMod 2))
  refine u.trans_eq ?_
  ring

end Branching.ThreeReturns
end

noncomputable section
namespace Branching.ThreeReturns.Walk
open Finset Real
open scoped Classical
variable {X I : Type} [Fintype X] [Fintype I]

/-- Unnormalized transition operator. Each letter acts by an involution. -/
def advance (u : I → X → X) (f : X → ℝ) (x : X) := ∑ i, f (u i x)

/-- Sum over all words of a fixed length, including repetitions. -/
def paths (u : I → X → X) (f : X → ℝ) : ℕ → X → ℝ
  | 0 => f
  | j+1 => advance u (paths u f j)

/-- Add a fair decision to stay at the current position. -/
def lazyStep (u : I → X → X) (b : I × Bool) (x : X) := if b.2 then u b.1 x else x

/-- Endpoint of a given word. -/
def endpoint (u : I → X → X) : {t : ℕ} → (Fin t → I) → X → X
  | 0, _, x => x
  | _+1, l, x => endpoint u (Fin.tail l) (u (l 0) x)

omit [Fintype X] in
/-- The operator counts precisely all words of length t. -/
theorem paths_eq (u : I → X → X) (f : X → ℝ) (t : ℕ) (x : X) :
    paths u f t x = ∑ l : Fin t → I, f (endpoint u l x) := by
  induction t generalizing x with
  | zero => simp [paths,endpoint]
  | succ t ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (t+1) ↦ I)),Fintype.sum_prod_type]
    simp [paths,advance,ih,endpoint,Fin.consEquiv]

/-- The bilinear pairing used to count returns to the same class. -/
def dot (f g : X → ℝ) := ∑ x, f x * g x

/-- Reversibility of a single step. -/
theorem exchange {u : I → X → X} (sym : ∀ i, Function.Involutive (u i)) (f g : X → ℝ) :
    dot f (advance u g) = dot (advance u f) g := by
  simp only [dot,advance,mul_sum,sum_mul]
  rw [sum_comm,sum_comm (s:=univ) (t:=univ) (f:=fun x i ↦ f (u i x)*g x)]
  refine sum_congr rfl fun i _ ↦ ?_
  exact Fintype.sum_equiv (Function.Involutive.toPerm _ (sym i)) _ _ fun x ↦ by
    change f x * _ = f (u i (u i x)) * _
    rw [sym i]
    rfl

/-- Interpolation for a nonnegative sequence satisfying the log convexity inequalities. -/
theorem chord (a : ℕ → ℝ) (nn : ∀ j, 0 ≤ a j)
    (cs : ∀ j, a (j+1)^2 ≤ a j * a (j+2))
    {t : ℕ} {b : ℝ} (bp : 0 < b) (last : a t ≤ a 0*b^t) :
    ∀ j ≤ t, a j ≤ a 0*b^j := by
  induction t with
  | zero => intro j hj; obtain rfl := Nat.eq_zero_of_le_zero hj; simp
  | succ t ih =>
    have prev : a t ≤ a 0*b^t := by
      by_contra! e
      have h : ∃ k < t, a k ≤ a 0*b^k ∧ a 0*b^(k+1) < a (k+1) := by
        clear ih last
        induction t with
        | zero => simp at e
        | succ t ih =>
          rcases le_or_gt (a t) (a 0*b^t) with v | v
          · exact ⟨t,by omega,v,e⟩
          obtain ⟨k,u,w⟩ := ih v
          exact ⟨k,by omega,w⟩
      obtain ⟨k,hk,small,big⟩ := h
      have step (n : ℕ) (hn : k ≤ n) :
          a n*b < a (n+1) ∧ a 0*b^(n+1) < a (n+1) := by
        induction n,hn using Nat.le_induction with
        | base =>
          rw [pow_succ] at big ⊢
          exact ⟨lt_of_le_of_lt (by rw [← mul_assoc]; gcongr) big,big⟩
        | succ n _ ih =>
          have p := (mul_nonneg (nn n) bp.le).trans_lt ih.1
          have w : a (n+1)*b < a (n+2) := by
            by_contra! le
            have u := mul_le_mul_of_nonneg_left le (nn n)
            have z := mul_lt_mul_of_pos_right ih.1 p
            nlinarith only [u,z,cs n]
          refine ⟨w,?_⟩
          rw [pow_succ,← mul_assoc]
          exact (mul_lt_mul_of_pos_right ih.2 bp).trans w
      exact (not_lt.mpr last) (step t hk.le).2
    intro j hj
    rcases eq_or_lt_of_le hj with rfl|lt
    · exact last
    exact ih prev _ (by omega)

end Branching.ThreeReturns.Walk
end

noncomputable section
namespace Branching.ThreeReturns.Walk
open Finset Real
open scoped Classical
variable {X I : Type} [Fintype X] [Fintype I]

variable {u : I → X → X}

/-- Move a whole word across the pairing. -/
theorem split_walk (sym : ∀ i, Function.Involutive (u i)) (f : X → ℝ) (a b : ℕ) :
    dot (paths u f a) (paths u f b) = dot f (paths u f (a+b)) := by
  induction a generalizing b with
  | zero => simp [paths]
  | succ a ih =>
    rw [paths,← exchange sym]
    exact (ih (b+1)).trans (by rw [show a+(b+1)=a+1+b by omega])

/-- Control every shorter walk by the return sum at twice the prescribed length. -/
theorem interpolate_walk (sym : ∀ i, Function.Involutive (u i)) (f : X → ℝ)
    {t : ℕ} {b : ℝ} (bp : 0 < b)
    (h : dot f (paths u f (2*t)) ≤ dot f f*b^(2*t)) (j : ℕ) (hj : j ≤ t) :
    dot (paths u f j) f ≤ dot f f*b^j := by
  let a (i : ℕ) := dot (paths u f i) (paths u f i)
  have nn (i : ℕ) : 0 ≤ a i := sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have cs (i : ℕ) : a (i+1)^2 ≤ a i * a (i+2) := by
    have e : a (i+1) = dot (paths u f i) (paths u f (i+2)) := by
      unfold a
      rw [split_walk sym,split_walk sym,show i+1+(i+1)=i+(i+2) by omega]
    rw [e]
    simpa only [a,dot,pow_two] using sum_mul_sq_le_sq_mul_sq univ
      (paths u f i) (paths u f (i+2))
  have l : a t ≤ a 0*(b^2)^t := by
    unfold a
    rw [split_walk sym,← pow_mul,← two_mul]
    exact h
  have n := chord a nn cs (by positivity : 0 < b^2) l j hj
  have e : dot (paths u f j) f ^2 ≤ (dot f f*b^j)^2 := by
    have r : dot (paths u f j) f ^2 ≤ a j * dot f f := by
      simpa only [a,dot,pow_two] using sum_mul_sq_le_sq_mul_sq univ (paths u f j) f
    refine r.trans (le_trans (mul_le_mul_of_nonneg_right n (nn 0)) ?_)
    change (dot f f * (b^2)^j) * dot f f ≤ _
    rw [← pow_mul,mul_comm 2 j,pow_mul]
    exact le_of_eq (by ring)
  exact le_of_sq_le_sq e (mul_nonneg (nn 0) (pow_nonneg bp.le _))

/-- A lazy move either contributes an ordinary step or leaves the word unchanged. -/
theorem lazy_recurrence (sym : ∀ i, Function.Involutive (u i)) (f g : X → ℝ) :
    dot f (advance (lazyStep u) g) = Fintype.card I * dot f g + dot (advance u f) g := by
  rw [← exchange sym]
  have e (x : X) : advance (lazyStep u) g x = Fintype.card I*g x + advance u g x := by
    simp [advance,lazyStep,Fintype.sum_prod_type,sum_add_distrib,add_comm]
  simp only [dot,e,mul_add,mul_left_comm (f _) (Fintype.card I : ℝ),
    sum_add_distrib,← mul_sum]

/-- Average over all stay-or-move decisions by iterating the two-term recurrence. -/
theorem lazy_bound (sym : ∀ i, Function.Involutive (u i)) (f : X → ℝ)
    {t : ℕ} {b : ℝ} (bp : 0 < b)
    (h : dot f (paths u f (2*t)) ≤ dot f f*b^(2*t)) :
    dot f (paths (lazyStep u) f t) ≤ dot f f*(Fintype.card I + b)^t := by
  have e (k j : ℕ) (lt : j+k ≤ t) :
      dot (paths u f j) (paths (lazyStep u) f k) ≤
        dot f f*b^j*(Fintype.card I + b)^k := by
    induction k generalizing j with
    | zero => simpa [paths] using interpolate_walk sym f bp h j (by omega)
    | succ k ih =>
      rw [paths,lazy_recurrence sym]
      refine le_trans (add_le_add
        (mul_le_mul_of_nonneg_left (ih j (by omega)) (Nat.cast_nonneg _))
        (ih (j+1) (by omega))) ?_
      exact le_of_eq (by ring)
  simpa [paths] using e t 0 (by omega)

end Branching.ThreeReturns.Walk
end

noncomputable section
namespace Branching.ThreeReturns.Walk
open Finset Real
open scoped Classical
variable {X I : Type} [Fintype X] [Fintype I]

variable {C : Type} {t : ℕ}

/-- Add a fixed color to the state. The walk never changes it. -/
def lift (C : Type) (u : I → X → X) (i : I) (x : X × C) := (u i x.1,x.2)

/-- Indicator that an input belongs to its tagged cell. -/
def tag (s : Finset X) (c : X → C) (z : X × C) : ℝ :=
  if z.1 ∈ s ∧ c z.1 = z.2 then 1 else 0

/-- The tagged indicator has unit mass per starting point. -/
theorem tagged_sum [Fintype C] (s : Finset X) (c : X → C) (g : X × C → ℝ) :
    dot (tag s c) g = ∑ x ∈ s, g (x,c x) := by
  rw [dot,Fintype.sum_prod_type]
  simp only [tag,ite_mul,one_mul,zero_mul]
  have q (x : X) : (∑ y, if x ∈ s ∧ c x = y then g (x,y) else 0) =
      if x ∈ s then g (x,c x) else 0 := by
    by_cases b : x ∈ s <;> simp [b]
  simp only [q,← sum_filter,filter_mem_eq_inter,univ_inter]

omit [Fintype I] [Fintype X] in
/-- The endpoint carries the original tag. -/
theorem endpoint_lift (u : I → X → X) (a : Fin t → I) (x : X) (y : C) :
    endpoint (lift C u) a (x,y) = (endpoint u a x,y) := by
  induction t generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [endpoint,lift]
    exact ih _ _

/-- Count words taking x back to its own cell in the set s. -/
def visits (u : I → X → X) (s : Finset X) (c : X → C) (t : ℕ) (x : X) :=
  ∑ l : Fin t → I, tag s c (endpoint u l x,c x)

/-- Count successful resamplings of a specified ordered set. -/
def resample (u : I → X → X) (s : Finset X) (c : X → C) (x : X) (a : Fin t ↪ I) :=
  ∑ b : Fin t → Bool, tag s c (endpoint (lazyStep u) (fun i ↦ (a i,b i)) x,c x)

omit [Fintype X] in
/-- The distinct-address strings are a subset of all lazy strings, at unit weight. -/
theorem all_strings (u : I → X → X) (s : Finset X) (c : X → C) (x : X) :
    (∑ a : Fin t ↪ I, resample u s c x a) ≤ visits (lazyStep u) s c t x := by
  let e (p : (Fin t ↪ I) × (Fin t → Bool)) (k : Fin t) := (p.1 k,p.2 k)
  have hi : Function.Injective e := by
    intro p q h
    exact Prod.ext (DFunLike.ext _ _ (fun k ↦ congrArg Prod.fst (congrFun h k)))
      (funext fun k ↦ congrArg Prod.snd (congrFun h k))
  let f (l : Fin t → I × Bool) := tag s c (endpoint (lazyStep u) l x,c x)
  have b := sum_le_univ_sum_of_nonneg (s:=univ.image e) (f:=f) (by
    intro l
    unfold f tag
    split <;> norm_num)
  rw [sum_image hi.injOn,Fintype.sum_prod_type] at b
  exact b

/-- The lazy operator lifts to the tagged state space, including stays. -/
theorem lazy_visits [Fintype C] (u : I → X → X) (s : Finset X) (c : X → C) (t : ℕ) :
    dot (tag s c) (paths (lazyStep (lift C u)) (tag s c) t) =
      ∑ x ∈ s, visits (lazyStep u) s c t x := by
  have e : lazyStep (lift C u) = lift C (lazyStep u) := by
    funext a x
    simp only [lazyStep,lift]
    split <;> rfl
  rw [e,tagged_sum]
  simp only [paths_eq,endpoint_lift,visits]

end Branching.ThreeReturns.Walk
end

noncomputable section
namespace Branching.ThreeReturns.Walk
open Finset Real
open scoped Classical
variable {X I : Type} [Fintype X] [Fintype I]

variable {C : Type} {t : ℕ}

omit [Fintype X] in
/-- In natural units, a lower bound for the mean logarithm of the
remaining class size also bounds its arithmetic mean from below. -/
theorem entropy_sum (s : Finset X) (f : X → ℝ) (a : ℝ)
    (p : ∀ x ∈ s, 0 < f x) (avg : s.card*a ≤ ∑ x ∈ s, log (f x)) :
    s.card * exp a ≤ ∑ x ∈ s, f x := by
  have u (x : X) (hx : x ∈ s) : (log (f x)-a+1)*exp a ≤ f x := by
    have b := mul_le_mul_of_nonneg_right (add_one_le_exp (log (f x)-a)) (exp_pos a).le
    rwa [← exp_add,sub_add_cancel,exp_log (p x hx)] at b
  have v := sum_le_sum u
  rw [← sum_mul,sum_add_distrib,sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,
    nsmul_eq_mul,mul_one] at v
  exact (mul_le_mul_of_nonneg_right (by linarith) (exp_pos a).le).trans v

/-- The cost of requiring t distinct letters can be absorbed in the entropy gain. -/
theorem distinct_gain (n : ℕ) {a : ℝ} (hp : 0 < a) (hu : a ≤ 1) (ht : 0 < t)
    (small : 4*(t:ℝ) ≤ n*a) :
    ((n:ℝ)+n*a/4)^t < (n.descFactorial t:ℝ)*exp (a*t) := by
  have np : (0:ℝ) < n := pos_of_mul_pos_left
    (lt_of_lt_of_le (by positivity) small) hp.le
  have p : 0 < (n:ℝ)-t := by nlinarith
  have le : t ≤ n+1 := by exact_mod_cast (by linarith : (t:ℝ) ≤ n+1)
  have d : ((n:ℝ)-t)^t ≤ (n.descFactorial t:ℝ) := by
    refine le_trans (b:=(↑(n+1-t):ℝ)^t) (pow_le_pow_left₀ p.le ?_ _) ?_
    · rw [Nat.cast_sub le]
      push_cast
      linarith
    · exact_mod_cast Nat.pow_sub_le_descFactorial n t
  rw [mul_comm a _,exp_nat_mul]
  calc
    _ < (((n:ℝ)-t)*(a+1))^t := by
      apply pow_lt_pow_left₀ _ (by positivity) ht.ne'
      nlinarith
    _ ≤ _ := by rw [mul_pow]; gcongr; exact add_one_le_exp _

/-- Tagged returns under independent sampling with replacement. No assumption on the spectrum or a
projection is needed. The logarithms in this statement are natural. -/
theorem return_words [Fintype C] (u : I → X → X) (sym : ∀ i, Function.Involutive (u i))
    (s : Finset X) (ne : s.Nonempty) (c : X → C)
    {a : ℝ} (hp : 0 < a) (hu : a ≤ 1) (ht : 0 < t)
    (small : 4*(t:ℝ) ≤ Fintype.card I*a)
    (pos : ∀ x ∈ s, ∀ l : Fin t ↪ I, 0 < resample u s c x l)
    (retained : (s.card:ℝ)*Fintype.card (Fin t ↪ I)*(a*t) ≤
      ∑ x ∈ s, ∑ l : Fin t ↪ I, log (resample u s c x l)) :
    s.card*(Fintype.card I*a/4)^(2*t) < ∑ x ∈ s, visits u s c (2*t) x := by
  let f := tag s c
  let n := Fintype.card I
  have d : dot f f = s.card := by
    rw [show f = tag s c from rfl,tagged_sum]
    simp [tag]
  have np : (0:ℝ) < n := pos_of_mul_pos_left (by
    unfold n; exact lt_of_lt_of_le (by positivity) small) hp.le
  by_contra! fail
  have h : dot f (paths (lift C u) f (2*t)) ≤ dot f f*(n*a/4)^(2*t) := by
    rw [d,tagged_sum]
    simpa only [visits,paths_eq,endpoint_lift] using fail
  have inv (i : I) : Function.Involutive (lift C u i) := by intro x; simp [lift,sym i x.1]
  have v := lazy_bound inv f (by positivity) h
  rw [d,lazy_visits] at v
  let pairs := s ×ˢ (univ : Finset (Fin t ↪ I))
  have e : (pairs.card:ℝ) = (s.card:ℝ)*Fintype.card (Fin t ↪ I) := by
    simp [pairs]
  have b := entropy_sum pairs (fun p ↦ resample u s c p.1 p.2) (a*t)
    (fun p hp ↦ pos p.1 (mem_product.mp hp).1 p.2)
    (by rw [e,sum_product]; exact retained)
  rw [sum_product,e,Fintype.card_embedding_eq,Fintype.card_fin,mul_assoc] at b
  have l := (mul_lt_mul_of_pos_left (distinct_gain n hp hu ht small)
    (by exact_mod_cast card_pos.mpr ne : (0:ℝ) < s.card)).trans_le b
  exact (not_lt.mpr v) (l.trans_le (sum_le_sum fun x _ ↦ all_strings u s c x))

end Branching.ThreeReturns.Walk
end

noncomputable section
namespace Branching.ThreeReturns.Walk
open Finset Real
open scoped Classical
variable {X I : Type}

open TraceBias
variable {C : Type} {t : ℕ}

/-- Flip the indicated active bit and keep all other bits fixed. -/
def bitStep (w : I ↪ X) (i : I) := Cube.flip (w i)

/-- Apply the specified subset of a list of moves. -/
def changeBits (w : I ↪ X) (l : Fin t → I) (b : Fin t → Bool) (x : Bits X) :=
  endpoint (lazyStep (bitStep w)) (fun i ↦ (l i,b i)) x

/-- All coordinates outside the listed positions are fixed. -/
theorem unchanged (w : I ↪ X) (l : Fin t → I) (b : Fin t → Bool) (x : Bits X) (k : X)
    (out : ∀ j, w (l j) ≠ k) : changeBits w l b x k = x k := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    let y := lazyStep (bitStep w) (l 0,b 0) x
    change changeBits w (fun i : Fin t ↦ l i.succ) (fun i ↦ b i.succ) y k = _
    rw [ih _ _ _ (fun j ↦ out j.succ)]
    unfold y lazyStep
    split <;> simp [bitStep,Cube.flip,Ne.symm (out 0)]

/-- For an injection each sampled bit has exactly one independent flip decision. -/
theorem changed (w : I ↪ X) (l : Fin t → I) (hi : Function.Injective l)
    (b : Fin t → Bool) (x : Bits X) (j : Fin t) :
    changeBits w l b x (w (l j)) = (x (w (l j)) ^^ b j) := by
  induction t generalizing x with
  | zero => exact Fin.elim0 j
  | succ t ih =>
    let y := lazyStep (bitStep w) (l 0,b 0) x
    change changeBits w (fun i : Fin t ↦ l i.succ) (fun i ↦ b i.succ) y _ = _
    have ne (k : Fin t) : w (l k.succ) ≠ w (l 0) := fun e ↦
      Fin.succ_ne_zero k (hi (w.injective e))
    cases j using Fin.cases with
    | zero =>
      rw [unchanged _ _ _ _ _ ne]
      cases e : b 0 <;> simp [y,lazyStep,e,bitStep,Cube.flip]
    | succ i =>
      rw [ih (fun i ↦ l i.succ) (fun _ _ e ↦ Fin.succ_injective t (hi e)) _ y i]
      unfold y lazyStep
      split <;> simp [bitStep,Cube.flip,ne i]

/-- The residual cell of x for a choice of t distinct active coordinates. -/
def cell (w : I ↪ X) (s : Finset (Bits X)) (c : Bits X → C)
    (x : Bits X) (l : Fin t ↪ I) :=
  s.filter (fun y ↦ c y = c x ∧ ∀ k, (∀ j, w (l j) ≠ k) → y k = x k)

/-- Counting flip decisions counts each point in the residual cell exactly once. -/
theorem cell_eq (w : I ↪ X) (s : Finset (Bits X)) (c : Bits X → C)
    (x : Bits X) (l : Fin t ↪ I) :
    resample (bitStep w) s c x l = ((cell w s c x l).card : ℝ) := by
  let f := fun b : Fin t → Bool ↦ changeBits w l b x
  let d := univ.filter fun b ↦ f b ∈ s ∧ c (f b) = c x
  have count : resample (bitStep w) s c x l = (d.card : ℝ) := by
    change (∑ b, if f b ∈ s ∧ c (f b) = c x then (1:ℝ) else 0) = _
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have inj : Function.Injective f := by
    intro a b h
    funext i
    have t := congrFun h (w (l i))
    unfold f at t
    rw [changed w l l.injective,changed w l l.injective] at t
    exact Bool.xor_right_inj.mp t
  have e : d.image f = cell w s c x l := by
    ext z
    constructor
    · intro h
      obtain ⟨b,hb,rfl⟩ := mem_image.mp h
      obtain ⟨u,v⟩ := (mem_filter.mp hb).2
      exact mem_filter.mpr ⟨u,v,fun k hk ↦ unchanged w l b x k hk⟩
    intro h
    obtain ⟨u,v,p⟩ := mem_filter.mp h
    let b (i : Fin t) := x (w (l i)) ^^ z (w (l i))
    have a : f b = z := by
      funext k
      by_cases hk : ∀ i, w (l i) ≠ k
      · exact (unchanged w l b x k hk).trans (p k hk).symm
      push Not at hk
      obtain ⟨j,rfl⟩ := hk
      unfold f
      rw [changed w l l.injective]
      simp [b]
    exact mem_image.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,by rw [a]; exact ⟨u,v⟩⟩,a⟩
  rw [count,← e,card_image_of_injective _ inj]

end Branching.ThreeReturns.Walk
end

noncomputable section
namespace Branching.ThreeReturns.Walk
open Finset Real
open scoped Classical
variable {X I : Type} [Fintype X] [Fintype I]

open TraceBias
variable {C : Type} [Fintype C] {t : ℕ}

/-- A lower bound on mean log cell size gives a starting point with a large
return probability for a string of 2t independent uniform flips. -/
theorem return_from_entropy (w : I ↪ X) (s : Finset (Bits X)) (ne : s.Nonempty)
    (c : Bits X → C) {a : ℝ} (hp : 0 < a) (hu : a ≤ 1) (ht : 0 < t)
    (small : 4*(t:ℝ) ≤ Fintype.card I*a)
    (retained : (s.card:ℝ)*Fintype.card (Fin t ↪ I)*(a*t) ≤
      ∑ x ∈ s, ∑ l : Fin t ↪ I, log ((cell w s c x l).card : ℝ)) :
    ∃ x ∈ s, ((Fintype.card I:ℝ)*a/4)^(2*t) <
      ((univ.filter fun d : Fin (2*t) → I ↦
        endpoint (bitStep w) d x ∈ s ∧ c (endpoint (bitStep w) d x) = c x).card : ℝ) := by
  have p (x : Bits X) (hx : x ∈ s) (l : Fin t ↪ I) : 0 < resample (bitStep w) s c x l := by
    rw [cell_eq]
    exact_mod_cast card_pos.mpr (show (cell w s c x l).Nonempty from
      ⟨x,by simp [cell,hx]⟩)
  have key := return_words (bitStep w) (fun i ↦ Cube.flip_flip (w i)) s ne c hp hu ht small p
    (by simp_rw [cell_eq]; exact retained)
  by_contra! fail
  apply (not_le.mpr key)
  calc
    _ ≤ ∑ _x ∈ s, ((Fintype.card I:ℝ)*a/4)^(2*t) := by
      apply sum_le_sum
      intro x hx
      apply le_trans _ (fail x hx)
      rw [← Finset.sum_boole]
      exact le_of_eq (Finset.sum_congr rfl fun i _ ↦ by
        unfold tag; split_ifs <;> rfl)
    _ = _ := by rw [sum_const,nsmul_eq_mul]

end Branching.ThreeReturns.Walk
end

/-! ## Ordered endpoint classes and the signed splice average -/

noncomputable section
namespace Branching.Program.Witness.Graph
open TraceBias Finset
open scoped Classical
variable {I Q A : Type} {G : Graph I Q} {q : Q} {x : Bits I} {l : List ℕ} {ts : List Q}

/-- A word assignment for a particular input, indexed by the remaining slot count. -/
def reads (G : Graph I Q) (x : Bits I) (f : ℕ → Word I) : Q → List ℕ → List Q → Prop
  | q, [], ts => ts = [] ∧ q = G.sink
  | q, a::l, t::ts => G.Piece a q t (f l.length) ∧ Fits x (f l.length) ∧ reads G x f t l ts
  | _, _::_, [] => False

/-- Later choices of words in other slots do not affect an existing assignment. -/
theorem reads_congr {f g : ℕ → Word I} (h : G.reads x f q l ts)
    (e : ∀ j < l.length, f j = g j) : G.reads x g q l ts := by
  induction l generalizing q ts with
  | nil => exact h
  | cons a l ih =>
    cases ts with
    | nil => exact h
    | cons z ts =>
      rw [reads] at h ⊢
      rw [e _ (by simp)] at h
      exact ⟨h.1,h.2.1,ih h.2.2 (fun j hj ↦ e j (by simp; omega))⟩

/-- Equality on the two neighbors of each slot supplies a common word. -/
theorem shared_of_labels (z : Fin 3 → Bits I) (v : Bits I → ℕ → Word I) (c : ℕ → Fin 3)
    (ok : ∀ i, G.reads (z i) (v (z i)) q l ts)
    (eq : ∀ j < l.length, ∀ i k, i ≠ c j → k ≠ c j → v (z i) j = v (z k) j) :
    G.shared z c q l ts := by
  induction l generalizing q ts with
  | nil => exact ok 0
  | cons a l ih =>
    cases ts with
    | nil => exact ok 0
    | cons t ts =>
      have p (i) := ok i
      simp only [reads] at p
      have alt : ∀ k : Fin 3, ∃ i, i ≠ k := by decide
      obtain ⟨i,hi⟩ := alt (c l.length)
      refine ⟨⟨_,(p i).1,?_⟩,ih (fun i ↦ (p i).2.2) (fun j hj ↦ eq j (by simp; omega))⟩
      intro k hk
      rw [eq l.length (by simp) i k hi hk]
      exact (p k).2.1

end Branching.Program.Witness.Graph
end

noncomputable section
namespace Branching.Program.Witness.Graph
open TraceBias Finset
open scoped Classical
variable {I Q A : Type} {G : Graph I Q} {q : Q} {x : Bits I} {l : List ℕ} {ts : List Q}

/-- Membership of all three neighbors, and equality of the two visible labels per slot. -/
def spliceEvent (s : Finset (Bits I)) (v : Bits I → ℕ → Word I) (c : ℕ → Fin 3)
    (p : ℕ) (z : Fin 3 → Bits I) : Prop :=
  (∀ i, z i ∈ s) ∧ ∀ j < p, ∀ i k, i ≠ c j → k ≠ c j → v (z i) j = v (z k) j

/-- A string returns to the same disclosed word tuple. -/
def success [Fintype A] (s : Finset (Bits I)) (v : Bits I → ℕ → Word I)
    (c : ℕ → Fin 3) (p : ℕ) (z : Bits I → Fin 3 → A → Bits I) (x : Bits I) (i : Fin 3) :=
  univ.filter fun a ↦ z x i a ∈ s ∧ ∀ j < p, i ≠ c j → v (z x i a) j = v x j

/-- Count triples satisfying the splice event at a fixed center. -/
def triples [Fintype A] (s : Finset (Bits I)) (v : Bits I → ℕ → Word I)
    (c : ℕ → Fin 3) (p : ℕ) (z : Bits I → Fin 3 → A → Bits I) (x : Bits I) :=
  univ.filter fun d : Fin 3 → A ↦ spliceEvent s v c p (fun i ↦ z x i (d i))

/-- Return conditions on three independent strings suffice pointwise. -/
theorem triple_count [Fintype A] (s : Finset (Bits I)) (v : Bits I → ℕ → Word I)
    (c : ℕ → Fin 3) (p : ℕ) (z : Bits I → Fin 3 → A → Bits I)
    {r : ℕ} (h : ∀ i, r ≤ (success s v c p z x i).card) :
    r^3 ≤ (triples s v c p z x).card := by
  let sets := success s v c p z x
  have sub : Fintype.piFinset sets ⊆ triples s v c p z x := by
    intro d hd
    have good (i) := (mem_filter.mp (Fintype.mem_piFinset.mp hd i)).2
    refine mem_filter.mpr ⟨mem_univ _,fun i ↦ (good i).1,?_⟩
    intro j hj i k hi hk
    exact ((good i).2 j hj hi).trans ((good k).2 j hj hk).symm
  refine le_trans ?_ (card_le_card sub)
  rw [Fintype.card_piFinset]
  have a := Finset.prod_le_prod (s:=(univ : Finset (Fin 3))) (f:=fun _ ↦ r)
    (g:=fun i ↦ (sets i).card) (fun i _ ↦ h i)
  simpa using a

/-- The interface needed for signed counting. Tags may be arbitrary codes.
In particular a code need not be the word actually used by a path. -/
def compatible (G : Graph I Q) (s : Finset (Bits I)) (T p : ℕ)
    (v : Bits I → ℕ → Word I) (c : ℕ → Fin 3) (z : Bits I → Fin 3 → A → Bits I) :=
  ∀ y (d : Fin 3 → A), spliceEvent s v c p (fun i ↦ z y i (d i)) → G.Short T y

/-- Count signed triples whenever the tag test implies a timely path. -/
theorem signed_of_compatible [Fintype A] [Fintype I] (s good : Finset (Bits I))
    (v : Bits I → ℕ → Word I) (c : ℕ → Fin 3) (z : Bits I → Fin 3 → A → Bits I)
    (target : Bits I → Prop) {r T p : ℕ}
    (ok : G.compatible s T p v c z)
    (pos : ∀ y ∈ good, target y)
    (many : ∀ y ∈ good, ∀ i, r ≤ (success s v c p z y i).card) :
    (good.card:ℝ)*r^3 -
      (univ.filter (fun y ↦ G.Short T y ∧ ¬target y)).card * (Fintype.card A:ℝ)^3 ≤
        ∑ y, (if target y then (1:ℝ) else -1)*(triples s v c p z y).card := by
  let n := Fintype.card A
  let V := triples s v c p z
  have cover (y : Bits I) (h : ¬ G.Short T y) : (V y).card = 0 := by
    by_contra! bad
    obtain ⟨d,hd⟩ := card_pos.mp (Nat.pos_of_ne_zero bad)
    exact h (ok y d (mem_filter.mp hd).2)
  have pt (y : Bits I) : (if y ∈ good then (r:ℝ)^3 else 0) -
      (if G.Short T y ∧ ¬target y then (n:ℝ)^3 else 0) ≤
      (if target y then (1:ℝ) else -1)*(V y).card := by
    have total : (V y).card ≤ n^3 := by
      simpa [n,Fintype.card_fun] using (card_le_univ (V y))
    by_cases g : y ∈ good
    · have b := triple_count s v c p z (many y g)
      rw [ite_eq_left g,ite_eq_left (pos y g),ite_eq_right (by simp [pos y g]),one_mul,sub_zero]
      exact_mod_cast b
    rw [ite_eq_right g]
    by_cases t : target y
    · simp [t]
    by_cases short : G.Short T y
    · simp [t,short]
      exact_mod_cast total
    simp [t,short,cover y short]
  have h := sum_le_sum (s:=univ) fun y _ ↦ pt y
  rw [sum_sub_distrib,← sum_filter,← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at h
  exact h

/-- The contribution of all timely errors is at most one triple space per input. -/
theorem signed_splice [Fintype A] [Fintype I] (s good : Finset (Bits I))
    (v : Bits I → ℕ → Word I) (c : ℕ → Fin 3) (z : Bits I → Fin 3 → A → Bits I)
    (target : Bits I → Prop) {r T : ℕ} (budget : l.sum = T)
    (valid : ∀ y ∈ s, G.reads y (v y) G.source l ts)
    (away : ∀ y i k, i ≠ k → ∀ a b j, y j = z y i a j ∨ y j = z y k b j)
    (pos : ∀ y ∈ good, target y)
    (many : ∀ y ∈ good, ∀ i, r ≤ (success s v c l.length z y i).card) :
    (good.card:ℝ)*r^3 -
      (univ.filter (fun y ↦ G.Short T y ∧ ¬target y)).card * (Fintype.card A:ℝ)^3 ≤
        ∑ y, (if target y then (1:ℝ) else -1)*(triples s v c l.length z y).card := by
  refine signed_of_compatible s good v c z target (G:=G) (p:=l.length) ?_ pos many
  intro y d h
  exact splice_deadline budget (z:=fun i ↦ z y i (d i))
    (fun i k u ↦ away y i k u (d i) (d k))
    (shared_of_labels (fun i ↦ z y i (d i)) v c (fun i ↦ valid _ (h.1 i)) h.2)

end Branching.Program.Witness.Graph
end

noncomputable section
namespace Branching.Program.Witness.Graph
open TraceBias Finset
open scoped Classical
variable {I Q A : Type} {G : Graph I Q} {q : Q} {x : Bits I} {l : List ℕ} {ts : List Q}

/-- Choose a large common endpoint class, including when the graph has cycles.
The class is selected before any coloring or perturbation. -/
theorem endpoint_class [Fintype Q] (s : Finset (Bits I)) (ne : s.Nonempty)
    {T : ℕ} (short : ∀ x ∈ s, G.Short T x) {p : ℕ} (hp : 0 < p) :
    ∃ (l : List ℕ) (ts : List Q) (a : Finset (Bits I)), l.length = p ∧
      l.sum = T ∧ (∀ i ∈ l, i ≤ (T+p-1)/p) ∧ ts.length = p ∧ a ⊆ s ∧
      a.Nonempty ∧ s.card ≤ Fintype.card Q^p*a.card ∧
      ∀ x ∈ a, G.timed x G.source l ts := by
  obtain ⟨l,len,bu,cap⟩ := balanced_slots T p hp
  have word (x : Bits I) : ∃ r : Fin p → Q,
      x ∈ s → G.timed x G.source l (List.ofFn r) := by
    by_cases hx : x ∈ s
    · obtain ⟨v,b,h,d⟩ := short x hx
      have e : l ≠ [] := by intro emp; rw [emp,List.length_nil] at len; omega
      obtain ⟨ts,tl,ok⟩ := segment_by_capacity b h l e (d.trans_eq bu.symm)
      have u : ∃ r : Fin p → Q, List.ofFn r = ts := by
        have pl : p = ts.length := (tl.trans len).symm
        clear hp cap len tl
        subst p
        exact ⟨ts.get,List.ofFn_get _⟩
      obtain ⟨r,er⟩ := u
      exact ⟨r,fun _ ↦ by rwa [er]⟩
    exact ⟨fun _ ↦ G.source,fun z ↦ (hx z).elim⟩
  choose f hf using word
  let a (r : Fin p → Q) := s.filter fun x ↦ f x = r
  let _ : Nonempty Q := ⟨G.source⟩
  obtain ⟨r,_,top⟩ := exists_max_image univ (fun r ↦ (a r).card) univ_nonempty
  have b : s.card ≤ Fintype.card Q^p * (a r).card := by
    have h := sum_le_sum (s:=univ) fun z hz ↦ top z hz
    unfold a at h ⊢
    rw [sum_card_fiberwise_eq_card_filter,sum_const,smul_eq_mul,card_univ] at h
    simpa [Fintype.card_fun] using h
  refine ⟨l,List.ofFn r,a r,len,bu,cap,List.length_ofFn,filter_subset _ _,?_,b,?_⟩
  · apply card_pos.mp
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at b
    exact (card_pos.mpr ne).not_ge b
  · intro x hx
    obtain ⟨u,v⟩ := mem_filter.mp hx
    rw [← v]
    exact hf x u

end Branching.Program.Witness.Graph
end

noncomputable section
namespace Branching.Program.Witness.Graph
open TraceBias Finset
open scoped Classical
variable {I Q A : Type} {G : Graph I Q} {q : Q} {x : Bits I} {l : List ℕ} {ts : List Q}

/-- Choose the first compatible word at each slot. A later class must
disagree with at least one test in the earlier word. -/
theorem ordered_words (s : Finset (Bits I)) (ne : s.Nonempty)
    (all : ∀ y ∈ s, G.timed y q l ts) :
    ∃ v : Bits I → ℕ → Word I, (∀ y ∈ s, G.reads y (v y) q l ts) ∧
      ∀ j < l.length, ∀ y ∈ s, ∀ z ∈ s,
        WellOrderingRel (v y j) (v z j) → ¬Fits z (v y j) := by
  induction l generalizing q ts with
  | nil => exact ⟨fun _ _ ↦ [],all,by simp⟩
  | cons a l ih =>
    cases ts with
    | nil =>
      obtain ⟨y,hy⟩ := ne
      exact False.elim (all y hy)
    | cons t ts =>
      have ext (y : Bits I) (hy : y ∈ s) : G.timed y t l ts := (all y hy).2
      obtain ⟨v,valid,ord⟩ := ih ext
      have first (y : Bits I) : ∃ f : Word I, y ∈ s → G.Piece a q t f ∧ Fits y f ∧
          ∀ g, G.Piece a q t g → Fits y g → ¬ WellOrderingRel g f := by
        by_cases hy : y ∈ s
        · have wf : WellFounded (@WellOrderingRel (Word I)) := IsWellOrder.wf
          obtain ⟨f,⟨p,b⟩,e⟩ := wf.has_min {f | G.Piece a q t f ∧ Fits y f} (all y hy).1
          exact ⟨f,fun _ ↦ ⟨p,b,fun g u z ↦ e g ⟨u,z⟩⟩⟩
        exact ⟨[],fun u ↦ (hy u).elim⟩
      choose f hf using first
      refine ⟨fun y j ↦ if j = l.length then f y else v y j,?_,?_⟩
      · intro y hy
        rw [reads]
        simp only [↓reduceIte]
        exact ⟨(hf y hy).1,(hf y hy).2.1,reads_congr (valid y hy) (fun j hj ↦ by simp [hj.ne])⟩
      · intro j hj y hy z hz
        by_cases e : j = l.length
        · simp only [e,↓reduceIte]
          exact fun u b ↦ (hf z hz).2.2 _ (hf y hy).1 b u
        simp only [ite_eq_right e]
        exact ord j (by simp at hj; omega) y hy z hz

/-- The actual length of all selected words respects the original test budget. -/
theorem total_words {v : ℕ → Word I} (h : G.reads x v q l ts) :
    (∑ j ∈ range l.length, (v j).length) ≤ l.sum := by
  induction l generalizing ts q with
  | nil => simp
  | cons a l ih =>
    cases ts with
    | nil => exact False.elim h
    | cons t ts =>
      rw [reads] at h
      rw [List.length_cons,sum_range_succ,List.sum_cons,add_comm a]
      exact Nat.add_le_add (ih h.2.2) h.1.2

/-- Endpoint selection and ordered certificates from just the positive witnesses. -/
theorem endpoint_words [Fintype Q] (s : Finset (Bits I)) (ne : s.Nonempty)
    {T : ℕ} (short : ∀ y ∈ s, G.Short T y) {p : ℕ} (hp : 0 < p) :
    ∃ (l : List ℕ) (ts : List Q) (a : Finset (Bits I)) (v : Bits I → ℕ → Word I),
      l.length = p ∧ l.sum = T ∧ (∀ i ∈ l, i ≤ (T+p-1)/p) ∧ ts.length = p ∧
      a ⊆ s ∧ a.Nonempty ∧ s.card ≤ Fintype.card Q^p*a.card ∧
      (∀ y ∈ a, G.reads y (v y) G.source l ts) ∧
      (∀ y ∈ a, (∑ j ∈ range p, (v y j).length) ≤ T) ∧
      ∀ j < p, ∀ y ∈ a, ∀ z ∈ a, WellOrderingRel (v y j) (v z j) → ¬Fits z (v y j) := by
  obtain ⟨b,r,d,len,cap,slots,lr,sub,non,card,ok⟩ := endpoint_class s ne short hp
  obtain ⟨v,hv,order⟩ := ordered_words d non ok
  refine ⟨b,r,d,v,len,cap,slots,lr,sub,non,card,hv,?_,len ▸ order⟩
  intro y hy
  rw [← len,← cap]
  exact total_words (hv y hy)

end Branching.Program.Witness.Graph
end

noncomputable section
namespace Branching.Program.SuperlinearTime.Protected
open Branching.Program Branching.Program.Witness Branching.Program.Family.Canonical
open Branching.Program.Time Real Filter TraceBias CutoffEstimates
open scoped Classical
variable {N T : ℕ} {Q : Type} [Fintype Q] {η S : ℝ}

/-- Bound the count of early positives using their own coverage deficit. -/
theorem budget_count {rateFn : ℝ → ℝ} (grow : Tendsto rateFn atTop atTop) :
    ∀ᶠ n : ℕ in atTop, ∀ {B T : ℕ} {Q : Type} [Fintype Q] (G : Graph (Fin n) Q)
      (b : Bool) (S : ℝ), (T:ℝ) < atRate rateFn n → (Fintype.card Q : ℝ) ≤ (2:ℝ)^S →
      ((events (fun x ↦ G.Short T x ∧ quartic n x ≠ b)).card : ℝ) ≤ (2:ℝ)^((n:ℝ)-B) →
      B ≤ n →
      ∀ L : Finset (Fin n → Bool), (∀ x ∈ L, quartic n x = b ∧ G.Short T x) →
      (L.card:ℝ) < (2:ℝ)^((n:ℝ) - (B:ℝ)/window rateFn n + S + 2) := by
  obtain ⟨r,hr⟩ := full_budget
  filter_upwards [
    ((window_big grow).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop r),
    (grow.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop ((exp 1)^2))]
    with n big nn
  intro B T Q fq G b S short sz err fit L one
  rcases L.eq_empty_or_nonempty with e|ne
  · rw [e,Finset.card_empty,Nat.cast_zero]
    positivity
  have ly : (0:ℝ) < L.card := by exact_mod_cast Finset.card_pos.mpr ne
  rw [← logb_lt_iff_lt_rpow (by norm_num : (1:ℝ)<2) ly]
  by_contra! bad
  have h : S + deficit n L.card + 2 ≤ (B:ℝ)/window rateFn n := by unfold deficit; linarith
  have hs := nonnegativeSpace G sz
  have d := deficit_nonneg L ne
  have le : window rateFn n ≤ budgetRatio n B S L.card := by
    unfold budgetRatio
    apply (le_div_iff₀ (by positivity : 0 < S + deficit n L.card + 2)).mpr
    rw [mul_comm]
    exact (le_div_iff₀ (by unfold window; positivity : 0 < window rateFn n)).mp h
  have low := hr G b S fit sz err L ne one (le_trans big le)
  have a := mul_le_mul_of_nonneg_left (window_test (rateFn := rateFn) nn le)
    (Nat.cast_nonneg (α:=ℝ) n)
  unfold atRate at short
  exact (not_lt.mpr ((div_le_div_of_nonneg_right a
    (by positivity : (0:ℝ) ≤ 2^301)).trans low)) short

/-- Conditional on either target fiber, without assuming completeness. -/
theorem budget_fraction {rateFn : ℝ → ℝ} (grow : Tendsto rateFn atTop atTop) :
    ∀ᶠ n : ℕ in atTop, ∀ {B T : ℕ} {Q : Type} [Fintype Q] (G : Graph (Fin n) Q)
      (b : Bool) (S : ℝ), (T:ℝ) < atRate rateFn n → (Fintype.card Q : ℝ) ≤ (2:ℝ)^S →
      ((events (fun x ↦ G.Short T x ∧ quartic n x ≠ b)).card : ℝ) ≤ (2:ℝ)^((n:ℝ)-B) →
      B ≤ n →
      (fiber n b).Nonempty ∧
      ((quick G b T).card:ℝ) / (fiber n b).card < (2:ℝ)^(S + 6 - (B:ℝ)/window rateFn n) := by
  filter_upwards [budget_count grow,dense_fibers] with n bd den
  intro B T Q fq G b S short sz err fit
  obtain ⟨ne,_,lb⟩ := den b
  have v := bd G b S short sz err fit (quick G b T) (fun x hx ↦ by
    simpa only [quick,events,Finset.mem_filter,Finset.mem_univ,true_and] using hx)
  refine ⟨ne,(div_lt_iff₀ (by exact_mod_cast Finset.card_pos.mpr ne :
    (0:ℝ)<(fiber n b).card)).mpr ?_⟩
  apply v.trans_le
  rw [show (n:ℝ) - (B:ℝ) / window rateFn n + S + 2 =
          (S + 6 - (B:ℝ)/window rateFn n) + ((n:ℝ)-4) by ring,
    rpow_add (by norm_num : (0:ℝ)<2)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [rpow_sub (by norm_num : (0:ℝ)<2), rpow_natCast]
  norm_num
  exact lb

/-- Union bound on a target fiber for graphs with different state types and cutoffs. -/
theorem joint_budget {rateFn : ℝ → ℝ} (grow : Tendsto rateFn atTop atTop) :
    ∀ᶠ n : ℕ in atTop, ∀ {B : ℕ} {I : Type} [Fintype I] [Nonempty I]
      {V : I → Type} [∀ i, Fintype (V i)] (G : ∀ i, Graph (Fin n) (V i))
      (b : Bool) (S : ℝ) (T : I → ℕ),
      (∀ i, (T i:ℝ) < atRate rateFn n) → (∀ i, (Fintype.card (V i) : ℝ) ≤ (2:ℝ)^S) →
      (∀ i, ((events (fun x ↦ (G i).Short (T i) x ∧ quartic n x ≠ b)).card : ℝ) ≤
        (2:ℝ)^((n:ℝ)-B)) →
      B ≤ n →
      (fiber n b).Nonempty ∧
      ((Finset.univ.biUnion (fun i ↦ quick (G i) b (T i))).card:ℝ) / (fiber n b).card <
        Fintype.card I * (2:ℝ)^(S + 6 - (B:ℝ)/window rateFn n) := by
  filter_upwards [budget_fraction grow] with n est
  intro B I fi ni V fv G b S T low sz err fit
  have t i := est (G i) b S (low i) (sz i) (err i) fit
  let i : I := Classical.choice ni
  have ne := (t i).1
  have p : (0:ℝ) < (fiber n b).card := by exact_mod_cast Finset.card_pos.mpr ne
  refine ⟨ne,(div_lt_iff₀ p).mpr ?_⟩
  have u := @Finset.card_biUnion_le _ _ _ Finset.univ (fun i ↦ quick (G i) b (T i))
  refine lt_of_le_of_lt (Nat.cast_le.mpr u) ?_
  rw [Nat.cast_sum, mul_assoc]
  let v := (2:ℝ)^(S + 6 - (B:ℝ)/window rateFn n) * (fiber n b).card
  have h : (∑ i : I, ((quick (G i) b (T i)).card:ℝ)) < ∑ _i : I, v :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun j _ ↦ (div_lt_iff₀ p).mp (t j).2)
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,v] using h

/-- If the family bound is at most one, a positive input misses every deadline. -/
theorem common_budget {rateFn : ℝ → ℝ} (grow : Tendsto rateFn atTop atTop) :
    ∀ᶠ n : ℕ in atTop, ∀ {B : ℕ} {I : Type} [Fintype I] [Nonempty I]
      {V : I → Type} [∀ i, Fintype (V i)] (G : ∀ i, Graph (Fin n) (V i))
      (b : Bool) (S : ℝ) (T : I → ℕ),
      (∀ i, (T i:ℝ) < atRate rateFn n) → (∀ i, (Fintype.card (V i) : ℝ) ≤ (2:ℝ)^S) →
      (∀ i, ((events (fun x ↦ (G i).Short (T i) x ∧ quartic n x ≠ b)).card : ℝ) ≤
        (2:ℝ)^((n:ℝ)-B)) →
      B ≤ n →
      logb 2 (Fintype.card I) + S + 6 ≤ (B:ℝ)/window rateFn n →
      ∃ x, quartic n x = b ∧ ∀ i, ¬(G i).Short (T i) x := by
  filter_upwards [joint_budget grow] with n estimate
  intro B I fi ni V fv G b S T low sz err fit few
  obtain ⟨ne,lt⟩ := estimate G b S T low sz err fit
  have p : (0:ℝ) < (fiber n b).card := by exact_mod_cast Finset.card_pos.mpr ne
  have bound : (Fintype.card I:ℝ) * (2:ℝ)^(S + 6 - (B:ℝ)/window rateFn n) ≤ 1 := by
    have hp : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
    calc
      _ = (2:ℝ)^(logb 2 (Fintype.card I) + (S + 6 - (B:ℝ)/window rateFn n)) := by
        rw [rpow_add (by norm_num : (0:ℝ)<2),
          rpow_logb (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ) ≠ 1) hp]
      _ ≤ (2:ℝ)^(0:ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 := rpow_zero _
  have count := (div_lt_iff₀ p).mp (lt.trans_le bound)
  rw [one_mul] at count
  by_contra! bad
  apply (not_le.mpr count)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro x hx
  have e := in_fiber.mp hx
  obtain ⟨i,hit⟩ := bad x e
  exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,by
    simpa only [quick,events,Finset.mem_filter,Finset.mem_univ,true_and] using And.intro e hit⟩

end Branching.Program.SuperlinearTime.Protected
end

noncomputable section
namespace Branching.Program.Witness.Graph
open Finset TraceBias ClockEntropy
open scoped Classical

variable {N p T : ℕ} {Q : Type} {G : Graph (Fin N) Q}
    {l : List ℕ} {ts : List Q} {q : Q} {x : W N} {u : ℕ → Word (Fin N)}

/-- Each word fits the input and is bounded in length by some capacity in the list. -/
theorem slot_spec (h : G.reads x u q l ts) (j : ℕ) (hj : j < l.length) :
    Fits x (u j) ∧ ∃ a ∈ l, (u j).length ≤ a := by
  induction l generalizing q ts with
  | nil => simp at hj
  | cons a l ih =>
    cases ts with
    | nil => exact False.elim h
    | cons t ts =>
      rw [reads] at h
      by_cases e : j = l.length
      · exact e.symm ▸ (show Fits x (u l.length) ∧ ∃ b ∈ a::l, (u l.length).length ≤ b from
          ⟨h.2.1,a,List.mem_cons_self,h.1.2⟩)
      obtain ⟨f,b,m,k⟩ := ih h.2.2 (by simp only [List.length_cons] at hj; omega)
      exact ⟨f,b,List.mem_cons_of_mem _ m,k⟩

/-- Rank by counting inputs with earlier words, including their multiplicities. -/
def slot_rank (A : Finset (W N)) (f : W N → Word (Fin N)) (x : W N) :=
  (A.filter fun z ↦ WellOrderingRel (f z) (f x)).card

variable {A : Finset (W N)} {f : W N → Word (Fin N)} {y : W N}

/-- Ranks on the realized domain strictly preserve the word order. -/
theorem rank_strict (hx : x ∈ A) (h : WellOrderingRel (f x) (f y)) :
    slot_rank A f x < slot_rank A f y := by
  apply card_lt_card
  constructor
  · intro z hz
    obtain ⟨m,u⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨m,trans_of WellOrderingRel u h⟩
  intro sub
  exact irrefl (r := WellOrderingRel) (f x)
    (mem_filter.mp (sub (mem_filter.mpr ⟨hx,h⟩))).2

/-- Finite ranks distinguish exactly the words that occur. -/
theorem rank_faithful (hx : x ∈ A) (hy : y ∈ A) :
    slot_rank A f x = slot_rank A f y ↔ f x = f y := by
  refine ⟨fun e ↦ ?_,fun h ↦ by simp only [slot_rank,h]⟩
  exact Std.Trichotomous.trichotomous (r := WellOrderingRel) _ _
    (fun h ↦ (rank_strict hx h).ne e) (fun h ↦ (rank_strict hy h).ne e.symm)

/-- Read the input on the support of a word. It agrees with a fitting word. -/
def literals (f : W N → Word (Fin N)) (x : W N) (k : Fin N) :=
  if k ∈ support (f x) then some (x k) else none

/-- Partial assignment associated with a realized rank. -/
def slot_letters (A : Finset (W N)) (f : W N → Word (Fin N)) (r : W N → ℕ)
    (b : ℕ) : Fin N → Option Bool :=
  if h : ∃ z ∈ A, r z = b then literals f h.choose else fun _ ↦ none

/-- The representative has the same literals as the given word. -/
theorem letters_eq {r : W N → ℕ} (hx : x ∈ A)
    (ok : ∀ z ∈ A, Fits z (f z))
    (faithful : ∀ a ∈ A, ∀ b ∈ A, r a = r b ↔ f a = f b) :
    slot_letters A f r (r x) = literals f x := by
  have h : ∃ z ∈ A, r z = r x := ⟨x,hx,rfl⟩
  have hz := h.choose_spec.1
  have e := (faithful _ hz _ hx).mp h.choose_spec.2
  rw [slot_letters,dite_eq_left h]
  funext k
  simp only [literals,e]
  split
  · rename_i hk
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hk
    have he : b ∈ f h.choose := by rwa [e]
    rw [(ok _ hz b he),(ok _ hx b hb)]
  rfl

variable (A) (v : W N → ℕ → Word (Fin N))

/-- Each slot has its own ranking of realized words. An earlier word must fail
on every input assigned a later word. -/
structure SlotRanks (A : Finset (W N)) (v : W N → ℕ → Word (Fin N)) (p : ℕ) where
  rank : Fin p → W N → ℕ
  faithful : ∀ i : Fin p, ∀ a ∈ A, ∀ b ∈ A, rank i a = rank i b ↔ v a i = v b i
  earlier : ∀ i : Fin p, ∀ a ∈ A, ∀ b ∈ A, rank i a < rank i b → ¬ Fits b (v a i)

/-- One way of obtaining the ranks when only a covering graph was given. -/
def firstRanks
    (ord : ∀ j < p, ∀ a ∈ A, ∀ b ∈ A, WellOrderingRel (v a j) (v b j) → ¬ Fits b (v a j)) :
    SlotRanks A v p where
  rank i := slot_rank A fun x ↦ v x i.val
  faithful i _ ha _ hb := rank_faithful (f:=fun x ↦ v x i.val) ha hb
  earlier := by
    intro i a ha b hb lt
    apply ord _ i.isLt a ha b hb
    rcases trichotomous_of WellOrderingRel (v a i.val) (v b i.val) with h|h|h
    · exact h
    · exact False.elim (lt.ne ((rank_faithful (f:=fun x ↦ v x i.val) ha hb).mpr h))
    exact False.elim ((rank_strict hb (f:=fun x ↦ v x i.val) (y:=a) h).not_ge lt.le)

/-- All restrictions use the same ranks, computed before choosing the active pool. -/
def slot_model (U : Finset (Fin N)) (B : Finset (W N)) (ne : B.Nonempty) (sub : B ⊆ A)
    (ok : ∀ x ∈ A, ∀ j < p, Fits x (v x j))
    (ord : SlotRanks A v p) :
    Model N p where
  U := U
  X := B
  f := ord.rank
  c := fun j ↦ slot_letters A (fun x ↦ v x j.val) (ord.rank j)
  ne := ne
  right := by
    intro i x hx k e he
    rw [letters_eq (sub hx) (fun z hz ↦ ok z hz _ i.isLt) (ord.faithful i)] at he
    simp only [literals] at he
    split at he
    · exact Option.some.inj he
    contradiction
  later := by
    intro i x hx y hy lt
    have no := ord.earlier i x (sub hx) y (sub hy) lt
    unfold Fits at no
    push Not at no
    obtain ⟨b,hb,bad⟩ := no
    refine ⟨b.1,b.2,?_,bad⟩
    rw [letters_eq (sub hx) (fun z hz ↦ ok z hz _ i.isLt) (ord.faithful i)]
    exact (ite_eq_left (show b.1 ∈ support (v x i.val) from List.mem_map_of_mem hb)).trans
      (congrArg some (ok x (sub hx) _ i.isLt b hb))

/-- Removing repeated literals can only reduce the load, slot by slot. -/
theorem slot_load (U : Finset (Fin N)) (B : Finset (W N)) (ne : B.Nonempty) (sub : B ⊆ A)
    (ok : ∀ x ∈ A, ∀ j < p, Fits x (v x j))
    (ord : SlotRanks A v p)
    {x : W N} (hx : x ∈ B) (j : Fin p) :
    let M := slot_model A v U B ne sub ok ord
    (univ.filter fun k ↦ (M.c j (M.f j x) k).isSome).card ≤ (v x j.val).length := by
  simp only [slot_model,letters_eq (sub hx) (f:=fun z ↦ v z j.val)
    (fun z hz ↦ ok z hz _ j.isLt) (ord.faithful j)]
  have h : (univ.filter fun k ↦ (literals (fun z ↦ v z j.val) x k).isSome) ⊆
      (support (v x j.val)).toFinset := by
    intro k hk
    have e := (mem_filter.mp hk).2
    simp [literals,apply_ite] at e
    simpa using e
  exact (card_le_card h).trans ((List.toFinset_card_le _).trans (by simp [support]))

end Branching.Program.Witness.Graph
end

noncomputable section
namespace Branching.Program.Witness.Graph
open Finset TraceBias ClockEntropy Real
open scoped Classical

variable {N p T : ℕ} {Q : Type} {G : Graph (Fin N) Q}

/-- One common endpoint class with the original slot capacities.
The same assignment of words is used for every later restriction. -/
structure Partition (G : Graph (Fin N) Q) (s : Finset (W N)) (T p : ℕ) where
  lengths : List ℕ
  endpoints : List Q
  domain : Finset (W N)
  word : W N → ℕ → Word (Fin N)
  length : lengths.length = p
  budget : lengths.sum = T
  limit : ∀ i ∈ lengths, i ≤ (T+p-1)/p
  sub : domain ⊆ s
  nonempty : domain.Nonempty
  valid : ∀ y ∈ domain, G.reads y (word y) G.source lengths endpoints
  total : ∀ y ∈ domain, (∑ j ∈ range p, (word y j).length) ≤ T
  order : SlotRanks domain word p

variable {s : Finset (W N)}

/-- The endpoint loss is paid once for all pools and all subclasses. -/
theorem partition_size [Fintype Q] (ne : s.Nonempty)
    (cover : ∀ y ∈ s, G.Short T y) (hp : 0 < p) :
    ∃ P : Partition G s T p, s.card ≤ Fintype.card Q ^ p * P.domain.card := by
  obtain ⟨l,ts,A,v,len,bu,lim,_,sub,hn,sz,valid,total,ord⟩ :=
    endpoint_words s ne cover hp
  exact ⟨⟨l,ts,A,v,len,bu,lim,sub,hn,valid,total,firstRanks A v ord⟩,sz⟩

namespace Partition
variable (P : Partition G s T p) (U : Finset (Fin N)) {B : Finset (W N)}
    (ne : B.Nonempty) (sub : B ⊆ P.domain)

/-- Each chosen word is consistent with its input. -/
theorem fit (x : W N) (hx : x ∈ P.domain) (j : ℕ) (hj : j < p) :
    Fits x (P.word x j) :=
  (slot_spec (P.valid x hx) j (P.length.symm ▸ hj)).1

/-- The ordered-label model on a subclass with a chosen active set. -/
def model := slot_model P.domain P.word U B ne sub P.fit P.order

/-- Equality of ranks on a restriction still tests equality of words. -/
theorem label_eq (i : Fin p) {x y : W N} (hx : x ∈ B) (hy : y ∈ B) :
    (P.model U ne sub).f i x = (P.model U ne sub).f i y ↔ P.word x i = P.word y i :=
  P.order.faithful i _ (sub hx) _ (sub hy)

/-- Per-slot and total costs apply at once, even when a word repeats a literal. -/
theorem charges {x : W N} (hx : x ∈ B) :
    let M := P.model U ne sub
    M.load x ≤ T ∧ ∀ i : Fin p,
      (univ.filter fun k ↦ (M.c i (M.f i x) k).isSome).card ≤ (T+p-1)/p := by
  have cost := slot_load P.domain P.word U B ne sub P.fit P.order hx
  constructor
  · refine (sum_le_sum (s:=univ) fun i _ ↦ cost i).trans ?_
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ (P.word x j).length)]
    exact P.total x (sub hx)
  intro i
  obtain ⟨b,hb,e⟩ := (slot_spec (P.valid _ (sub hx)) i.val (by rw [P.length]; exact i.isLt)).2
  exact (cost i).trans (e.trans (P.limit _ hb))

/-- Normalized mean entropy of the actual words at a prescribed mask density and time.
The two dyadic constants come from the rounding in prescribedTime. -/
theorem residual {H a θ : ℝ} (hu : 0 < U.card) (hH : 0 < H)
    (cap : (T : ℝ) ≤ H*U.card) (ha : 1 ≤ 16 * H * a) (ht : 0 < θ) (top : θ ≤ 1)
    (room : 8 * ((N : ℝ) - logb 2 B.card) ≤
      (U.card : ℝ)*θ * exp (-(2 ^ 274 * (H*a)^2))) :
    exp (-(2 ^ 155 * (H*a)^2)) ≤ (P.model U ne sub).F a θ := by
  let M := P.model U ne sub
  apply Protection.Schedule.prescribedTime M hu hH ha ht top _ room
  apply av_bound M.ne
  intro x hx
  exact ((M.load_le x).trans (Nat.cast_le.mpr (P.charges U ne sub hx).1)).trans cap

end Partition

/-- Directly from timely paths, with no certificates or load bound as data,
select a single class supporting the disclosure estimate for every pool. -/
theorem endpoint_entropy [Fintype Q] (ne : s.Nonempty)
    (cover : ∀ y ∈ s, G.Short T y) (hp : 0 < p) :
    ∃ P : Partition G s T p, s.card ≤ Fintype.card Q ^ p * P.domain.card ∧
      ∀ (U : Finset (Fin N)) (B : Finset (W N)) (nb : B.Nonempty) (sb : B ⊆ P.domain)
        (H a θ : ℝ), 0 < U.card → 0 < H → (T : ℝ) ≤ H*U.card →
          1 ≤ 16*H*a → 0 < θ → θ ≤ 1 →
          8 * ((N : ℝ) - logb 2 B.card) ≤ (U.card : ℝ)*θ * exp (-(2^274 * (H*a)^2)) →
          exp (-(2^155 * (H*a)^2)) ≤ (P.model U nb sb).F a θ := by
  obtain ⟨P,h⟩ := partition_size ne cover hp
  exact ⟨P,h,fun U _ nb sb _ _ _ ↦ P.residual U nb sb⟩

end Branching.Program.Witness.Graph
end

noncomputable section
namespace Branching.ThreeReturns
open Finset
open scoped Classical

/-- Counting with the uniform measure on the *same* finite set of colorings
for all three pools. The three failure events may be dependent. -/
theorem joint_count {X C : Type} [Fintype C] [Nonempty C] (s : Finset X)
    (h : Fin 3 → X → C → Prop) :
    (∃ c, s.card ≤ 4 * (s.filter fun x ↦ ∀ i, h i x c).card) ∨
    ∃ i, s.card ≤ 8 * (s.filter fun x ↦ Fintype.card C ≤
      8 * (univ.filter fun c ↦ ¬ h i x c).card).card := by
  by_cases he : ∃ i, s.card ≤ 8 * (s.filter fun x ↦ Fintype.card C ≤
      8 * (univ.filter fun c ↦ ¬ h i x c).card).card
  · exact Or.inr he
  left
  push Not at he
  let m := Fintype.card C
  let f (i : Fin 3) (c : C) (x : X) : ℕ := if h i x c then 0 else 1
  have few (i : Fin 3) : 4 * (∑ c, ∑ x ∈ s, f i c x) < s.card * m := by
    let B := s.filter fun x ↦ m ≤ 8 * (univ.filter fun c ↦ ¬ h i x c).card
    have step (x : X) : 8 * (∑ c, f i c x) ≤
        m + 8 * (if m ≤ 8 * (univ.filter fun c ↦ ¬ h i x c).card then m else 0) := by
      have eq : (∑ c, f i c x) = (univ.filter fun c ↦ ¬ h i x c).card := by
        simp [f,card_filter,ite_not]
      rw [eq]
      have ub : (univ.filter fun c ↦ ¬ h i x c).card ≤ m := card_le_univ _
      split <;> omega
    have a := sum_le_sum (s:=s) (fun x _ ↦ step x)
    rw [← mul_sum,sum_add_distrib,sum_const,← mul_sum,← sum_filter,sum_const,
      smul_eq_mul,smul_eq_mul] at a
    have b : 8 * B.card * m < s.card * m :=
      Nat.mul_lt_mul_of_pos_right (he i) Fintype.card_pos
    rw [mul_assoc 8] at b
    rw [sum_comm]
    change 8 * _ ≤ s.card * m + 8 * (B.card * m) at a
    omega
  by_contra! bad
  let g (c : C) (x : X) : ℕ := if ∀ i, h i x c then 1 else 0
  have cover (c : C) (x : X) : 1 ≤ g c x + ∑ i, f i c x := by
    by_cases ok : ∀ i, h i x c
    · simp [g,ok]
    push Not at ok
    obtain ⟨i,hi⟩ := ok
    exact le_add_left (le_trans (by simp [f,hi] : 1 ≤ f i c x)
      (single_le_sum (f:=fun j ↦ f j c x) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)))
  have per (c : C) : 3 * s.card < 4 * (∑ i, ∑ x ∈ s, f i c x) := by
    have a := sum_le_sum (s:=s) (fun x _ ↦ cover c x)
    rw [sum_const,smul_eq_mul,mul_one,sum_add_distrib,sum_comm (f:=fun x i ↦ f i c x)] at a
    have b := bad c
    rw [card_filter] at b
    unfold g at a
    omega
  have low := sum_lt_sum_of_nonempty univ_nonempty (fun c _ ↦ per c)
  rw [sum_const,card_univ,smul_eq_mul,← mul_sum,sum_comm] at low
  have up := sum_lt_sum_of_nonempty univ_nonempty (fun i _ ↦ few i)
  rw [← mul_sum,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at up
  exact (lt_irrefl _ (low.trans_le (up.le.trans (by unfold m; exact le_of_eq (by ring)))))
end Branching.ThreeReturns
end

noncomputable section
namespace Branching.Program.Witness.Graph
open Finset TraceBias ThreeReturns ThreeReturns.Walk Real
open scoped Classical
variable {Z A : Type}

/-- Membership and agreement on the visible slots suffice for a return. -/
theorem in_success [Fintype A] {s : Finset (Bits Z)} {v : Bits Z → ℕ → Word Z}
    {c : ℕ → Fin 3} {p : ℕ} {z : Bits Z → Fin 3 → A → Bits Z} {x i d}
    (hy : z x i d ∈ s) (eq : ∀ j < p, i ≠ c j → v (z x i d) j = v x j) :
    d ∈ success s v c p z x i := mem_filter.mpr ⟨mem_univ _,hy,eq⟩

variable {X I : Type} [Fintype I] [Fintype X] {Q : Type} {t p T : ℕ}

/-- Flip bits of the specified pool according to a string with replacement. -/
def change (w : Fin 3 → I ↪ X) (x : Bits X) (i : Fin 3) (d : Fin (2*t) → I) :=
  endpoint (bitStep (w i)) d x

omit [Fintype I] [Fintype X] in
/-- Coordinates outside the pool stay fixed. -/
theorem unchanged_off_pool (w : I ↪ X) (x : Bits X) (d : Fin t → I) (k : X)
    (h : ∀ u, w u ≠ k) : endpoint (bitStep w) d x k = x k := by
  induction t generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [endpoint,ih]
    simp [bitStep,Cube.flip,Ne.symm (h _)]

/-- A finite tag for equality of the visible tuples, even if the set of
all possible test words is infinite. -/
def visible (s : Finset (Bits X)) (v : Bits X → ℕ → Word X)
    (c : ℕ → Fin 3) (p : ℕ) (i : Fin 3) (x : Bits X) :=
  s.filter fun y ↦ ∀ j < p, i ≠ c j → v y j = v x j

omit [Fintype X] in
/-- Equality of tags implies agreement at each visible slot. -/
theorem visible_eq (s : Finset (Bits X)) (v : Bits X → ℕ → Word X)
    (c : ℕ → Fin 3) (i : Fin 3) (x y : Bits X) (hy : y ∈ s)
    (h : visible s v c p i y = visible s v c p i x) :
    ∀ j < p, i ≠ c j → v y j = v x j := by
  have a : y ∈ visible s v c p i y := mem_filter.mpr ⟨hy,fun _ _ _ ↦ rfl⟩
  rw [h] at a
  exact (mem_filter.mp a).2

/-- Fewer than the specified number of strings return. -/
def scarce (s : Finset (Bits X)) (v : Bits X → ℕ → Word X)
    (w : Fin 3 → I ↪ X) (p t r : ℕ) (i : Fin 3) (x : Bits X) (c : ℕ → Fin 3) :=
  (success s v c p (change (t:=t) w) x i).card < r

/-- Bad centers force a strict entropy loss on every nonempty subclass
on which the same disclosure is bad. The logarithms are in nats. -/
theorem scarce_entropy (s : Finset (Bits X)) (v : Bits X → ℕ → Word X)
    (w : Fin 3 → I ↪ X) (c : ℕ → Fin 3) (i : Fin 3) {r : ℕ}
    {a : ℝ} (hp : 0 < a) (hu : a ≤ 1) (ht : 0 < t)
    (small : 4*(t:ℝ) ≤ Fintype.card I*a)
    (level : (r:ℝ) ≤ ((Fintype.card I:ℝ)*a/4)^(2*t))
    (B : Finset (Bits X)) (ne : B.Nonempty) (sub : B ⊆ s)
    (bad : ∀ x ∈ B, scarce s v w p t r i x c) :
    (∑ x ∈ B, ∑ l : Fin t ↪ I, log ((cell (w i) B (visible s v c p i) x l).card : ℝ))
        < (B.card:ℝ)*Fintype.card (Fin t ↪ I)*(a*t) := by
  by_contra! h
  obtain ⟨x,hx,hits⟩ := return_from_entropy (w i) B ne (visible s v c p i) hp hu ht small h
  refine (not_lt.mpr (le_trans ?_ (Nat.cast_le.mpr (bad x hx).le |>.trans level))) hits
  apply Nat.cast_le.mpr
  apply card_le_card
  intro d hd
  simp only [mem_filter,mem_univ,true_and] at hd
  apply in_success
  · exact sub hd.1
  · exact visible_eq _ _ _ _ _ _ (sub hd.1) hd.2
end Branching.Program.Witness.Graph
end

noncomputable section
namespace Branching.Program.Witness.Graph
open Finset TraceBias ThreeReturns ThreeReturns.Walk Real
open scoped Classical
variable {X I : Type} [Fintype I] [Fintype X] {Q : Type} {t p T : ℕ}

/-- Extend a coloring to all indices of the word stream. -/
def shade (c : Fin p → Fin 3) (j : ℕ) : Fin 3 :=
  if h : j < p then c ⟨j,h⟩ else 0

/-- Either a coloring gives the quarter-domain contribution less the timely error
term, or at least an eighth of the centers have bad probability at least an eighth
in one pool, with low cell entropy on every nonempty common bad class.
This dichotomy requires no return or entropy premise. -/
theorem return_dichotomy {G : Graph X Q} {l : List ℕ} {ts : List Q}
    (s : Finset (Bits X)) (v : Bits X → ℕ → Word X)
    (w : Fin 3 → I ↪ X) (target : Bits X → Prop)
    (budget : l.sum = T) (length : l.length = p)
    (valid : ∀ y ∈ s, G.reads y (v y) G.source l ts)
    (sep : ∀ i k, i ≠ k → ∀ u b, w i u ≠ w k b)
    (pos : ∀ y ∈ s, target y) {a : ℝ} (hp : 0 < a) (hu : a ≤ 1) (ht : 0 < t)
    (small : 4*(t:ℝ) ≤ Fintype.card I*a)
    {r : ℕ} (level : (r:ℝ) ≤ ((Fintype.card I:ℝ)*a/4)^(2*t)) :
    (∃ c : Fin p → Fin 3,
      (s.card:ℝ)/4 * r^3 -
        (univ.filter (fun y ↦ G.Short T y ∧ ¬target y)).card *
            (Fintype.card (Fin (2*t) → I):ℝ)^3 ≤
          ∑ y, (if target y then (1:ℝ) else -1)*
            (triples s v (shade c) p (change (t:=t) w) y).card) ∨
    (∃ i : Fin 3,
      s.card ≤ 8 * (s.filter fun x ↦ Fintype.card (Fin p → Fin 3) ≤
        8 * (univ.filter fun c : Fin p → Fin 3 ↦ scarce s v w p t r i x (shade c)).card).card ∧
      ∀ (c : Fin p → Fin 3) (B : Finset (Bits X)), B.Nonempty → B ⊆ s →
        (∀ x ∈ B, scarce s v w p t r i x (shade c)) →
        (∑ x ∈ B, ∑ d : Fin t ↪ I,
          log ((cell (w i) B (visible s v (shade c) p i) x d).card : ℝ))
          < (B.card:ℝ)*Fintype.card (Fin t ↪ I)*(a*t)) := by
  let h := fun (i : Fin 3) x (c : Fin p → Fin 3) ↦
    r ≤ (success s v (shade c) p (change (t:=t) w) x i).card
  rcases joint_count s h with ⟨c,hc⟩|⟨i,hi⟩
  · left
    let B := s.filter fun x ↦ ∀ i, h i x c
    have bp : (s.card:ℝ)/4 ≤ B.card := by
      rw [div_le_iff₀ (by norm_num : (0:ℝ)<4),mul_comm]
      norm_cast
      convert! hc using 4
    have disj (x : Bits X) (i k) (hik : i ≠ k) (d e : Fin (2*t) → I) (j : X) :
        x j = change w x i d j ∨ x j = change w x k e j := by
      by_cases hj : ∀ u, w i u ≠ j
      · exact Or.inl (unchanged_off_pool _ _ d j hj).symm
      push Not at hj
      obtain ⟨u,hu'⟩ := hj
      exact Or.inr (unchanged_off_pool _ _ e j
        (fun b eq ↦ sep i k hik u b (hu'.trans eq.symm))).symm
    have ret (y) (hy : y ∈ B) (j : Fin 3) :
        r ≤ (success s v (shade c) l.length (change (t:=t) w) y j).card := by
      rw [length]
      exact (mem_filter.mp hy).2 j
    have b := signed_splice s B v (shade c) (change (t:=t) w) target budget valid
      disj (fun y hy ↦ pos y (mem_filter.mp hy).1) ret
    rw [length] at b
    exact ⟨c,(sub_le_sub (mul_le_mul_of_nonneg_right bp (by positivity)) (le_refl _)).trans b⟩
  · right
    refine ⟨i,?_,fun c _ ne sub bad ↦
      scarce_entropy s v w (shade c) i hp hu ht small level _ ne sub bad⟩
    simp only [h,not_le] at hi
    unfold scarce
    convert! hi using 4
    congr!

end Branching.Program.Witness.Graph
end

noncomputable section
namespace Branching.Program.ClockEntropy
open Finset Real Ordered History
open scoped Classical
variable {n p : ℕ} {A B : Type}

/-- A code for an added observation can use a reference law independent of
the old transcript. No independence is required of the observations. -/
theorem transcript_cost (X : Cell (Fin n)) (ne : X.Nonempty) (z : W n → B)
    (m : B → ℝ) (pos : ∀ x ∈ X, 0 < m (z x))
    (total : ∑ j ∈ X.image z, m j ≤ 1) :
    bits X + av X (fun x ↦ logb 2 (m (z x))) ≤
      av X (fun x ↦ bits (X.filter fun y ↦ z y = z x)) := by
  let Y := fun x ↦ X.filter fun y ↦ z y = z x
  let w := fun x ↦ X.card * m (z x) / (Y x).card
  have px : (0:ℝ)<X.card := by exact_mod_cast ne.card_pos
  have nz (x) (hx : x ∈ X) : (0:ℝ) < (Y x).card := by
    exact_mod_cast card_pos.mpr (show (Y x).Nonempty from ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩)
  have mass : ∑ x ∈ X, w x ≤ ∑ _ ∈ X, (1:ℝ) := by
    rw [← sum_fiberwise_of_maps_to (t:=X.image z) (g:=z) (fun x hx ↦ mem_image_of_mem z hx) w]
    have step (j) (hj : j ∈ X.image z) :
        ∑ x ∈ X.filter (fun y ↦ z y = j), w x = X.card*m j := by
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
      calc
        _ = ∑ _ ∈ Y x, X.card*m (z x)/(Y x).card := by
          apply sum_congr rfl
          intro y hy
          unfold w Y
          rw [(mem_filter.mp hy).2]
        _ = _ := by rw [sum_const,nsmul_eq_mul,mul_div_cancel₀ _ (nz x hx).ne']
    rw [sum_congr rfl step,← mul_sum,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left total px.le
  have h := logsum X (fun _ ↦ 1) w (fun _ _ ↦ one_pos)
    (fun x hx ↦ div_pos (mul_pos px (pos x hx)) (nz x hx)) mass
  have eq (x) (hx : x ∈ X) : info 1 (w x) =
      bits (Y x) - (bits X + logb 2 (m (z x))) := by
    rw [info,logb_one]
    unfold w bits
    rw [logb_div (mul_pos px (pos x hx)).ne' (nz x hx).ne',
      logb_mul px.ne' (pos x hx).ne']
    ring
  rw [sum_congr rfl eq] at h
  have good : 0 ≤ av X (fun x ↦ bits (Y x) - (bits X + logb 2 (m (z x)))) :=
    div_nonneg h px.le
  rw [av_sub,av_add,av_const ne] at good
  exact sub_nonneg.mp good

/-- Disclosing a choice among at most 2^p options costs at most p bits
even after observing a transcript and the exterior. -/
theorem disclose_choice (X : Cell (Fin n)) (z : W n → A)
    (D : List (Fin n)) (f : W n → B) (ne : X.Nonempty)
    (size : (X.image f).card ≤ 2^p) :
    av X (fun x ↦ bits (cell X z D x)) - p ≤
      av X (fun x ↦ bits (cell X (fun y ↦ (z y,f y)) D x)) := by
  let V := cell X z D
  let g := fun x ↦ bits (cell X (fun y ↦ (z y,f y)) D x)
  have step (x) (hx : x ∈ X) : bits (V x) - p ≤ av (V x) g := by
    have sub : V x ⊆ X := fun _ h ↦ (cell_iff.mp h).1
    have nx : (V x).Nonempty := ⟨x,inside z D hx⟩
    have bd : ∑ _ ∈ (V x).image f, (1:ℝ)/2^p ≤ 1 := by
      rw [sum_const,nsmul_eq_mul,mul_one_div,div_le_one (by positivity : (0:ℝ)<2^p)]
      exact_mod_cast (card_le_card (image_mono sub (f:=f))).trans size
    have low := transcript_cost _ nx f (fun _ ↦ 1/2^p) (by intros; positivity) bd
    have price : logb 2 ((1:ℝ)/2^p) = -(p:ℝ) := by
      rw [logb_div one_ne_zero (by positivity),logb_one,← rpow_natCast,
          logb_rpow_eq_mul_logb_of_pos (by norm_num),baseLog]
      ring
    rw [av_const nx,price,← sub_eq_add_neg] at low
    refine low.trans_eq (av_eq ?_)
    intro y hy
    apply congrArg bits
    rw [show V x = cell X z D y from (same hy).symm]
    ext w
    simp only [mem_filter,cell_iff,Prod.mk.injEq]
    tauto
  have q := av_le step
  rw [av_sub,av_const ne] at q
  exact q.trans_eq (tower X z D (fun _ ↦ g))

end Branching.Program.ClockEntropy
end

noncomputable section
namespace Branching.Program.ClockEntropy
open Finset Real Ordered History
open scoped Classical
variable {n p : ℕ} {A B : Type}

/-- Inside an outside-value fiber, the entropy lost by adding a tuple
is at most the unconditional entropy of the tuple on that fiber. -/
theorem refine_cost (X : Cell (Fin n)) (ne : X.Nonempty)
    (z : W n → A) (f : W n → B) (D : List (Fin n)) :
    av X (fun x ↦ bits (cell X z D x)) -
      av X (fun x ↦ bits (cell X (fun y ↦ (z y,f y)) D x)) ≤
    bits X - av X (fun x ↦ bits (X.filter fun y ↦ f y = f x)) := by
  let m := fun j ↦ ((X.filter fun x ↦ f x = j).card:ℝ)/X.card
  have px : (0:ℝ)<X.card := by exact_mod_cast ne.card_pos
  have norm : ∑ j ∈ X.image f, m j = 1 := by
    unfold m
    have e := sum_fiberwise_of_maps_to (s:=X) (t:=X.image f) (g:=f)
      (fun x hx ↦ mem_image_of_mem f hx) (fun _ ↦ (1:ℝ))
    simp only [sum_const,nsmul_eq_mul,mul_one] at e
    rw [← sum_div,e,div_self px.ne']
  let g := fun x ↦ bits (cell X (fun y ↦ (z y,f y)) D x)
  let v := fun x ↦ bits (X.filter fun y ↦ f y = f x)
  have step (x) (hx : x ∈ X) :
      bits (cell X z D x) + (av (cell X z D x) v - bits X) ≤ av (cell X z D x) g := by
    let V := cell X z D x
    have nx : V.Nonempty := ⟨x,inside z D hx⟩
    have sub : V ⊆ X := fun _ h ↦ (cell_iff.mp h).1
    have nz (y) (hy : y ∈ V) : (0:ℝ) < (X.filter fun u ↦ f u = f y).card := by
      exact_mod_cast card_pos.mpr (show (X.filter fun u ↦ f u = f y).Nonempty from
        ⟨y,mem_filter.mpr ⟨sub hy,rfl⟩⟩)
    have b := transcript_cost V nx f m (fun y hy ↦ div_pos (nz y hy) px)
      ((sum_le_sum_of_subset_of_nonneg (image_mono (f:=f) sub)
        (fun _ _ _ ↦ by unfold m; positivity)).trans_eq norm)
    have eq : av V (fun y ↦ logb 2 (m (f y))) = av V v - bits X := by
      rw [← av_const nx (bits X),← av_sub]
      exact av_eq (fun y hy ↦ logb_div (nz y hy).ne' px.ne')
    rw [eq] at b
    refine b.trans_eq (av_eq ?_)
    intro y hy
    unfold g
    apply congrArg bits
    rw [show V = cell X z D y from (same hy).symm]
    ext u
    simp only [mem_filter,cell_iff,Prod.mk.injEq]
    tauto
  have h := av_le step
  rw [av_add,av_sub,av_const ne,tower X z D (fun _ ↦ v),tower X z D (fun _ ↦ g)] at h
  unfold g v at h
  linarith

namespace Model
variable (M : Model n p)

/-- On a fixed conditional support, pay the fair product divergence
and three bits for each hidden literal touched by the added labels. -/
theorem extra_cost (X : Cell (Fin n)) (ne : X.Nonempty) (sub : X ⊆ M.X)
    (S : Finset (Fin n)) (fixed : ∀ x ∈ X, ∀ y ∈ X, ∀ k ∉ S, x k = y k)
    (B : List (Fin p)) :
    bits X - av X (fun x ↦ bits (X.filter fun y ↦ M.tag B y = M.tag B x)) ≤
    S.card - bits X + av X (fun x ↦ ∑ k ∈ S, if M.Hit B x k then (3:ℝ) else 0) := by
  have e := splitPrice X ne (fair n) (by norm_num : (0:ℝ)<1/2)
    (by norm_num) S (M.tag B) (M.stamp B) (M.ordered B sub S fixed)
  simp only [fair_log X ne,sum_const,nsmul_eq_mul,mul_one,
    show (1:ℝ)/2/(1-1/2) = 1 by norm_num,one_mul] at e
  refine e.trans (add_le_add (le_refl _) (av_le ?_))
  intro x hx
  apply sum_le_sum
  intro k _
  rw [M.stamp_eq (sub hx)]
  split
  · exact half_price
  · simp [literal]

end Model
end Branching.Program.ClockEntropy
end

noncomputable section
namespace Branching.Program.ClockEntropy.Model
open Finset Real Ordered History
open scoped Classical
variable {n p : ℕ} {A : Type} (M : Model n p)

/-- Average over inputs at a fixed mask. The two p terms pay for disclosing a choice
after the old transcript and for the deficit on the choice fiber. The input bits
may be dependent, and the selector may read the entire input. -/
theorem adaptive (D : List (Fin n)) (nd : D.Nodup) (B : List (Fin p))
    (choose : W n → A) (extra : A → List (Fin p))
    (size : (M.X.image choose).card ≤ 2^p) :
    let z := fun x ↦ (choose x,M.tag B x,M.tag (extra (choose x)) x)
    let cost := fun x ↦ ∑ k ∈ D.toFinset, if M.Hit (extra (choose x)) x k then (3:ℝ) else 0
    av M.X (fun x ↦ bits (M.Y D B x)) - ((n:ℝ)-bits M.X) - 2*p - av M.X cost ≤
      av M.X (fun x ↦ bits (cell M.X z D x)) := by
  intro z cost
  let U := cell M.X choose D
  let a := fun y ↦ bits (cell M.X (fun u ↦ (M.tag B u,choose u)) D y)
  let b := fun y ↦ bits (cell M.X z D y)
  have initial : av M.X (fun x ↦ bits (M.Y D B x)) - p ≤ av M.X a :=
    disclose_choice _ _ _ _ M.ne size
  have deficit : (D.length:ℝ) - (n - bits M.X) - p ≤ av M.X (fun x ↦ bits (U x)) := by
    have h := disclose_choice M.X (fun _ ↦ (0:ℕ)) D choose M.ne size
    refine (sub_le_sub (exterior _ M.ne D nd) (le_refl _)).trans (h.trans_eq (av_eq ?_))
    intro y _
    apply congrArg bits
    ext v
    simp only [cell_iff,U,Prod.mk.injEq,true_and]
  have step (x) (hx : x ∈ M.X) :
      av (U x) a - av (U x) b ≤ D.length - bits (U x) + av (U x) cost := by
    let V := U x
    have nx : V.Nonempty := ⟨x,inside choose D hx⟩
    have sub : V ⊆ M.X := fun _ h ↦ (cell_iff.mp h).1
    have fixed : ∀ y ∈ V, ∀ u ∈ V, ∀ k ∉ D.toFinset, y k = u k := by
      intro y hy u hu k hk
      have out := mt List.mem_toFinset.mpr hk
      exact ((cell_iff.mp hy).2.2 k out).trans ((cell_iff.mp hu).2.2 k out).symm
    let J := extra (choose x)
    have charge := refine_cost V nx (M.tag B) (M.tag J) D
    have extraBill := M.extra_cost V nx sub D.toFinset fixed J
    rw [List.toFinset_card_of_nodup nd] at extraBill
    have old (y) (hy : y ∈ V) :
        bits (cell V (M.tag B) D y) = a y := by
      unfold a
      apply congrArg bits
      rw [show V = cell M.X choose D y from (same hy).symm]
      ext u
      simp only [cell_iff,Prod.mk.injEq]
      tauto
    have both (y) (hy : y ∈ V) :
        bits (cell V (fun u ↦ (M.tag B u,M.tag J u)) D y) = b y := by
      unfold b
      apply congrArg bits
      rw [show V = cell M.X choose D y from (same hy).symm]
      have cy := (cell_iff.mp hy).2.1
      ext u
      simp only [cell_iff,z,Prod.mk.injEq]
      by_cases eq : choose u = choose y
      · simp only [eq,cy,J,true_and]
        tauto
      · simp [eq]
    have paid : av V (fun y ↦ ∑ k ∈ D.toFinset, if M.Hit J y k then (3:ℝ) else 0) =
        av V cost := by
      refine av_eq (fun y hy ↦ ?_)
      unfold cost J
      rw [(cell_iff.mp hy).2.1]
    rw [av_eq old,av_eq both] at charge
    rw [paid] at extraBill
    apply charge.trans
    convert! extraBill using 3
    congr!
  have h := av_le step
  unfold U at h
  rw [av_sub,av_add,av_sub,av_const M.ne,tower M.X choose D (fun _ ↦ a),
    tower M.X choose D (fun _ ↦ b),tower M.X choose D (fun _ ↦ cost)] at h
  unfold U at deficit
  change _ ≤ av M.X b
  linarith only [initial,deficit,h]

end Branching.Program.ClockEntropy.Model
end

noncomputable section
namespace Branching.Program.SuperlinearTime
open Real

/-- A squared logarithmic loss still gives every fixed exponent
below two thirds. The multiplicative constant depends on C and the exponent. -/
theorem subcritical_exponent {b : ℝ} (hb : 0 < b) (top : b < 2/3) (C : ℝ) (hc : 0 ≤ C) :
    ∃ A : ℝ, 0 < A ∧ ∀ G K : ℝ, 0 ≤ G → 1 ≤ K →
      G ≤ C * K^((3:ℝ)/2) * (1 + log K)^2 → G^b ≤ A * K := by
  let u := (1/b - 3/2)/2
  have up : 0 < u := by
    have a : 3/2 < 1/b := (lt_div_iff₀ hb).mpr (by linarith)
    unfold u
    linarith
  let D := (C+1)*(1+1/u)^2
  have dp : 0 < D := by unfold D; positivity
  refine ⟨D^b,by positivity,?_⟩
  intro G K hg hk h
  have kp : 0 < K := by linarith
  have one : 1 ≤ K^u := Real.one_le_rpow hk up.le
  have logcap : 1 + log K ≤ (1 + 1/u)*K^u := by
    have a := log_le_sub_one_of_pos (rpow_pos_of_pos kp u)
    rw [log_rpow kp] at a
    rw [add_mul,one_mul,one_div,inv_mul_eq_div]
    exact add_le_add one ((le_div_iff₀ up).mpr (by linarith))
  have cap : G ≤ D * K^(1/b) := by
    calc
      _ ≤ _ := h
      _ ≤ (C+1) * K^((3:ℝ)/2) * ((1 + 1/u)*K^u)^2 := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        · exact pow_le_pow_left₀ (add_nonneg zero_le_one (log_nonneg hk)) logcap _
        · positivity
        · positivity
      _ = _ := by
        have e : 1/b = 3/2 + u + u := by unfold u; ring
        rw [e,rpow_add kp,rpow_add kp]
        unfold D
        ring
  refine (rpow_le_rpow hg cap hb.le).trans_eq ?_
  rw [mul_rpow dp.le (by positivity),← rpow_mul kp.le,div_mul_cancel₀ _ hb.ne',rpow_one]

end Branching.Program.SuperlinearTime
end

noncomputable section
namespace Branching.Program.Witness.Graph.Partition
open Finset TraceBias ClockEntropy Real History
open scoped Classical
variable {N p T t : ℕ} {Q I : Type} [Fintype I] {G : Graph (Fin N) Q}
    {s A : Finset (W N)} (P : Partition G s T p) (U : Finset (Fin N))
    (ne : A.Nonempty) (sub : A ⊆ P.domain)

/-- The complement of the newly visible slots, in the hidden-list convention. -/
def unchangedSlots (B : List (Fin p)) (b : Fin p → Bool) :=
  (univ.filter fun j ↦ j ∉ B ∨ b j = true).toList

/-- Slots hidden from one pool in a ternary coloring. -/
def flags (i : Fin 3) (c : Fin p → Fin 3) (j : Fin p) : Bool := decide (i = c j)

/-- Mask produced by an injection of the sampled addresses. -/
def coordinates (w : I ↪ Fin N) (l : Fin t ↪ I) :=
  (univ.image fun j ↦ w (l j)).toList

/-- Walk cell in a fiber of the chosen mask, with the actual visible tag. -/
def selectedCell (A : Finset (W N)) (pick : W N → Fin p → Fin 3) (i : Fin 3)
    (w : I ↪ Fin N) (l : Fin t ↪ I) (x : W N) :=
  ThreeReturns.Walk.cell w (A.filter fun y ↦ flags i (pick y) = flags i (pick x))
    (visible P.domain P.word (shade (pick x)) p i) x l

omit [Fintype I] in
/-- The posterior cell for the chosen mask is contained in an actual
walk cell. The selected coloring can be an arbitrary function of the input. -/
theorem selected_subset (B : List (Fin p)) (pick : W N → Fin p → Fin 3) (i : Fin 3)
    (w : I ↪ Fin N) (l : Fin t ↪ I) {x : W N} (hx : x ∈ A) :
    let M := P.model U ne sub
    let b := fun y ↦ flags i (pick y)
    let z := fun y ↦ (b y,M.tag B y,M.tag (unchangedSlots B (b y)) y)
    cell A z (coordinates w l) x ⊆ P.selectedCell A pick i w l x := by
  intro M b z y hy
  obtain ⟨ha,eq,ext⟩ := cell_iff.mp hy
  simp only [z,Prod.mk.injEq] at eq
  have sameWord (j : ℕ) (hj : j < p) (off : i ≠ shade (pick x) j) :
      P.word y j = P.word x j := by
    let k : Fin p := ⟨j,hj⟩
    refine (P.label_eq U ne sub k ha hx).mp ?_
    by_cases hk : k ∈ B
    · have e := eq.2.2
      rw [eq.1] at e
      apply (M.tag_eq ha hx _).mp e k
      have away : i ≠ pick x k := by simpa [shade,hj,k] using off
      simp [unchangedSlots,hk,b,flags,away]
    · exact (M.tag_eq ha hx B).mp eq.2.1 k hk
  simp only [selectedCell,ThreeReturns.Walk.cell,mem_filter]
  refine ⟨⟨ha,eq.1⟩,?_,?_⟩
  · unfold visible
    ext h
    simp only [mem_filter]
    exact and_congr_right fun _ ↦ forall_congr' fun j ↦ forall_congr' fun hj ↦
      forall_congr' fun off ↦ by rw [sameWord j hj off]
  · intro k out
    apply ext k
    simpa [coordinates] using out

omit [Fintype I] in
/-- A fixed-mask upper bound on the charge for the actual visible words on a subclass
of timely witnesses. No product assumption is made on that subclass. -/
theorem selected_entropy (B : List (Fin p)) (pick : W N → Fin p → Fin 3)
    (i : Fin 3) (w : I ↪ Fin N) (l : Fin t ↪ I) :
    let D := coordinates w l
    let M := P.model U ne sub
    let cost := fun x ↦ ∑ k ∈ D.toFinset,
      if M.Hit (unchangedSlots B (flags i (pick x))) x k then (3:ℝ) else 0
    av A (fun x ↦ bits (M.Y D B x)) - ((N:ℝ)-bits A) - 2*p - av A cost ≤
      av A (fun x ↦ bits (P.selectedCell A pick i w l x)) := by
  intro D M cost
  let f := fun y ↦ flags i (pick y)
  have bound : (A.image f).card ≤ 2^p := by
    simpa [Fintype.card_fun] using card_le_univ (A.image f)
  have nd : D.Nodup := Finset.nodup_toList _
  refine (M.adaptive D nd B f (unchangedSlots B) ?_).trans (av_le ?_)
  · convert! bound using 3
  intro x hx
  let z := fun y ↦ (f y,M.tag B y,M.tag (unchangedSlots B (f y)) y)
  have pos : 0 < (cell A z D x).card := card_pos.mpr ⟨x,inside _ _ hx⟩
  exact logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (by exact_mod_cast pos : (0:ℝ)<(cell A z D x).card)
    (Nat.cast_le.mpr (card_le_card (P.selected_subset U ne sub B pick i w l hx)))

end Branching.Program.Witness.Graph.Partition
end

noncomputable section
namespace Branching.Program.Witness.Graph.Partition
open Finset TraceBias ClockEntropy Real
open scoped Classical
/-- A successful walk gives back the domain test and all visible equalities. -/
theorem success_spec {Z D : Type} [Fintype D] {s : Finset (Bits Z)}
    {v : Bits Z → ℕ → Word Z} {c : ℕ → Fin 3} {p : ℕ}
    {z : Bits Z → Fin 3 → D → Bits Z} {x i d}
    (h : d ∈ success s v c p z x i) :
    z x i d ∈ s ∧ ∀ j < p, i ≠ c j → v (z x i d) j = v x j := (mem_filter.mp h).2

variable {N p T t : ℕ} {Q I : Type} [Fintype I] {G : Graph (Fin N) Q}
    {s A : Finset (W N)} (P : Partition G s T p) (U : Finset (Fin N))
    (ne : A.Nonempty) (sub : A ⊆ P.domain)

/-- Fixing a color mask fixes the visible tag on its complementary slots. -/
theorem same_visible {c d : Fin p → Fin 3} {i : Fin 3}
    (eq : flags i c = flags i d) :
    visible P.domain P.word (shade c) p i = visible P.domain P.word (shade d) p i := by
  funext x
  unfold visible
  ext y
  simp only [mem_filter]
  apply and_congr_right
  intro _
  refine forall_congr' fun j ↦ forall_congr' fun hj ↦ ?_
  have iff : i = shade c j ↔ i = shade d j := by
    simpa [shade,hj,flags] using congrFun eq ⟨j,hj⟩
  exact imp_congr (not_congr iff) Iff.rfl

/-- A selector of bad masks on a nonempty subclass forces a strict
upper bound after averaging over injections. The bound holds for every
original disclosure, even before averaging over the original colors. -/
theorem bad_disclosure (B : List (Fin p)) (pick : W N → Fin p → Fin 3)
    (i : Fin 3) (w : Fin 3 → I ↪ Fin N)
    {a : ℝ} (hp : 0 < a) (hu : a ≤ 1) (ht : 0 < t)
    (small : 4*(t:ℝ) ≤ Fintype.card I*a)
    {r : ℕ} (level : (r:ℝ) ≤ ((Fintype.card I:ℝ)*a/4)^(2*t))
    (bad : ∀ x ∈ A, scarce P.domain P.word w p t r i x (shade (pick x))) :
    let M := P.model U ne sub
    let cost := fun (D : List (Fin N)) x ↦ ∑ k ∈ D.toFinset,
      if M.Hit (unchangedSlots B (flags i (pick x))) x k then (3:ℝ) else 0
    (∑ l : Fin t ↪ I, let D := coordinates (w i) l
      (av A (fun x ↦ bits (M.Y D B x)) - ((N:ℝ)-bits A) - 2*p - av A (cost D)) * log 2) <
      Fintype.card (Fin t ↪ I)*(a*t) := by
  intro M cost
  let f := fun y ↦ flags i (pick y)
  let Y := fun j ↦ A.filter fun y ↦ f y = j
  let H := fun (x : W N) (l : Fin t ↪ I) ↦
    log ((P.selectedCell A pick i (w i) l x).card:ℝ)
  have per (j) (hj : j ∈ A.image f) :
      (∑ x ∈ Y j, ∑ l, H x l) <
        (Y j).card * (Fintype.card (Fin t ↪ I):ℝ) * (a*t) := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
    have ny : (Y (f y)).Nonempty := ⟨y,mem_filter.mpr ⟨hy,rfl⟩⟩
    have sy : Y (f y) ⊆ P.domain := fun _ h ↦ sub (mem_filter.mp h).1
    have few (x) (hx : x ∈ Y (f y)) :
        scarce P.domain P.word w p t r i x (shade (pick y)) := by
      have h := bad x (mem_filter.mp hx).1
      have eq := (mem_filter.mp hx).2
      refine lt_of_le_of_lt (card_le_card ?_) h
      intro d hd
      apply in_success
      · exact (success_spec hd).1
      · intro u hu hi
        have iff : i = shade (pick x) u ↔ i = shade (pick y) u := by
          simpa [f,flags,shade,hu] using congrFun eq ⟨u,hu⟩
        exact (success_spec hd).2 u hu (mt iff.mpr hi)
    refine lt_of_eq_of_lt ?_ (scarce_entropy _ _ _ _ _ hp hu ht small level _ ny sy few)
    refine sum_congr rfl fun x hx ↦ sum_congr rfl fun l _ ↦ ?_
    have eq : flags i (pick x) = flags i (pick y) := (mem_filter.mp hx).2
    unfold H selectedCell
    rw [P.same_visible eq,eq]
  have total := sum_lt_sum_of_nonempty (ne.image f) per
  have counts := sum_fiberwise_of_maps_to (s:=A) (t:=A.image f) (g:=f)
    (fun x hx ↦ mem_image_of_mem f hx) (fun _ ↦ (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at counts
  unfold Y at total
  rw [sum_fiberwise_of_maps_to (fun x hx ↦ mem_image_of_mem f hx),← sum_mul,← sum_mul,
    counts,sum_comm] at total
  have pos : (0:ℝ) < A.card := by exact_mod_cast ne.card_pos
  rw [mul_assoc (A.card:ℝ),mul_comm (A.card:ℝ)] at total
  apply lt_of_le_of_lt _ ((div_lt_iff₀ pos).mpr total)
  rw [sum_div]
  refine sum_le_sum fun l _ ↦ ?_
  refine (mul_le_mul_of_nonneg_right (P.selected_entropy U ne sub B pick i (w i) l)
    (log_pos (by norm_num : (1:ℝ)<2)).le).trans_eq ?_
  unfold av H bits
  rw [div_mul_eq_mul_div,Finset.sum_mul]
  refine congrArg (fun z : ℝ ↦ z/A.card) (sum_congr rfl fun x _ ↦ ?_)
  exact div_mul_cancel₀ _ (log_pos (by norm_num : (1:ℝ)<2)).ne'

end Branching.Program.Witness.Graph.Partition
end

/-! ## Counting tagged midpoints -/

noncomputable section
namespace Branching.ThreeReturns.Walk
open Finset
open scoped Classical

variable {X I C : Type} [Fintype X] [Fintype I] [Fintype C]

/-- Count all length-t words ending in a prescribed set of state-tag pairs.
The set can discard arbitrary routes and need not contain all possible endpoints. -/
def routed (u : I → X → X) (A : Finset X) (f : X → C) (t : ℕ)
    (B : Finset (X × C)) : ℝ :=
  ∑ x ∈ A, ∑ d : Fin t → I, if (endpoint u d x, f x) ∈ B then (1 : ℝ) else 0

/-- Moving one reversible walk across the pairing counts identical midpoints. -/
theorem midpoint_mass (u : I → X → X) (sym : ∀ i, Function.Involutive (u i))
    (A : Finset X) (f : X → C) (t : ℕ) (B : Finset (X × C)) :
    routed u A f t B ^ 2 ≤ B.card * (∑ x ∈ A, visits u A f (2*t) x) := by
  let L := lift C u
  let g := tag A f
  let F := paths L g t
  let e (z : X × C) : ℝ := if z ∈ B then 1 else 0
  have hs (i : I) : Function.Involutive (L i) := by
    rintro ⟨x,c⟩
    change (u i (u i x), c) = (x,c)
    rw [sym i]
  have dual (k : ℕ) (p q : X × C → ℝ) :
      dot p (paths L q k) = dot (paths L p k) q := by
    induction k generalizing p with
    | zero => rfl
    | succ k ih =>
      rw [paths, exchange hs, ih]
      have commute (j : ℕ) : paths L (advance L p) j = advance L (paths L p j) := by
        induction j with
        | zero => rfl
        | succ j h => exact congrArg (advance L) h
      rw [commute, paths]
  have count : routed u A f t B = dot F e := by
    rw [← show dot g (paths L e t) = dot F e from dual t g e, tagged_sum]
    simp only [routed, paths_eq, L, endpoint_lift, e]
  have twice : dot F F = ∑ x ∈ A, visits u A f (2*t) x := by
    unfold F
    rw [split_walk hs, show t+t = 2*t by omega, tagged_sum]
    simp only [L, g, visits, paths_eq, endpoint_lift]
  have mass : dot e e = B.card := by
    simp [dot,e]
  rw [count, ← twice, ← mass, mul_comm (dot e e)]
  simp only [dot, ← pow_two]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

end Branching.ThreeReturns.Walk
end

noncomputable section
namespace Branching.Program.Witness.Graph
open Finset TraceBias ThreeReturns ThreeReturns.Walk
open scoped Classical

variable {X I Q : Type} [Fintype X] [Fintype I] {p t r T : ℕ}

/-- A sparse return at every point forces a large number of distinct tagged midpoints.
The counted set may be chosen after the set of starting points. -/
theorem scarce_midpoints (s A : Finset (Bits X)) (sub : A ⊆ s)
    (v : Bits X → ℕ → Word X) (c : ℕ → Fin 3) (w : Fin 3 → I ↪ X)
    (i : Fin 3) (bad : ∀ x ∈ A, scarce s v w p t r i x c)
    (B : Finset (Bits X × Finset (Bits X))) :
    routed (bitStep (w i)) A (visible s v c p i) t B ^ 2 ≤
      B.card * ((A.card : ℝ) * r) := by
  let f := visible s v c p i
  let u := bitStep (w i)
  have point (x : Bits X) (hx : x ∈ A) : visits u A f (2*t) x ≤ r := by
    let d := univ.filter (fun l : Fin (2*t) → I ↦
      endpoint u l x ∈ A ∧ f (endpoint u l x) = f x)
    have count : visits u A f (2*t) x = d.card := by
      unfold d
      rw [← Finset.sum_boole]
      exact sum_congr rfl fun j _ ↦ by
        unfold tag
        split_ifs <;> rfl
    have inc : d ⊆ success s v c p (change (t:=t) w) x i := by
      intro l hl
      have e := (mem_filter.mp hl).2
      exact in_success (sub e.1) (visible_eq _ _ _ _ _ _ (sub e.1) e.2)
    rw [count]
    exact Nat.cast_le.mpr ((card_le_card inc).trans (bad x hx).le)
  refine (midpoint_mass u (fun j ↦ Cube.flip_flip (w i j)) A f t B).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum point

end Branching.Program.Witness.Graph
end

noncomputable section
namespace Branching.Program.Witness.Graph
open Finset TraceBias ThreeReturns ThreeReturns.Walk
open scoped Classical
variable {X I Q : Type} [Fintype X] [Fintype I] {G : Graph X Q} {p t r T : ℕ}

/-- A fixed coloring either gives signed mass or exposes a large set on
which every collection of tagged midpoints has a small incoming mass. -/
theorem midpoint_alternative (s : Finset (Bits X)) (v : Bits X → ℕ → Word X)
    (c : ℕ → Fin 3) (w : Fin 3 → I ↪ X) (target : Bits X → Prop)
    (ok : G.compatible s T p v c (change (t:=t) w))
    (pos : ∀ y ∈ s, target y) (r : ℕ) :
    (s.card:ℝ)/4 * r^3 -
      (univ.filter (fun y ↦ G.Short T y ∧ ¬target y)).card *
        (Fintype.card (Fin (2*t) → I):ℝ)^3 ≤
          ∑ y, (if target y then (1:ℝ) else -1) *
            (triples s v c p (change (t:=t) w) y).card ∨
    ∃ i : Fin 3, ∃ A ⊆ s, s.card < 4 * A.card ∧
      ∀ A' ⊆ A, ∀ B : Finset (Bits X × Finset (Bits X)),
        routed (bitStep (w i)) A' (visible s v c p i) t B ^ 2 ≤ B.card * ((A'.card:ℝ)*r) := by
  let bad := fun i ↦ s.filter fun x ↦ scarce s v w p t r i x c
  by_cases big : ∃ i, s.card < 4 * (bad i).card
  · obtain ⟨i,hi⟩ := big
    have sub : bad i ⊆ s := filter_subset _ _
    exact Or.inr ⟨i,bad i,sub,hi,fun A' h ↦ scarce_midpoints s A' (h.trans sub) v c w i
      (fun _ hx ↦ (mem_filter.mp (h hx)).2)⟩
  left
  push Not at big
  let E := univ.biUnion bad
  have sm : 4 * E.card ≤ 3 * s.card := by
    apply (Nat.mul_le_mul_left 4 (card_biUnion_le (s:=univ) (t:=bad))).trans
    rw [mul_sum]
    simpa using sum_le_sum (s:=univ) (fun i _ ↦ big i)
  have h : (s.card:ℝ)/4 ≤ (s \ E).card := by
    have lb := le_card_sdiff E s
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<4),mul_comm]
    exact_mod_cast (show s.card ≤ 4 * (s \ E).card by omega)
  have many (y) (hy : y ∈ s \ E) (i : Fin 3) :
      r ≤ (success s v c p (change (t:=t) w) y i).card := by
    by_contra! few
    exact (mem_sdiff.mp hy).2 (mem_biUnion.mpr
      ⟨i,mem_univ _,mem_filter.mpr ⟨(mem_sdiff.mp hy).1,few⟩⟩)
  exact (sub_le_sub (mul_le_mul_of_nonneg_right h (by positivity)) (le_refl _)).trans
    (signed_of_compatible s (s \ E) v c _ target ok (fun y hy ↦ pos y (mem_sdiff.mp hy).1) many)

end Branching.Program.Witness.Graph
end

noncomputable section
namespace Branching.Program.Witness.Graph
open Finset TraceBias ThreeReturns ThreeReturns.Walk
open scoped Classical
variable {X I Q : Type} {G : Graph X Q} {s : Finset (Bits X)}
  {v : Bits X → ℕ → Word X} {c : ℕ → Fin 3} {z : Bits X → Fin 3 → I → Bits X}
  {l : List ℕ} {q : Q} {ts : List Q} {T p : ℕ}

/-- Test reachability separately in each slot when the other two colors
agree on its code. The two paths need not have a word in common. -/
def mixed (G : Graph X Q) (s : Finset (Bits X)) (v : Bits X → ℕ → Word X)
    (c : ℕ → Fin 3) (z : Bits X → Fin 3 → I → Bits X) : Q → List ℕ → List Q → Prop
  | q, [], ts => ts = [] ∧ q = G.sink
  | q, a::l, t::ts =>
    (∀ y i j d e, i ≠ j → i ≠ c l.length → j ≠ c l.length →
      z y i d ∈ s → z y j e ∈ s → v (z y i d) l.length = v (z y j e) l.length →
      ∃ w, G.Piece a q t w ∧ Fits y w) ∧ G.mixed s v c z t l ts
  | _, _::_, [] => False

/-- Slot by slot, build a single walk with the original sum of budgets. -/
theorem mixed_walk (h : G.mixed s v c z q l ts) (y : Bits X) (d : Fin 3 → I)
    (good : spliceEvent s v c l.length (fun i ↦ z y i (d i))) :
    ∃ w, G.Walk q w G.sink ∧ Fits y w ∧ w.length ≤ l.sum := by
  induction l generalizing q ts with
  | nil =>
    rw [mixed] at h
    rw [h.2]
    exact ⟨[],.empty _,by simp [Fits],by simp⟩
  | cons a l ih =>
    cases ts with
    | nil => simp [mixed] at h
    | cons t ts =>
      rw [mixed] at h
      have two : ∀ k : Fin 3, ∃ i j : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by decide
      obtain ⟨i,j,ne,hi,hj⟩ := two (c l.length)
      obtain ⟨u,⟨walk,le⟩,fit⟩ := h.1 y i j (d i) (d j) ne hi hj (good.1 i) (good.1 j)
        (good.2 l.length (by simp) i j hi hj)
      obtain ⟨w,path,ok,cap⟩ := ih h.2 ⟨good.1,fun k hk ↦ good.2 k (by simp; omega)⟩
      exact ⟨u++w,walk.join path,fits_append.mpr ⟨fit,ok⟩,
        by rw [List.length_append,List.sum_cons]; omega⟩

/-- Local reachability suffices for every counted triple to meet the deadline. -/
theorem mixed_compatible (h : G.mixed s v c z G.source l ts) (len : l.length = p)
    (bu : l.sum = T) : G.compatible s T p v c z := by
  subst p T
  exact mixed_walk h

/-- Actual traversal words give one choice of codes for every partition
whose perturbations change disjoint coordinates. -/
theorem mixed_words (h : ∀ y ∈ s, G.reads y (v y) q l ts)
    (ne : s.Nonempty)
    (sep : ∀ y i j, i ≠ j → ∀ d e k, y k = z y i d k ∨ y k = z y j e k) :
    G.mixed s v c z q l ts := by
  induction l generalizing q ts with
  | nil =>
    obtain ⟨x,hx⟩ := ne
    exact h x hx
  | cons a l ih =>
    cases ts with
    | nil =>
      obtain ⟨x,hx⟩ := ne
      exact h x hx
    | cons t ts =>
      have hh (y) (hy : y ∈ s) := h y hy
      simp only [reads] at hh
      refine ⟨?_,ih (fun y hy ↦ (hh y hy).2.2)⟩
      intro y i j d e ne _ _ hi hj eq
      refine ⟨_,(hh _ hi).1,?_⟩
      intro bit mem
      rcases sep y i j ne d e bit.1 with k|k
      · exact k.trans ((hh _ hi).2.1 bit mem)
      · rw [eq] at mem
        exact k.trans ((hh _ hj).2.1 bit mem)

end Branching.Program.Witness.Graph
end

noncomputable section
namespace Branching.ThreeReturns.Walk
open Finset
open scoped Classical
variable {X I C : Type} [Fintype I]

/-- Every ordered string supported on the free coordinates contributes.
The free set can depend on the starting point. -/
theorem routed_lower (u : I → X → X) (A : Finset X) (f : X → C)
    (B : Finset (X × C)) (t m : ℕ) (U : X → Finset I)
    (large : ∀ x ∈ A, m ≤ (U x).card)
    (land : ∀ x ∈ A, ∀ d : Fin t → I, (∀ j, d j ∈ U x) → (endpoint u d x,f x) ∈ B) :
    (A.card:ℝ) * m^t ≤ routed u A f t B := by
  unfold routed
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro x hx
  rw [sum_boole]
  have sub : Fintype.piFinset (fun _ : Fin t ↦ U x) ⊆
      univ.filter (fun d : Fin t → I ↦ (endpoint u d x,f x) ∈ B) := by
    intro d hd
    exact mem_filter.mpr ⟨mem_univ _,land x hx d (Fintype.mem_piFinset.mp hd)⟩
  have bound := card_le_card sub
  rw [Fintype.card_piFinset] at bound
  simp only [prod_const,card_univ,Fintype.card_fin] at bound
  exact_mod_cast le_trans (Nat.pow_le_pow_left (large x hx) t) bound

end Branching.ThreeReturns.Walk
end

noncomputable section
namespace Branching.Program.Witness.Graph
open Finset TraceBias ThreeReturns ThreeReturns.Walk
open scoped Classical
variable {X I Q : Type} [Fintype X] [Fintype I] {G : Graph X Q} {p t T : ℕ}

/-- When the signed count is small, one of the three pools forces
many tagged midpoints for every assignment of sufficiently many free
directions to a large set of starting points. -/
def midpoint_bound (G : Graph X Q) (s : Finset (Bits X)) (T p t r : ℕ)
    (v : Bits X → ℕ → Word X) (c : ℕ → Fin 3) (w : Fin 3 → I ↪ X) (target : Bits X → Prop) :=
  (s.card:ℝ)/4 * r^3 -
    (univ.filter (fun y ↦ G.Short T y ∧ ¬target y)).card *
      (Fintype.card (Fin (2*t) → I):ℝ)^3 ≤
        ∑ y, (if target y then (1:ℝ) else -1) *
          (triples s v c p (change (t:=t) w) y).card ∨
  ∃ i : Fin 3, ∀ (D : Finset (Bits X)) (U : Bits X → Finset I)
      (B : Finset (Bits X × Finset (Bits X))) (m : ℕ),
    16 * (s \ D).card ≤ 3 * s.card →
    (∀ x ∈ D, m ≤ (U x).card) →
    (∀ x ∈ D, ∀ d : Fin t → I, (∀ j, d j ∈ U x) →
      (endpoint (bitStep (w i)) d x,visible s v c p i x) ∈ B) →
    (s.card:ℝ) * ((m:ℝ)^t)^2 ≤ 16 * B.card * r

/-- Intersect the scarce starts with the large set of free starts and count their routes. -/
theorem midpoint_capacity (s : Finset (Bits X)) (v : Bits X → ℕ → Word X)
    (c : ℕ → Fin 3) (w : Fin 3 → I ↪ X) (target : Bits X → Prop)
    (ok : G.compatible s T p v c (change (t:=t) w))
    (pos : ∀ y ∈ s, target y) (r : ℕ) : G.midpoint_bound s T p t r v c w target := by
  rcases midpoint_alternative s v c w target ok pos r with lhs | ⟨i,A,sub,big,inc⟩
  · exact Or.inl lhs
  refine Or.inr ⟨i,?_⟩
  intro D U B m plenty large land
  have few : (A \ D).card ≤ (s \ D).card :=
    card_le_card (sdiff_subset_sdiff sub (Subset.refl _))
  have sz : s.card < 16 * (A ∩ D).card := by
    have := card_sdiff_add_card_inter A D
    omega
  have small : (s.card:ℝ) ≤ 16 * ((A ∩ D).card:ℝ) := by exact_mod_cast sz.le
  have h := routed_lower (bitStep (w i)) (A ∩ D) (visible s v c p i) B t m U
    (fun x hx ↦ large x (mem_inter.mp hx).2) (fun x hx ↦ land x (mem_inter.mp hx).2)
  have bound := (pow_le_pow_left₀ (by positivity) h 2).trans (inc _ inter_subset_left B)
  have ne : 0 < ((A ∩ D).card:ℝ) := by
    exact_mod_cast (show 0 < (A ∩ D).card by omega)
  apply le_of_mul_le_mul_left _ ne
  calc
    _ ≤ ((A ∩ D).card:ℝ) * (16 * ((A ∩ D).card:ℝ) * ((m:ℝ)^t)^2) := by gcongr
    _ = 16 * (((A ∩ D).card:ℝ) * ((m:ℝ)^t))^2 := by ring
    _ ≤ 16 * (B.card * (((A ∩ D).card:ℝ) * r)) := by gcongr
    _ = _ := by ring

end Branching.Program.Witness.Graph
end

noncomputable section
namespace Branching.Program.Witness.Graph
open Finset TraceBias ThreeReturns ThreeReturns.Walk ClockEntropy
open scoped Classical
variable {N p T : ℕ} {Q I : Type} [Fintype I] {G : Graph (Fin N) Q}

/-- From the original timely paths, with no endpoint record supplied.
The same partition works for all cutoffs on the number of returns,
all disjoint pools and all relabelings preserving local reachability. -/
theorem endpoint_multiplicity [Fintype Q] {s : Finset (W N)} (ne : s.Nonempty)
    (cover : ∀ y ∈ s, G.Short T y) (hp : 0 < p) (target : W N → Prop)
    (pos : ∀ y ∈ s, target y) :
    ∃ P : Partition G s T p, s.card ≤ Fintype.card Q ^ p * P.domain.card ∧
    ∀ (w : Fin 3 → I ↪ Fin N) (c : ℕ → Fin 3) (t r : ℕ),
    (∀ i k, i ≠ k → ∀ u b, w i u ≠ w k b) →
    G.midpoint_bound P.domain T p t r P.word c w target ∧
    ∀ v, G.mixed P.domain v c (change (t:=t) w) G.source P.lengths P.endpoints →
        G.midpoint_bound P.domain T p t r v c w target := by
  obtain ⟨P,sz⟩ := partition_size ne cover hp
  refine ⟨P,sz,?_⟩
  intro w c t r sep
  have merged (v) (ok : G.mixed P.domain v c (change (t:=t) w) G.source P.lengths P.endpoints) :=
    midpoint_capacity P.domain v c w target (mixed_compatible ok P.length P.budget)
      (fun x hx ↦ pos x (P.sub hx)) r
  refine ⟨merged _ (mixed_words P.valid P.nonempty ?_),merged⟩
  intro x i k hik d e j
  by_cases hj : ∀ u, w i u ≠ j
  · exact Or.inl (unchanged_off_pool _ _ d j hj).symm
  push Not at hj
  obtain ⟨u,hu⟩ := hj
  exact Or.inr (unchanged_off_pool _ _ e j
    (fun b eq ↦ sep i k hik u b (hu.trans eq.symm))).symm

end Branching.Program.Witness.Graph
end

/-! ## Finding light coordinates using only the exterior of a random set -/

noncomputable section
namespace Branching.LightSites
open Finset TraceBias Real
open scoped Classical
variable {X : Type} (Ω : Finset (Bits X)) (L : Bits X → X → Prop)

/-- Exterior data certify that the specified value is light. -/
def safe (F : Finset X) (x : Bits X) (i : X) (e : Bool) : Prop :=
  ∀ y ∈ Ω, (∀ k, k ∉ F → y k = x k) → y i = e → L y i

/-- The selected sites are determined before any internal bit is read. -/
def sites (F : Finset X) (x : Bits X) :=
  F.filter fun i ↦ ∀ e, safe Ω L F x i e

/-- The selected sites are light on the entire exterior fiber. -/
theorem sites_spec {F : Finset X} {x y : Bits X} (eq : ∀ k, k ∉ F → y k = x k) :
    sites Ω L F y = sites Ω L F x ∧ (y ∈ Ω → ∀ i ∈ sites Ω L F x, L y i) := by
  have h : safe Ω L F y = safe Ω L F x := by
    funext i e
    exact propext ⟨fun a z hz hzr ↦ a z hz (fun k hk ↦ (hzr k hk).trans (eq k hk).symm),
      fun a z hz hzr ↦ a z hz (fun k hk ↦ (hzr k hk).trans (eq k hk))⟩
  exact ⟨by simp only [sites,h],fun hy i hi ↦ (mem_filter.mp hi).2 (y i) y hy eq rfl⟩

/-- A fair comparison at one site. Only the case of a unique safe value
makes a nonconstant bet. -/
def weight (F : Finset X) (x : Bits X) (i : X) : ℝ :=
  if ∀ e, safe Ω L F x i e then 1 else if safe Ω L F x i (x i) then 4/3 else 2/3

/-- Every likelihood is strictly positive. -/
theorem weight_pos (F : Finset X) (x : Bits X) (i : X) : 0 < weight Ω L F x i := by
  unfold weight
  split_ifs <;> norm_num

/-- The total mass of the product is at most the size of the cube.
Exterior dependence causes no loss, by pairing along one active bit at a time. -/
theorem weight_sum [Fintype X] (F : Finset X) (S : Finset X) (sub : S ⊆ F) :
    (∑ x : Bits X, ∏ i ∈ S, weight Ω L F x i) ≤ Fintype.card (Bits X) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have mem : i ∈ F := sub (mem_insert_self i S)
    have stable (x : Bits X) : safe Ω L F (Cube.flip i x) = safe Ω L F x := by
      have off (k : X) (hk : k ∉ F) : Cube.flip i x k = x k := by
        simp [Cube.flip,show k ≠ i from fun e ↦ hk (e.symm ▸ mem)]
      funext j e
      exact propext ⟨fun a z hz hzr ↦ a z hz (fun k hk ↦ (hzr k hk).trans (off k hk).symm),
        fun a z hz hzr ↦ a z hz (fun k hk ↦ (hzr k hk).trans (off k hk))⟩
    let g (x : Bits X) := ∏ j ∈ S, weight Ω L F x j
    let h (x : Bits X) := weight Ω L F x i * g x
    have p (x : Bits X) : h x + h (Cube.flip i x) ≤ 2 * g x := by
      have same : g (Cube.flip i x) = g x := by
        apply prod_congr rfl
        intro j hj
        have ne : j ≠ i := by rintro rfl; contradiction
        unfold weight
        simp only [stable, Cube.flip, ite_eq_right ne]
      have two : weight Ω L F x i + weight Ω L F (Cube.flip i x) i ≤ 2 := by
        unfold weight
        simp only [stable, Cube.flip, ↓reduceIte]
        cases b : x i <;> simp only [Bool.forall_bool, Bool.not_true, Bool.not_false] <;>
          split_ifs <;> first | norm_num; done | tauto
      unfold h
      rw [same,← add_mul]
      exact mul_le_mul_of_nonneg_right two (prod_nonneg fun _ _ ↦ (weight_pos _ _ _ _ _).le)
    have bound := sum_le_sum (s:=univ) fun x _ ↦ p x
    have sw : (∑ x, h (Cube.flip i x)) = ∑ x, h x :=
      Equiv.sum_comp (Equiv.mk _ _ (Cube.flip_flip i) (Cube.flip_flip i)) h
    rw [sum_add_distrib,sw,← mul_sum] at bound
    have tail : ∑ x, g x ≤ (Fintype.card (Bits X) : ℝ) :=
      ih (fun j hj ↦ sub (mem_insert_of_mem hj))
    simp only [prod_insert hi]
    change ∑ x, h x ≤ _
    linarith only [tail,bound]

/-- One unit of log likelihood prices a safe value even when the
certificate itself reads the site. -/
theorem safety_price (F : Finset X) (x : Bits X) (i : X) :
    3 * (if safe Ω L F x i (x i) then (1:ℝ) else 0) ≤
    2 + (if ∀ e, safe Ω L F x i e then (1:ℝ) else 0) + 4 * log (weight Ω L F x i) := by
  have lower (a : ℝ) (ha : 0 < a) : 1 - 1/a ≤ log a := by
    have h := log_le_sub_one_of_pos (inv_pos.mpr ha)
    rw [Real.log_inv,← one_div] at h
    linarith
  unfold weight
  split_ifs <;> first | norm_num; done |
    linarith [lower (4/3) (by norm_num),lower (2/3) (by norm_num)]

end Branching.LightSites
end

noncomputable section
namespace Branching.LightSites
open Finset TraceBias Real
open scoped Classical
variable {X : Type} [Fintype X]

/-- The deficit in nats, for a uniform distribution on a nonempty subset. -/
def gap (A : Finset (Bits X)) : ℝ := log (Fintype.card (Bits X) / (A.card:ℝ))

/-- A positive likelihood on the subset with mass at most the cube size
has mean log at most the deficit on any nonempty subset. -/
theorem subset_likelihood (A : Finset (Bits X)) (ne : A.Nonempty) (f : Bits X → ℝ)
    (pos : ∀ x ∈ A, 0 < f x) (mass : ∑ x ∈ A, f x ≤ Fintype.card (Bits X)) :
    ∑ x ∈ A, log (f x) ≤ A.card * gap A := by
  let c : ℝ := Fintype.card (Bits X) / (A.card:ℝ)
  have ha : (0:ℝ) < A.card := by exact_mod_cast ne.card_pos
  have hc : 0 < c := by unfold c; positivity
  have a (x) (_hx : x ∈ A) : log (f x) - log c ≤ f x / c - 1 := by
    rw [← log_div (pos x _hx).ne' hc.ne']
    exact log_le_sub_one_of_pos (div_pos (pos x _hx) hc)
  have bound := sum_le_sum a
  rw [sum_sub_distrib,sum_sub_distrib,← sum_div,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul,mul_one] at bound
  have sm : (∑ x ∈ A, f x) / c ≤ A.card := by
    rw [div_le_iff₀ hc, show A.card * c = (Fintype.card (Bits X) : ℝ) from
      mul_div_cancel₀ _ ha.ne']
    exact mass
  change _ ≤ (A.card:ℝ) * log c
  linarith only [sm,bound]

variable (Ω : Finset (Bits X)) (L : Bits X → X → Prop)

/-- Count the sites at which the actual bit has been certified safe. -/
def singles (F : Finset X) (x : Bits X) :=
  F.filter fun i ↦ safe Ω L F x i (x i)

/-- For a fixed candidate set, only the deficit can pay for
predicting many actual bits from a single safe answer. -/
theorem exterior_price (A : Finset (Bits X)) (ne : A.Nonempty) (F : Finset X) :
    3 * (∑ x ∈ A, ((singles Ω L F x).card:ℝ)) ≤
      (A.card:ℝ) * (2 * F.card + 4 * gap A) + ∑ x ∈ A, ((sites Ω L F x).card:ℝ) := by
  let f (x : Bits X) := ∏ i ∈ F, weight Ω L F x i
  have est := subset_likelihood A ne f (fun x _ ↦ prod_pos (fun i _ ↦ weight_pos Ω L F x i))
    ((sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ ↦
      prod_nonneg (fun i _ ↦ (weight_pos Ω L F x i).le))).trans
        (weight_sum Ω L F F (Subset.refl _)))
  have pt (x : Bits X) (_ : x ∈ A) :
      3 * ((singles Ω L F x).card:ℝ) ≤
        2 * F.card + ((sites Ω L F x).card:ℝ) + 4 * log (f x) := by
    have h := sum_le_sum (s:=F) fun i _ ↦ safety_price Ω L F x i
    unfold f
    rw [Real.log_prod (fun i _ ↦ (weight_pos Ω L F x i).ne')]
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,
      sum_const,nsmul_eq_mul,sum_boole,sum_boole] at h
    simpa only [singles,sites,mul_comm (F.card:ℝ)] using h
  have h := sum_le_sum pt
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at h
  linarith only [h,est]

end Branching.LightSites
end

noncomputable section
namespace Branching.LightSites
open Finset TraceBias
open scoped Classical
variable {X C : Type} [Fintype X] [Fintype C]

/-- Give every coordinate an independent color and keep one color. -/
def mask (W : Finset X) (a : C) (z : X → C) := W.filter fun i ↦ z i = a

/-- The common mass of one color class, with counting measure on colorings. -/
def share (X C : Type) [Fintype X] [Fintype C] : ℝ :=
  (Fintype.card (X → C):ℝ) / Fintype.card C

/-- Balance the colors at one site without changing any other color. -/
theorem split_colors (i : X) (a : C) (f : (X → C) → ℝ)
    (off : ∀ z z' : X → C, (∀ j, j ≠ i → z j = z' j) → f z = f z') :
    (Fintype.card C:ℝ) * (∑ z : X → C, if z i = a then f z else 0) = ∑ z, f z := by
  have same (b : C) : (∑ z : X → C, if z i = a then f z else 0) =
      ∑ z : X → C, if z i = b then f z else 0 := by
    let T (z : X → C) (j : X) := if j = i then Equiv.swap a b (z j) else z j
    have inv : Function.Involutive T := by
      intro z
      funext j
      by_cases h : j = i <;> simp [T,h]
    let e := Equiv.mk T T inv inv
    rw [← e.sum_comp (fun z ↦ if z i = b then f z else 0)]
    apply sum_congr rfl
    intro z _
    have k : e z i = b ↔ z i = a := by
      change T z i = b ↔ _
      simp only [T,↓reduceIte]
      constructor
      · intro hh
        exact (Equiv.swap a b).injective (by simpa using hh)
      · intro hh
        simp [hh]
    rw [off (e z) z (fun j hj ↦ by change T z j = _; simp [T,hj]),k]
  rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
  rw [sum_congr rfl (fun b (_ : b ∈ univ) ↦ same b)]
  rw [sum_comm]
  simp

/-- A prescribed site survives with probability inverse to the number of colors. -/
theorem first_color (i : X) (a : C) :
    (∑ z : X → C, if z i = a then (1:ℝ) else 0) = share X C := by
  let _ : Nonempty C := ⟨a⟩
  rw [share,eq_div_iff (by positivity),mul_comm,split_colors i a _ (by intros; rfl)]
  simp

/-- A certificate may include the queried site itself. -/
def certified (Ω : Finset (Bits X)) (L : Bits X → X → Prop) (b : ℕ) (x : Bits X) (i : X) :=
  ∃ B : Finset X, B.card ≤ b ∧ ∀ y ∈ Ω, (∀ j ∈ B, y j = x j) → L y i

variable (Ω : Finset (Bits X)) (L : Bits X → X → Prop)

/-- Conditioning on the sampled site does not affect any other coordinate
in its certificate. Charge only collisions away from that site. -/
theorem certificate_survival {b : ℕ} (W : Finset X) (i : X) (hi : i ∈ W)
    (x : Bits X) (a : C) (sz : 64 * b ≤ Fintype.card C)
    (h : certified Ω L b x i) :
    (63/64:ℝ) * share X C ≤ ∑ z : X → C, if i ∈ singles Ω L (mask W a z) x then 1 else 0 := by
  obtain ⟨B,bound,ok⟩ := h
  let f (z : X → C) : ℝ := if z i = a then 1 else 0
  let g (z : X → C) : ℝ := if i ∈ singles Ω L (mask W a z) x then 1 else 0
  let hit (j : X) (z : X → C) := if z j = a then f z else 0
  have point (z : X → C) (_ : z ∈ univ) : f z ≤ g z + ∑ j ∈ B.erase i, hit j z := by
    have hz (j : X) (_ : j ∈ B.erase i) : 0 ≤ hit j z := by
      unfold hit f
      split_ifs <;> norm_num
    have hg : 0 ≤ g z := by unfold g; split <;> norm_num
    by_cases haz : z i = a
    · by_cases collision : ∃ j ∈ B.erase i, z j = a
      · obtain ⟨j,hj,he⟩ := collision
        have le := single_le_sum hz hj
        change hit j z ≤ _ at le
        rw [show hit j z = f z by simp [hit,he]] at le
        exact le.trans (le_add_of_nonneg_left hg)
      have safe_i : safe Ω L (mask W a z) x i (x i) := by
        intro y hy eq e
        apply ok y hy
        intro j hj
        by_cases hji : j = i
        · simpa only [hji] using e
        exact eq _ (fun h' ↦ collision ⟨j,mem_erase.mpr ⟨hji,hj⟩,(mem_filter.mp h').2⟩)
      have pass : i ∈ singles Ω L (mask W a z) x :=
        mem_filter.mpr ⟨mem_filter.mpr ⟨hi,haz⟩,safe_i⟩
      rw [show g z = f z by simp [g,f,haz,pass]]
      exact le_add_of_nonneg_right (sum_nonneg hz)
    · rw [show f z = 0 by simp [f,haz]]
      exact add_nonneg hg (sum_nonneg hz)
  let _ : Nonempty C := ⟨a⟩
  have cpos : (0:ℝ) < Fintype.card C := by positivity
  have mass : ∑ z, f z = share X C := first_color i a
  have same (j : X) (hj : j ∈ B.erase i) : ∑ z, hit j z = share X C / Fintype.card C := by
    rw [eq_div_iff cpos.ne',mul_comm,← mass]
    apply split_colors j a f
    intro z z' eq
    simp only [f, eq i (Ne.symm (mem_erase.mp hj).1)]
  have price : (∑ j ∈ B.erase i, ∑ z, hit j z) ≤ share X C / 64 := by
    rw [sum_congr rfl same,sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ cpos]
    have lim : (64:ℝ) * (B.erase i).card ≤ Fintype.card C := by
      exact_mod_cast
        (Nat.mul_le_mul_left 64 ((card_le_card (erase_subset i B)).trans bound)).trans sz
    have pos : 0 ≤ share X C := by unfold share; positivity
    linarith only [mul_le_mul_of_nonneg_right lim pos]
  have sum := sum_le_sum point
  rw [mass,sum_add_distrib,sum_comm (s:=univ) (t:=B.erase i)] at sum
  change _ ≤ ∑ z, g z
  linarith only [sum,price]

end Branching.LightSites
end

noncomputable section
namespace Branching.LightSites
open Finset TraceBias
open scoped Classical
variable {X C : Type} [Fintype X] [Fintype C]

/-- Sum membership first over sites and then over independent masks. -/
theorem mask_size (W : Finset X) (a : C) :
    (∑ z : X → C, ((mask W a z).card:ℝ)) = W.card * share X C := by
  unfold mask
  simp_rw [← sum_boole]
  rw [sum_comm]
  simp_rw [first_color]
  simp

/-- The promise is confined to the given endpoint class. A certificate
that works there need not give any information outside that class. -/
theorem light_slice (Ω A : Finset (Bits X)) (ne : A.Nonempty)
    (L : Bits X → X → Prop) (W : Finset X) (a : C) (b : ℕ) (sz : 64*b ≤ Fintype.card C)
    (many : 3 * (A.card:ℝ) * W.card ≤
      4 * ∑ x ∈ A, ((W.filter (certified Ω L b x)).card:ℝ)) :
    (55/256:ℝ) * A.card * W.card * share X C ≤
      (∑ z : X → C, ∑ x ∈ A, ((sites Ω L (mask W a z) x).card:ℝ)) +
        4 * Fintype.card (X → C) * A.card * gap A := by
  let S := fun (x : Bits X) ↦ W.filter (certified Ω L b x)
  have row (x : Bits X) (_ : x ∈ A) :
      (S x).card * ((63/64:ℝ) * share X C) ≤
      ∑ z : X → C, ((singles Ω L (mask W a z) x).card:ℝ) := by
    rw [← nsmul_eq_mul,← sum_const]
    have bound := sum_le_sum (s:=S x) (fun i h ↦
      certificate_survival Ω L W i (mem_filter.mp h).1 x a sz (mem_filter.mp h).2)
    rw [sum_comm] at bound
    apply le_trans bound
    apply sum_le_sum
    intro z _
    rw [sum_boole]
    exact Nat.cast_le.mpr (card_le_card (fun i hi ↦ (mem_filter.mp hi).2))
  have keep := sum_le_sum row
  rw [← sum_mul,sum_comm (s:=A)] at keep
  have costs := sum_le_sum (s:=univ) (fun z _ ↦ exterior_price Ω L A ne (mask W a z))
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_add_distrib,← mul_sum,mask_size,
    sum_const,nsmul_eq_mul,card_univ] at costs
  have pos : 0 ≤ share X C := by unfold share; positivity
  change _ ≤ 4 * ∑ x ∈ A, ((S x).card:ℝ) at many
  linarith only [costs,keep,mul_le_mul_of_nonneg_right many pos]

end Branching.LightSites
end

noncomputable section
namespace Branching.LightSites
open Finset TraceBias Real
open scoped Classical
variable {X : Type} [Fintype X] (Ω : Finset (Bits X)) (L : Bits X → X → Prop)

/-- The input is fixed except at sites certified safe by the exterior of F. -/
def agrees (F : Finset X) (x y : Bits X) : Prop :=
  ∀ i, i ∉ sites Ω L F x → y i = x i

/-- The fiber is taken inside the chosen subset of centers. -/
def fiber (F : Finset X) (A : Finset (Bits X)) (x : Bits X) :=
  A.filter (agrees Ω L F x)

omit [Fintype X] in
/-- Adaptive fibers have the same sites and the same members when
based at any other point in the same cylinder. -/
theorem agreements {F : Finset X} {x y : Bits X} (eq : agrees Ω L F x y) :
    sites Ω L F y = sites Ω L F x ∧ agrees Ω L F y = agrees Ω L F x := by
  have off (k : X) (hk : k ∉ F) : y k = x k :=
    eq k (fun h ↦ hk (mem_filter.mp h).1)
  have same := (sites_spec Ω L off).1
  refine ⟨same,?_⟩
  funext z
  unfold agrees
  rw [same]
  exact propext ⟨fun a k hk ↦ (a k hk).trans (eq k hk),
    fun a k hk ↦ (a k hk).trans (eq k hk).symm⟩

/-- Exact volume of the unrestricted cylinder, including zero free bits. -/
theorem fiber_volume (F : Finset X) (x : Bits X) :
    (fiber Ω L F univ x).card = 2 ^ (sites Ω L F x).card := by
  let U := sites Ω L F x
  let put (d : U → Bool) (i : X) := if h : i ∈ U then d ⟨i,h⟩ else x i
  have inj : Function.Injective put := by
    intro a b h
    funext i
    simpa [put,i.property] using congrFun h i.val
  have eq : fiber Ω L F univ x = univ.image put := by
    ext y
    constructor
    · intro hy
      refine mem_image.mpr ⟨fun i ↦ y i.val,mem_univ _,?_⟩
      funext i
      by_cases hi : i ∈ U
      · simp [put,hi]
      · simpa [put,hi] using ((mem_filter.mp hy).2 i hi).symm
    · intro hy
      obtain ⟨d,_,rfl⟩ := mem_image.mp hy
      exact mem_filter.mpr ⟨mem_univ _,fun i hi ↦ by simp [put,U,hi]⟩
  rw [eq,card_image_of_injective _ inj,card_univ,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_coe]

/-- Deficit on one conditioned fiber, in nats. -/
def loss (F : Finset X) (A : Finset (Bits X)) (x : Bits X) :=
  log ((2:ℝ)^(sites Ω L F x).card / (fiber Ω L F A x).card)

/-- A nonempty fiber cannot exceed the volume of its cylinder. -/
theorem loss_nonneg (F : Finset X) (A : Finset (Bits X)) {x : Bits X} (hx : x ∈ A) :
    0 ≤ loss Ω L F A x := by
  have pos : 0 < (fiber Ω L F A x).card :=
    card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,fun _ _ ↦ rfl⟩⟩
  have sub : fiber Ω L F A x ⊆ fiber Ω L F univ x :=
    fun y hy ↦ mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2⟩
  have size := (card_le_card sub).trans_eq (fiber_volume Ω L F x)
  apply log_nonneg
  rw [one_le_div (by exact_mod_cast pos : (0:ℝ) < (fiber Ω L F A x).card)]
  exact_mod_cast size

/-- Every point of the full cube receives total weight at most one
after averaging over all centers in its adaptive fiber. -/
theorem fiber_mass (F : Finset X) (A : Finset (Bits X)) :
    (∑ x ∈ A, (2:ℝ)^(sites Ω L F x).card / (fiber Ω L F A x).card) ≤
      Fintype.card (Bits X) := by
  let B := fiber Ω L F A
  let f (x y : Bits X) : ℝ := if agrees Ω L F x y then 1 / (B x).card else 0
  have row (x : Bits X) (_ : x ∈ A) :
      (2:ℝ)^(sites Ω L F x).card / (fiber Ω L F A x).card = ∑ y, f x y := by
    unfold f
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    change _ = ((fiber Ω L F univ x).card:ℝ) * (1 / (B x).card)
    rw [fiber_volume]
    push_cast
    unfold B
    ring
  have col (y : Bits X) (_ : y ∈ univ) : ∑ x ∈ A, f x y ≤ 1 := by
    have rewrite (x : Bits X) (hx : x ∈ A) :
        f x y = if x ∈ B y then 1 / ((B y).card:ℝ) else 0 := by
      by_cases h : agrees Ω L F x y
      · have eq := (agreements Ω L h).2
        have mem : x ∈ B y := mem_filter.mpr ⟨hx,by rw [eq]; exact fun _ _ ↦ rfl⟩
        have b : B y = B x := by simp only [B,fiber,eq]
        unfold f
        rw [ite_eq_left h,ite_eq_left mem,b]
      · have miss : x ∉ B y := by
          intro hm
          have eq := (agreements Ω L (mem_filter.mp hm).2).2
          exact h (by rw [eq]; exact fun _ _ ↦ rfl)
        simp [f,h,miss]
    rw [sum_congr rfl rewrite,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr
      (show B y ⊆ A from filter_subset _ _),sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
    exact div_self_le_one _
  rw [sum_congr rfl row,sum_comm]
  simpa using sum_le_sum col

/-- No cost for choosing the sites is needed when the choice is made
from the exterior data. -/
theorem fiber_deficit (F : Finset X) (A : Finset (Bits X)) (ne : A.Nonempty) :
    ∑ x ∈ A, loss Ω L F A x ≤ A.card * gap A := by
  exact subset_likelihood A ne
    (fun x ↦ (2:ℝ)^(sites Ω L F x).card / (fiber Ω L F A x).card) (fun x hx ↦ by
    have pos : 0 < (fiber Ω L F A x).card :=
      card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,fun _ _ ↦ rfl⟩⟩
    positivity) (fiber_mass Ω L F A)

end Branching.LightSites
end

noncomputable section
namespace Branching.LightSites
open Finset TraceBias
open scoped Classical
variable {X C : Type} [Fintype X] [Fintype C]

/-- The weighted size that remains after discarding fibers above a
prescribed deficit per selected site. Empty sets have zero size. -/
def kept (Ω : Finset (Bits X)) (L : Bits X → X → Prop) (F : Finset X)
    (A : Finset (Bits X)) (x : Bits X) (h : ℝ) : ℝ :=
  if (sites Ω L F x).card ≤ h * loss Ω L F A x then 0 else (sites Ω L F x).card

/-- The sites on the discarded fibers can be charged to the original
deficit, uniformly in the first mask. -/
theorem discard (Ω A : Finset (Bits X)) (ne : A.Nonempty) (L : Bits X → X → Prop)
    (F : Finset X) (h : ℝ) (hp : 0 ≤ h) :
    (∑ x ∈ A, ((sites Ω L F x).card:ℝ)) ≤
      (∑ x ∈ A, kept Ω L F A x h) + h * (A.card * gap A) := by
  refine le_trans ?_ (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (fiber_deficit Ω L F A ne) hp))
  rw [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro x hx
  unfold kept
  split
  · rename_i he
    simpa using he
  · exact le_add_of_nonneg_right (mul_nonneg hp (loss_nonneg Ω L F A hx))

/-- Lower bound on the number of surviving coordinates, summed
over all masks and centers. The last term pays for both deficits. -/
def enough (Ω A : Finset (Bits X)) (L : Bits X → X → Prop)
    (W : Finset X) (a : C) (h : ℝ) :=
    (55/256:ℝ) * A.card * W.card * share X C ≤
      (∑ z : X → C, ∑ x ∈ A, kept Ω L (mask W a z) A x h) +
        (4 + h) * Fintype.card (X → C) * A.card * gap A

/-- From certificates on the original promise set to the total size
of light restrictions with controlled deficit inside any large subset.
The mask uses independent uniform colors, and only their exterior
answers may be inspected to select the free coordinates. -/
theorem certified_slices (Ω A : Finset (Bits X)) (ne : A.Nonempty) (sub : A ⊆ Ω)
    (L : Bits X → X → Prop) (W : Finset X) (a : C) (b : ℕ) (sz : 64*b ≤ Fintype.card C)
    (few : 32 * (∑ x ∈ Ω, (W.filter (fun i ↦ ¬ certified Ω L b x i)).card) ≤
      Ω.card * W.card) (large : Ω.card ≤ 8 * A.card) (h : ℝ) (hp : 0 ≤ h) :
    enough Ω A L W a h := by
  unfold enough
  have enough : 3 * A.card * W.card ≤ 4 * ∑ x ∈ A, (W.filter (certified Ω L b x)).card := by
    have sm := sum_le_sum_of_subset sub
      (f:=fun x ↦ (W.filter (fun i ↦ ¬ certified Ω L b x i)).card)
    have both := sum_congr rfl (fun x (_ : x ∈ A) ↦ card_filter_add_card_filter_not
      (s:=W) (certified Ω L b x))
    rw [sum_add_distrib,sum_const,smul_eq_mul] at both
    have up := Nat.mul_le_mul_right W.card large
    rw [mul_assoc] at up
    rw [mul_assoc]
    omega
  have base := light_slice Ω A ne L W a b sz (by exact_mod_cast enough)
  have rem := sum_le_sum (s:=univ) (fun z _ ↦ discard Ω A ne L (mask W a z) h hp)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ] at rem
  linarith only [base,rem]

end Branching.LightSites
end

/-! ## Absorbing the two charges in the ordered-certificate argument -/

namespace Branching.OrderedCosts

/-- First eliminate the auxiliary window cost, leaving the unknown
positive drift untouched. All estimates are finite inequalities. -/
theorem window {B M X a b : ℝ} (bpos : 0 ≤ B) (small : a + b ≤ 1/2)
    (bound : B ≤ a*(M+X+B)+b*B) : B ≤ 2*a*(M+X) := by
  linarith only [bound,mul_le_mul_of_nonneg_right small bpos]

/-- Substitute the first-window estimate into the outer drift estimate.
Here X is the initial mass divided by the window width. -/
theorem drift {B M X a b c d e : ℝ} (bpos : 0 ≤ B) (mpos : 0 ≤ M) (xpos : 0 ≤ X)
    (small : a + b ≤ 1/2) (bound : B ≤ a*(M+X+B)+b*B)
    (cost : M ≤ M/10 + c*X + d*B + e*(M+X)) (dp : 0 ≤ d) (slack : 2*d*a+e ≤ 1/10) :
    4*M ≤ 5*(c+1/10)*X := by
  have h := mul_le_mul_of_nonneg_left (window bpos small bound) dp
  have u := mul_le_mul_of_nonneg_right slack (add_nonneg mpos xpos)
  linarith only [h,u,cost]

end Branching.OrderedCosts

noncomputable section
namespace Branching.Program.ClockEntropy.Model
open Finset Real
open scoped Classical
variable {n p : ℕ} (M : Model n p)

/-- Enumerate the active coordinates. -/
def indexSites (U : Finset (Fin n)) : Fin U.card ≃ U :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm

/-- Read a smaller cube using an enumeration of the active sites. -/
def restrictBits (U : Finset (Fin n)) (x : W n) : W U.card :=
  fun i ↦ x (indexSites U i).val

/-- Restore all deleted coordinates from a base point. -/
def restore (U : Finset (Fin n)) (x : W n) (z : W U.card) : W n :=
  fun j ↦ if h : j ∈ U then z ((indexSites U).symm ⟨j,h⟩) else x j

/-- Restriction loses no information on a cylinder with fixed exterior. -/
theorem restore_restriction {U : Finset (Fin n)} {x y : W n}
    (h : ∀ j, j ∉ U → y j = x j) : restore U x (restrictBits U y) = y := by
  funext j
  by_cases hj : j ∈ U
  · simp only [restore,hj,↓reduceDIte,restrictBits]
    exact congrArg y (congrArg Subtype.val ((indexSites U).apply_symm_apply ⟨j,hj⟩))
  · simpa [restore,hj] using (h j hj).symm

/-- Delete the fixed literals, preserving the original ranks and actual
supports. No extension to a promise outside the fiber is needed. -/
def restriction (U : Finset (Fin n)) (x : W n) (B : Finset (W n)) (ne : B.Nonempty)
    (sub : B ⊆ M.X) (fixed : ∀ y ∈ B, ∀ j, j ∉ U → y j = x j) : Model U.card p where
  X := B.image (restrictBits U)
  U := univ
  f := fun i z ↦ M.f i (restore U x z)
  c := fun i a j ↦ M.c i a (indexSites U j).val
  ne := ne.image _
  right := by
    intro i z hz j e he
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    rw [restore_restriction (fixed y hy)] at he
    exact M.right i y (sub hy) _ e he
  later := by
    intro i y hy z hz lt
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    rw [restore_restriction (fixed v hv),restore_restriction (fixed w hw)] at lt
    obtain ⟨j,e,lit,miss⟩ := M.later i v (sub hv) w (sub hw) lt
    have mem : j ∈ U := by
      by_contra h
      exact miss (((fixed w hw _ h).trans (fixed v hv _ h).symm).trans
        (M.right i v (sub hv) j e lit))
    let a := (indexSites U).symm ⟨j,mem⟩
    have hj : (indexSites U a).val = j :=
      congrArg Subtype.val ((indexSites U).apply_symm_apply ⟨j,mem⟩)
    refine ⟨a,e,?_,?_⟩
    · rw [restore_restriction (fixed v hv),hj]
      exact lit
    · unfold restrictBits
      rw [hj]
      exact miss

variable {U : Finset (Fin n)} {x : W n} {B : Finset (W n)} (ne : B.Nonempty)
  (sub : B ⊆ M.X) (fixed : ∀ y ∈ B, ∀ j, j ∉ U → y j = x j)

/-- Deficit in bits of the smaller model accounts only for the active sites. -/
theorem restriction_delta :
    (M.restriction U x B ne sub fixed).delta = U.card - bits B := by
  have inj : Set.InjOn (restrictBits U) B := by
    intro v hv w hw e
    have a := restore_restriction (fixed v hv)
    rw [e] at a
    exact a.symm.trans (restore_restriction (fixed w hw))
  simp only [delta,restriction,bits,card_image_of_injOn inj]

/-- Deleting fixed literals does not increase any remaining degree. -/
theorem restriction_degree {d : ℝ} (light : ∀ y ∈ B, ∀ j ∈ U, M.degree y j ≤ d) :
    let R := M.restriction U x B ne sub fixed
    ∀ z ∈ R.X, ∀ j ∈ R.U, R.degree z j ≤ d := by
  intro R z hz j _
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
  have h := light y hy (indexSites U j).val (indexSites U j).property
  simpa only [R,restriction,degree,marks,restore_restriction (fixed y hy)] using h

end Branching.Program.ClockEntropy.Model
end

noncomputable section
namespace Branching.Program.ClockEntropy.Model
open Finset Real LightSites
open scoped Classical
variable {n p : ℕ} (M : Model n p) {A : Finset (W n)}
  (L : W n → Fin n → Prop) (F : Finset (Fin n)) (x : W n)

/-- The filtering condition, in nats, corresponds to eight times
the deficit in bits at the start of the light-tail argument. -/
def price (a : ℝ) : ℝ := 8 / (exp a * log 2)

/-- Recover the local initialization inequality with no charge for
the coordinates fixed outside the selected subset. -/
theorem fiber_room (hx : x ∈ A) (a : ℝ)
    (good : Model.price a * LightSites.loss M.X L F A x < (sites M.X L F x).card) :
    let B := LightSites.fiber M.X L F A x
    let U := sites M.X L F x
    0 < U.card ∧ 8 * ((U.card:ℝ) - bits B) ≤ (U.card:ℝ) * exp a := by
  let B := LightSites.fiber M.X L F A x
  let U := sites M.X L F x
  have lb : 0 < (B.card:ℝ) := by
    exact_mod_cast card_pos.mpr (show B.Nonempty from
      ⟨x,mem_filter.mpr ⟨hx,fun _ _ ↦ rfl⟩⟩)
  have lp : 0 < log 2 := log_pos (by norm_num)
  have pp : 0 < Model.price a := by unfold price; positivity
  have up : (0:ℝ) < U.card :=
    lt_of_le_of_lt (mul_nonneg pp.le (LightSites.loss_nonneg M.X L F A hx)) good
  refine ⟨by exact_mod_cast up,?_⟩
  change Model.price a * log ((2:ℝ)^U.card / B.card) < U.card at good
  rw [price,div_mul_eq_mul_div,div_lt_iff₀ (by positivity),log_div (by positivity) lb.ne',
    Real.log_pow] at good
  change 8 * ((U.card:ℝ) - bits B) ≤ (U.card:ℝ) * exp a
  rw [bits,logb,← mul_le_mul_iff_left₀ lp,mul_assoc,sub_mul,div_mul_cancel₀ _ lp.ne']
  linarith only [good]

/-- Reindexing any kept fiber provides an ordered model of the original
words with exactly the selected sites and the required initial deficit. -/
theorem kept_model (sub : A ⊆ M.X) (hx : x ∈ A) (a : ℝ) (r : ℝ)
    (lit : ∀ y ∈ M.X, ∀ i, L y i → M.degree y i ≤ r)
    (good : Model.price a * LightSites.loss M.X L F A x < (sites M.X L F x).card) :
    let U := sites M.X L F x
    let B := LightSites.fiber M.X L F A x
    ∃ (ne : B.Nonempty) (sb : B ⊆ M.X) (fixed : ∀ y ∈ B, ∀ j, j ∉ U → y j = x j),
      let R := M.restriction U x B ne sb fixed
      0 < R.U.card ∧ 8 * R.delta ≤ R.size (exp a) ∧
        ∀ z ∈ R.X, ∀ i ∈ R.U, R.degree z i ≤ r := by
  intro U B
  have ne : B.Nonempty := ⟨x,mem_filter.mpr ⟨hx,fun _ _ ↦ rfl⟩⟩
  have sb : B ⊆ M.X := fun y hy ↦ sub (mem_filter.mp hy).1
  have fixed (y) (hy : y ∈ B) : ∀ j, j ∉ U → y j = x j := (mem_filter.mp hy).2
  have deg (y) (hy : y ∈ B) (i) (hi : i ∈ U) : M.degree y i ≤ r := by
    have off (k) (hk : k ∉ F) := fixed y hy k (fun h ↦ hk (mem_filter.mp h).1)
    exact lit y (sb hy) i ((sites_spec M.X L off).2 (sb hy) i hi)
  have init := M.fiber_room L F x hx a good
  refine ⟨ne,sb,fixed,?_,?_,M.restriction_degree ne sb fixed deg⟩
  · simpa only [restriction,card_univ,Fintype.card_fin] using init.1
  · rw [M.restriction_delta ne sb fixed]
    simpa only [size,restriction,card_univ,Fintype.card_fin] using init.2

end Branching.Program.ClockEntropy.Model
end

noncomputable section
namespace Branching.Program.ClockEntropy.Model
open Finset Real LightSites
open scoped Classical
variable {n p : ℕ} (M : Model n p) {A : Finset (W n)} {C : Type} [Fintype C]

/-- Sitewise lightness on the domain of the actual ordered labels. -/
def lightAt (r : ℝ) (x : W n) (v : Fin n) := M.degree x v ≤ r

/-- The weighted lower bound keeps the exact cost of the original
subclass in nats. It is valid before any choice of the second mask. -/
theorem exterior_mass (ne : A.Nonempty) (sub : A ⊆ M.X)
    (U : Finset (Fin n)) (c : C) (b : ℕ) (sz : 64*b ≤ Fintype.card C) (a r : ℝ)
    (few : 32 * (∑ x ∈ M.X, (U.filter (fun i ↦ ¬ certified M.X (M.lightAt r) b x i)).card) ≤
      M.X.card * U.card) (large : M.X.card ≤ 8 * A.card) :
    enough M.X A (M.lightAt r) U c (Model.price a) := by
  apply certified_slices M.X A ne sub _ _ c b sz few large
  have lp : 0 < log 2 := log_pos (by norm_num)
  unfold price
  positivity

end Branching.Program.ClockEntropy.Model
end

noncomputable section
namespace Branching.Program.Witness.Graph
open Finset TraceBias
open scoped Classical
variable {X I Q : Type} (G : Graph X Q)

/-- At a fixed pair of endpoints, incompatible classes cannot be merged.
Only failure of reachability is relevant, irrespective of the selected words. -/
def conflict (S : Finset (Bits X)) (f : Bits X → Word X)
    (z : Bits X → Fin 3 → I → Bits X) (c : Fin 3) (a : ℕ) (q t : Q) (v w : Word X) :=
  ∃ y i j d e, i ≠ j ∧ i ≠ c ∧ j ≠ c ∧ z y i d ∈ S ∧ z y j e ∈ S ∧
    f (z y i d) = v ∧ f (z y j e) = w ∧ ¬∃ u, G.Piece a q t u ∧ Fits y u

/-- The conflict test is necessary and sufficient, including when
the original classes are singleton inputs. -/
theorem merge_iff (S : Finset (Bits X)) (f : Bits X → Word X)
    (z : Bits X → Fin 3 → I → Bits X) (c : Fin 3) (a : ℕ) (q t : Q) (g : Word X → Word X) :
    (∀ y i j d e, i ≠ j → i ≠ c → j ≠ c → z y i d ∈ S → z y j e ∈ S →
      g (f (z y i d)) = g (f (z y j e)) → ∃ w, G.Piece a q t w ∧ Fits y w) ↔
      ∀ v w, G.conflict S f z c a q t v w → g v ≠ g w := by
  constructor
  · rintro h _ _ ⟨y,i,j,d,e,ne,hi,hj,u,v,rfl,rfl,bad⟩ eq
    exact bad (h y i j d e ne hi hj u v eq)
  · intro h y i j d e ne hi hj u v eq
    by_contra bad
    exact h _ _ ⟨y,i,j,d,e,ne,hi,hj,u,v,rfl,rfl,bad⟩ eq

end Branching.Program.Witness.Graph
end

noncomputable section
namespace Branching.Program.ClockEntropy.Model
open Finset Real LightSites Protection
open scoped Classical
variable {n p : ℕ} (M : Model n p) {A : Finset (W n)} {C : Type} [Fintype C]
  {d y s a : ℝ}

/-- The light-tail estimate on the actual relabeled fiber. The output
density is the prescribed right endpoint, in the original clock units. -/
theorem slice_entropy (win : Window d y) (hs : 0 < s) (room : a+32*y/d^4 ≤ 0)
    (sub : A ⊆ M.X) (F : Finset (Fin n)) (x : W n) (hx : x ∈ A)
    (good : Model.price a * LightSites.loss M.X (M.lightAt (y/s)) F A x <
      (sites M.X (M.lightAt (y/s)) F x).card) :
    let U := sites M.X (M.lightAt (y/s)) F x
    let B := LightSites.fiber M.X (M.lightAt (y/s)) F A x
    ∃ (ne : B.Nonempty) (sb : B ⊆ M.X) (fixed : ∀ z ∈ B, ∀ j, j ∉ U → z j = x j),
      let R := M.restriction U x B ne sb fixed
      0 < U.card ∧ exp (-(4*y*(1+8192*d))) ≤ R.F s (exp (a+32*y/d^4)) := by
  intro U B
  obtain ⟨ne,sb,fixed,size,lo,deg⟩ :=
    M.kept_model (M.lightAt (y/s)) F x sub hx a (y/s) (fun _ _ _ h ↦ h) good
  let R := M.restriction U x B ne sb fixed
  have rare : av R.X (fun z ↦ ∑ i ∈ R.U, loadTail R (y/s) z i) ≤
      R.U.card * exp (-(16*y)) := by
    apply av_bound R.ne
    intro z hz
    have zero (i) (hi : i ∈ R.U) : loadTail R (y/s) z i = 0 := by
      exact ite_eq_right (not_lt.mpr (deg z hz i hi))
    rw [sum_eq_zero zero]
    positivity
  obtain ⟨u,hu,h⟩ := Window.light_tail R win size hs room lo rare
  refine ⟨ne,sb,fixed,?_,h.trans (Schedule.density_mono R size hs.le hu.2 room)⟩
  simpa only [restriction,card_univ,Fintype.card_fin] using size

/-- The full finite assertion consists of a size bound, and an entropy
estimate for every retained component. It uses one common lightness
predicate on the original domain, including on all its subclasses. -/
def light_restrictions (M : Model n p) (V : Finset (Fin n)) (c : C)
    (a d y s : ℝ) (A : Finset (W n)) :=
  let L := M.lightAt (y/s)
  enough M.X A L V c (Model.price a) ∧
  ∀ (F : Finset (Fin n)) (x : W n), x ∈ A →
    Model.price a * LightSites.loss M.X L F A x < (sites M.X L F x).card →
    let U := sites M.X L F x
    let B := LightSites.fiber M.X L F A x
    ∃ (ne : B.Nonempty) (sb : B ⊆ M.X) (fixed : ∀ z ∈ B, ∀ j, j ∉ U → z j = x j),
      let R := M.restriction U x B ne sb fixed
      0 < U.card ∧ exp (-(4*y*(1+8192*d))) ≤ R.F s (exp (a+32*y/d^4))

/-- Certifying bounded degree yields a family of light restrictions
with entropy at the chosen retention. -/
theorem certified_entropy (win : Window d y) (hs : 0 < s) (room : a+32*y/d^4 ≤ 0)
    (V : Finset (Fin n)) (c : C) (b : ℕ) (sz : 64*b ≤ Fintype.card C)
    (few : 32 * (∑ x ∈ M.X, (V.filter (fun i ↦ ¬ certified M.X (M.lightAt (y/s)) b x i)).card) ≤
      M.X.card * V.card) (ne : A.Nonempty) (sub : A ⊆ M.X) (large : M.X.card ≤ 8 * A.card) :
    M.light_restrictions V c a d y s A :=
  ⟨M.exterior_mass ne sub V c b sz a (y/s) few large,M.slice_entropy win hs room sub⟩

end Branching.Program.ClockEntropy.Model
end

noncomputable section
namespace Branching.Program.Witness.Graph
open Finset TraceBias ClockEntropy LightSites Protection
open scoped Classical
variable {N p T : ℕ} {Q C : Type} [Fintype C] {G : Graph (Fin N) Q}

/-- From timely paths, select one class on which certification of low
load on a pool gives the light restriction estimate for all large subclasses. -/
theorem endpoint_slices [Fintype Q] {s : Finset (W N)} (ne : s.Nonempty)
    (cover : ∀ x ∈ s, G.Short T x) (hp : 0 < p) :
    ∃ P : Partition G s T p, s.card ≤ Fintype.card Q ^ p * P.domain.card ∧
      let M := P.model univ P.nonempty (Subset.refl _)
      ∀ (V : Finset (Fin N)) (c : C) (b : ℕ) (a d y u : ℝ),
        Window d y → 0 < u → a+32*y/d^4 ≤ 0 → 64*b ≤ Fintype.card C →
        32 * (∑ x ∈ P.domain,
          (V.filter (fun i ↦ ¬ certified P.domain (M.lightAt (y/u)) b x i)).card) ≤
          P.domain.card * V.card →
        ∀ A ⊆ P.domain, A.Nonempty → P.domain.card ≤ 8 * A.card →
          M.light_restrictions V c a d y u A := by
  obtain ⟨P,sz⟩ := partition_size ne cover hp
  refine ⟨P,sz,?_⟩
  intro M V c b a d y u win up room cb few A sub hn big
  exact M.certified_entropy win up room V c b cb few hn sub big

end Branching.Program.Witness.Graph
end

/-! ## Coloring by shared slots and counting the matching lists -/

noncomputable section
namespace Branching.Program.Witness.Graph
open Finset TraceBias ThreeReturns ThreeReturns.Walk
open scoped Classical
variable {X I Q : Type} [Fintype X] [Fintype I] {G : Graph X Q} {p t r T : ℕ}

/-- A label can reach the midpoint if its source agrees with the midpoint
on the chosen support. The label need not be determined by the support. -/
def possible (s : Finset (Bits X)) (v : Bits X → ℕ → Word X)
    (C : Bits X → ℕ → Finset X) (z : Bits X) (j : ℕ) :=
  (s.filter fun x ↦ ∀ k ∈ C x j, z k = x k).image fun x ↦ v x j

/-- The total number of tuples allowed by the lists, with empty
factors replaced by one. No joint consistency is required. -/
def listVolume (s : Finset (Bits X)) (v : Bits X → ℕ → Word X)
    (C : Bits X → ℕ → Finset X) (p : ℕ) : ℕ :=
  ∑ z : Bits X, ∏ j : Fin p, max 1 (possible s v C z j).card

/-- Allowed directions leave every visible support unchanged. -/
def freeSteps (C : Bits X → ℕ → Finset X) (p : ℕ) (c : ℕ → Fin 3)
    (w : I ↪ X) (i : Fin 3) (x : Bits X) : Finset I :=
  univ.filter fun a ↦ ∀ j < p, i ≠ c j → w a ∉ C x j

omit [Fintype X] [Fintype I] in
/-- A walk leaves a site unchanged if none of its chosen addresses visits it. -/
theorem step_avoids (w : I ↪ X) (d : Fin t → I) (k : X) (x : Bits X)
    (miss : ∀ j, w (d j) ≠ k) : endpoint (bitStep w) d x k = x k := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [endpoint,ih (Fin.tail d) _ (fun j ↦ miss j.succ)]
    simp [bitStep,Cube.flip,Ne.symm (miss 0)]

/-- Ignore the hidden slots in each tuple. The visible tag is determined
by the resulting list of words, even for inputs sharing the same label. -/
theorem list_capacity (s : Finset (Bits X)) (v : Bits X → ℕ → Word X)
    (C : Bits X → ℕ → Finset X) (p : ℕ) (c : ℕ → Fin 3)
    (w : I ↪ X) (i : Fin 3) (t : ℕ) :
    ∃ B : Finset (Bits X × Finset (Bits X)), B.card ≤ listVolume s v C p ∧
      ∀ x ∈ s, ∀ d : Fin t → I, (∀ j, d j ∈ freeSteps C p c w i x) →
        (endpoint (bitStep w) d x, visible s v c p i x) ∈ B := by
  let L := fun (z : Bits X) (j : Fin p) ↦
    if i ≠ c j then possible s v C z j else ({[]} : Finset (Word X))
  let code := fun (z : Bits X) (l : Fin p → Word X) ↦
    (z, s.filter fun y ↦ ∀ j : Fin p, i ≠ c j → v y j = l j)
  let E := fun z ↦ (Fintype.piFinset (L z)).image (code z)
  refine ⟨univ.biUnion E, (card_biUnion_le).trans ?_, ?_⟩
  · apply sum_le_sum
    intro z _
    apply card_image_le.trans
    rw [Fintype.card_piFinset]
    apply Finset.prod_le_prod
    intro j _
    unfold L
    split
    · exact le_max_right _ _
    · rw [card_singleton]
      exact le_max_left _ _
  intro x hx d free
  let z := endpoint (bitStep w) d x
  let l := fun j : Fin p ↦ if i ≠ c j then v x j else []
  refine mem_biUnion.mpr ⟨z, mem_univ _, mem_image.mpr ⟨l,Fintype.mem_piFinset.mpr ?_,?_⟩⟩
  · intro j
    by_cases vis : i ≠ c j
    · simp only [l,L, ite_eq_left vis]
      refine mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,?_⟩,rfl⟩
      intro k hk
      apply step_avoids
      intro m e
      exact (mem_filter.mp (free m)).2 j j.isLt vis (e.symm ▸ hk)
    · simp only [l,L,ite_eq_right vis,mem_singleton]
  · refine Prod.ext rfl ?_
    unfold code visible
    dsimp only
    apply filter_congr
    intro y _
    constructor
    · intro a j hj vis
      simpa only [l,ite_eq_left vis] using a ⟨j,hj⟩ vis
    · intro a j vis
      simpa only [l,ite_eq_left vis] using a j j.isLt vis

/-- The signed lower bound follows for every coloring with enough
free sites whenever the product of list sizes is too small. -/
theorem list_splice {s : Finset (Bits X)} {v : Bits X → ℕ → Word X}
    {c : ℕ → Fin 3} {w : Fin 3 → I ↪ X} {target : Bits X → Prop}
    (bound : G.midpoint_bound s T p t r v c w target)
    (C : Bits X → ℕ → Finset X) (m : ℕ)
    (large : ∀ i, 16 * (s.filter fun x ↦ (freeSteps C p c (w i) i x).card < m).card ≤
      3 * s.card)
    (small : 16 * (listVolume s v C p : ℝ) * r < (s.card:ℝ) * ((m:ℝ)^t)^2) :
    (s.card:ℝ)/4 * r^3 -
      (univ.filter (fun y ↦ G.Short T y ∧ ¬target y)).card *
        (Fintype.card (Fin (2*t) → I):ℝ)^3 ≤
          ∑ y, (if target y then (1:ℝ) else -1) *
            (triples s v c p (change (t:=t) w) y).card := by
  rcases bound with h | ⟨i,h⟩
  · exact h
  obtain ⟨B,vol,land⟩ := list_capacity s v C p c (w i) i t
  let U := freeSteps C p c (w i) i
  let D := s.filter fun x ↦ m ≤ (U x).card
  have cover : 16 * (s \ D).card ≤ 3 * s.card := by
    apply le_trans _ (large i)
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro x hx
    obtain ⟨hx,miss⟩ := mem_sdiff.mp hx
    exact mem_filter.mpr ⟨hx,lt_of_not_ge fun ge ↦ miss (mem_filter.mpr ⟨hx,ge⟩)⟩
  have h' := h D U B m cover (fun _ hx ↦ (mem_filter.mp hx).2)
    (fun x hx ↦ land x (mem_filter.mp hx).1)
  exact (small.not_ge (h'.trans (by gcongr))).elim

end Branching.Program.Witness.Graph
end

noncomputable section
namespace Branching.ThreeReturns.Color
open Finset LightSites
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J]

/-- Reweight monochromatic neighborhoods so that their expected
contribution is one. -/
def mark (i : Fin 3) (S : Finset J) (z : J → Fin 3) : ℝ :=
  if ∀ j ∈ S, z j = i then 3 ^ S.card else 0

/-- The inverse probability weight gives one unit of mass per coloring on average. -/
theorem balance (i : Fin 3) (S : Finset J) :
    ∑ z, mark i S z = (Fintype.card (J → Fin 3) : ℝ) := by
  induction S using Finset.induction_on with
  | empty => simp [mark]
  | @insert j S hj ih =>
    have off (z z' : J → Fin 3) (h : ∀ k, k ≠ j → z k = z' k) : mark i S z = mark i S z' := by
      have eq : (∀ k ∈ S, z k = i) ↔ (∀ k ∈ S, z' k = i) :=
        forall_congr' fun k ↦ forall_congr' fun hk ↦ by rw [h k (by rintro rfl; contradiction)]
      simp only [mark,eq]
    rw [← ih,← split_colors j i _ off, mul_sum]
    apply sum_congr rfl
    intro z _
    simp only [mark,forall_mem_insert,card_insert_of_notMem hj,pow_succ,Fintype.card_fin]
    split_ifs <;> first | ring1 | tauto

/-- Disjoint supports give independent monochromatic events. -/
theorem balance_pair (i : Fin 3) (S T : Finset J) (sep : Disjoint S T) :
    ∑ z, (1 - mark i S z) * (1 - mark i T z) = 0 := by
  have eq (z) : mark i S z * mark i T z = mark i (S ∪ T) z := by
    simp only [mark,forall_mem_union,card_union_of_disjoint sep,pow_add]
    split_ifs <;> first | ring1 | tauto
  have e (z) : (1 - mark i S z) * (1 - mark i T z) =
      1 - mark i S z - mark i T z + mark i (S ∪ T) z := by rw [← eq]; ring
  simp_rw [e]
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,balance,balance,balance]
  simp

/-- Ignore high degree sites when centering. -/
def centered (d : ℕ) (i : Fin 3) (S : Finset J) (z : J → Fin 3) : ℝ :=
  if S.card ≤ d then 1 - mark i S z else 0

/-- A centered contribution has magnitude at most three to the degree cutoff. -/
theorem bounded (d : ℕ) (i : Fin 3) (S : Finset J) (z : J → Fin 3) :
    |centered d i S z| ≤ 3^d := by
  have one : (1:ℝ) ≤ 3^d := one_le_pow₀ (by norm_num)
  unfold centered
  split
  · rename_i h
    have : (3:ℝ)^S.card ≤ 3^d := by gcongr; norm_num
    unfold mark
    split <;> rw [abs_le] <;> constructor <;> linarith [show 0 < (3:ℝ)^S.card by positivity]
  · simpa only [abs_zero] using (show (0:ℝ) ≤ 3^d by positivity)

/-- Charge the covariance of two sites to the slots incident to both. -/
theorem covariance (d : ℕ) (i : Fin 3) (S T : Finset J) :
    ∑ z, centered d i S z * centered d i T z ≤
      (Fintype.card (J → Fin 3) : ℝ) * (3^d)^2 *
        ∑ j : J, (if j ∈ S then (1:ℝ) else 0) * (if j ∈ T then 1 else 0) := by
  by_cases sep : Disjoint S T
  · have h : ∑ z, centered d i S z * centered d i T z = 0 := by
      by_cases a : S.card ≤ d
      · by_cases b : T.card ≤ d
        · simpa only [centered,ite_eq_left a,ite_eq_left b] using balance_pair i S T sep
        · simp [centered,b]
      · simp [centered,a]
    rw [h]
    positivity
  obtain ⟨j,hj,hk⟩ := Finset.not_disjoint_iff.mp sep
  have one : (1:ℝ) ≤
      ∑ k : J, (if k ∈ S then (1:ℝ) else 0) * (if k ∈ T then 1 else 0) := by
    simpa [hj,hk] using single_le_sum (s:=univ)
      (f:=fun k ↦ (if k ∈ S then (1:ℝ) else 0) * (if k ∈ T then 1 else 0))
      (fun _ _ ↦ by positivity) (mem_univ j)
  apply le_trans _ (le_mul_of_one_le_right (by positivity) one)
  rw [← card_univ,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro z _
  apply le_trans (le_abs_self _)
  rw [abs_mul,_root_.sq]
  exact mul_le_mul (bounded d i S z) (bounded d i T z) (abs_nonneg _) (by positivity)

/-- Sum the covariances by charging a pair to a common slot. -/
theorem variance (d : ℕ) (i : Fin 3) (S : I → Finset J) :
    ∑ z, (∑ k : I, centered d i (S k) z)^2 ≤
      (Fintype.card (J → Fin 3) : ℝ) * (3^d)^2 *
        ∑ j : J, ((univ.filter fun k ↦ j ∈ S k).card:ℝ)^2 := by
  have h := sum_le_sum (s:=univ) (fun k _ ↦ sum_le_sum (s:=univ)
    (fun l _ ↦ covariance d i (S k) (S l)))
  have rearrange {Z : Type} [Fintype Z] (f : I → I → Z → ℝ) :
      (∑ k, ∑ l, ∑ z, f k l z) = ∑ z, ∑ k, ∑ l, f k l z := by
    conv => rhs; rw [sum_comm]
    exact sum_congr rfl fun k _ ↦ sum_comm
  rw [rearrange] at h
  have pack (f : I → I → J → ℝ) (a : ℝ) :
      (∑ k, ∑ l, a * ∑ j, f k l j) = a * (∑ j, ∑ k, ∑ l, f k l j) := by
    rw [← rearrange,mul_sum]
    exact sum_congr rfl fun _ _ ↦ (mul_sum _ _ _).symm
  rw [pack] at h
  simpa only [_root_.sq,← mul_sum,← sum_mul,sum_boole] using h

end Branching.ThreeReturns.Color
end

noncomputable section
namespace Branching.ThreeReturns.Color
open Finset
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J]

/-- Sites whose incident slots all have the required color. -/
def admitted (i : Fin 3) (S : I → Finset J) (z : J → Fin 3) : Finset I :=
  univ.filter fun k ↦ ∀ j ∈ S k, z j = i

/-- A missing contribution is paid for by degree or by a centered deviation. -/
theorem missing (d : ℕ) (i : Fin 3) (S : I → Finset J) (z : J → Fin 3) :
    (d:ℝ) * Fintype.card I ≤ (∑ k, ((S k).card:ℝ)) +
      d * (∑ k, centered d i (S k) z) + d * 3^d * (admitted i S z).card := by
  have h (k : I) (_ : k ∈ univ) : (d:ℝ) ≤ (S k).card + (d:ℝ)*centered d i (S k) z +
      d * 3^d * (if ∀ j ∈ S k, z j = i then (1:ℝ) else 0) := by
    by_cases light : (S k).card ≤ d
    · have le : (3:ℝ)^(S k).card ≤ 3^d := by gcongr; norm_num
      rw [centered,ite_eq_left light,mark]
      split <;> nlinarith
    · have h' : (d:ℝ) ≤ (S k).card := Nat.cast_le.mpr (le_of_not_ge light)
      rw [centered,ite_eq_right light,mul_zero,add_zero]
      exact le_add_of_le_of_nonneg h' (by positivity)
  simpa only [admitted,sum_add_distrib,← mul_sum,sum_boole,sum_const,card_univ,
    nsmul_eq_mul,mul_comm (Fintype.card I:ℝ)] using sum_le_sum h

/-- Too few free sites forces high total degree or a large squared deviation. -/
theorem thin {d m : ℕ} (i : Fin 3) (S : I → Finset J)
    (dp : 0 < d) (range : 4 * (3:ℝ)^d * m ≤ Fintype.card I) (z : J → Fin 3) :
    (if (admitted i S z).card < m then (1:ℝ) else 0) * (d * (Fintype.card I:ℝ)^2) ≤
      4 * (Fintype.card I:ℝ) * (∑ k, ((S k).card:ℝ)) +
        4 * d * (∑ k, centered d i (S k) z)^2 := by
  split
  · rename_i low
    rw [one_mul]
    have small : 4 * (3:ℝ)^d * (admitted i S z).card ≤ Fintype.card I :=
      le_trans (by gcongr) range
    by_cases too : d * (Fintype.card I:ℝ) ≤ 4 * (∑ k, ((S k).card:ℝ))
    · apply le_add_of_le_of_nonneg _ (by positivity)
      nlinarith only [mul_le_mul_of_nonneg_left too (Nat.cast_nonneg (α:=ℝ) (Fintype.card I))]
    have many : (Fintype.card I:ℝ) ≤ 2 * (∑ k, centered d i (S k) z) := by
      apply le_of_mul_le_mul_left _ (show (0:ℝ) < d by exact_mod_cast dp)
      linarith only [too,missing d i S z,mul_le_mul_of_nonneg_left small (Nat.cast_nonneg d)]
    apply le_add_of_nonneg_of_le (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) many 2)
      (Nat.cast_nonneg d)]
  · rw [zero_mul]
    positivity

/-- Sum the deviation bound over colorings of one fixed support system. -/
theorem bad_colors {d m : ℕ} (i : Fin 3) (S : I → Finset J)
    (dp : 0 < d) (range : 4 * (3:ℝ)^d * m ≤ Fintype.card I) :
    ((univ.filter fun z ↦ (admitted i S z).card < m).card:ℝ) * (d * (Fintype.card I:ℝ)^2) ≤
      4 * Fintype.card (J → Fin 3) *
        ((Fintype.card I:ℝ) * (∑ k, ((S k).card:ℝ)) +
          d * (3^d)^2 * ∑ j, ((univ.filter fun k ↦ j ∈ S k).card:ℝ)^2) := by
  have h := sum_le_sum (s:=univ) (fun z _ ↦ thin i S dp range z)
  rw [← sum_mul,sum_boole,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,← mul_sum] at h
  apply h.trans
  linarith only [mul_le_mul_of_nonneg_left (variance d i S) (Nat.cast_nonneg (α:=ℝ) d)]

end Branching.ThreeReturns.Color
end

noncomputable section
namespace Branching.ThreeReturns.Color
open Finset
open scoped Classical
variable {X I J : Type} [Fintype I] [Fintype J]

/-- Slots that use the given coordinate of the pool. -/
def incident (C : J → Finset X) (w : I ↪ X) (k : I) := univ.filter fun j ↦ w k ∈ C j

/-- Restricting a support to an embedded pool cannot increase its power sum. -/
theorem total (C : J → Finset X) (w : I ↪ X) {d : ℕ} :
    (∑ j, ((univ.filter fun k ↦ j ∈ incident C w k).card:ℝ)^d) ≤
      ∑ j, ((C j).card:ℝ)^d := by
  apply sum_le_sum
  intro j _
  have sz : (univ.filter fun k ↦ j ∈ incident C w k).card ≤ (C j).card :=
    card_le_card_of_injOn w (fun k hk ↦ (mem_filter.mp (mem_filter.mp hk).2).2) w.injective.injOn
  exact pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr sz) d

/-- Count the same incidences first by sites and then by slots. -/
theorem count_incident (S : I → Finset J) :
    ∑ k, ((S k).card:ℝ) = ∑ j, ((univ.filter fun k ↦ j ∈ S k).card:ℝ) := by
  have h (k) : ((S k).card:ℝ) = ∑ j : J, if j ∈ S k then (1:ℝ) else 0 := by simp
  simp_rw [h]
  rw [sum_comm]
  simp only [sum_boole]

/-- The combination of first and second support moments used to choose a coloring. -/
def price (n : ℕ) (C : J → Finset X) (d : ℕ) : ℝ :=
  (n:ℝ) * ∑ j, ((C j).card:ℝ) + d * (3^d)^2 * ∑ j, ((C j).card:ℝ)^2

/-- Upper bound on colorings leaving too few free sites at a given center. -/
theorem rare {d m : ℕ} (i : Fin 3) (C : J → Finset X) (w : I ↪ X)
    (dp : 0 < d) (range : 4 * (3:ℝ)^d * m ≤ Fintype.card I) :
    (∑ z, if (admitted i (incident C w) z).card < m then (1:ℝ) else 0) *
      (d * (Fintype.card I:ℝ)^2) ≤ 4 * Fintype.card (J → Fin 3) * price (Fintype.card I) C d := by
  rw [sum_boole]
  apply (bad_colors i (incident C w) dp range).trans
  rw [price,count_incident]
  have h := total C w (d:=1)
  simp only [pow_one] at h
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left h (by positivity))
      (mul_le_mul_of_nonneg_left (total C w (d:=2)) (by positivity))) (by positivity)

/-- Choose one coloring that works simultaneously on almost all centers
for each of the three pools, given the two average support bounds. -/
theorem choose {d m : ℕ} {A : Type} (s : Finset A) (C : A → J → Finset X)
    (w : Fin 3 → I ↪ X) (dp : 0 < d) (np : 0 < Fintype.card I)
    (range : 4 * (3:ℝ)^d * m ≤ Fintype.card I)
    (small : 64 * ∑ x ∈ s, price (Fintype.card I) (C x) d ≤
      s.card * (d * (Fintype.card I:ℝ)^2)) :
    ∃ z : J → Fin 3, ∀ i,
      16 * (s.filter fun x ↦ (admitted i (incident (C x) (w i)) z).card < m).card ≤
        3 * s.card := by
  let loss (z : J → Fin 3) (i : Fin 3) :=
    ((s.filter fun x ↦ (admitted i (incident (C x) (w i)) z).card < m).card:ℝ)
  let a : ℝ := d * (Fintype.card I:ℝ)^2
  have ha : 0 < a := by unfold a; positivity
  have hi (i : Fin 3) : (∑ z, loss z i) * a ≤
      4 * Fintype.card (J → Fin 3) * ∑ x ∈ s, price (Fintype.card I) (C x) d := by
    unfold loss
    simp_rw [← Finset.sum_boole]
    rw [sum_comm,sum_mul,mul_sum]
    exact sum_le_sum fun x _ ↦ rare i (C x) (w i) dp range
  have all := sum_le_sum (s:=univ) (fun i _ ↦ hi i)
  rw [← sum_mul,sum_comm,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at all
  have comp : ∑ z, 16 * (∑ i, loss z i) ≤ ∑ _z : J → Fin 3, (3:ℝ)*s.card := by
    rw [← mul_sum,sum_const,card_univ,nsmul_eq_mul]
    apply le_of_mul_le_mul_right _ ha
    change 64 * _ ≤ (s.card:ℝ) * a at small
    push_cast at all
    linarith only [all,mul_le_mul_of_nonneg_left small
      (Nat.cast_nonneg (α:=ℝ) (Fintype.card (J → Fin 3)))]
  by_contra! bad
  apply comp.not_gt
  apply sum_lt_sum_of_nonempty univ_nonempty
  intro z _
  obtain ⟨i,h⟩ := bad z
  have less : (3:ℝ) * s.card < 16 * loss z i := by unfold loss; exact_mod_cast h
  exact less.trans_le (mul_le_mul_of_nonneg_left
    (single_le_sum (f:=loss z) (fun _ _ ↦ by unfold loss; positivity) (mem_univ i)) (by norm_num))

end Branching.ThreeReturns.Color
end

noncomputable section
namespace Branching.Program.Witness.Graph
open Finset TraceBias ThreeReturns ThreeReturns.Walk
open scoped Classical
variable {X I Q : Type} [Fintype X] [Fintype I] {G : Graph X Q} {p t r T d m : ℕ}

/-- Extend slot colors past the last slot, where their values do not matter. -/
def extendColor (z : Fin p → Fin 3) (j : ℕ) := if hj : j < p then z ⟨j,hj⟩ else 0

omit [Fintype X] in
/-- The abstract incidence condition is exactly freedom of the corresponding walk step. -/
theorem admitted_eq (C : Bits X → ℕ → Finset X) (z : Fin p → Fin 3)
    (w : I ↪ X) (i : Fin 3) (x : Bits X) :
    freeSteps C p (extendColor z) w i x =
      Color.admitted i (Color.incident (fun j : Fin p ↦ C x j) w) z := by
  ext k
  simp only [freeSteps,Color.admitted,mem_filter,mem_univ,true_and]
  constructor
  · intro h j hj
    have h' : i = extendColor z j := by
      by_contra ne
      exact h j j.isLt ne (mem_filter.mp hj).2
    simpa [extendColor] using h'.symm
  · intro h j hj ne mem
    have h' := h ⟨j,hj⟩ (mem_filter.mpr ⟨mem_univ _,mem⟩)
    exact ne (by simpa [extendColor,hj] using h'.symm)

/-- Existence of a coloring with the required signed mass after
the contribution of timely errors has been subtracted. -/
def signedMass (G : Graph X Q) (s : Finset (Bits X)) (T p t r : ℕ)
    (v : Bits X → ℕ → Word X) (w : Fin 3 → I ↪ X) (target : Bits X → Prop) : Prop :=
    ∃ c, (s.card:ℝ)/4 * r^3 -
      (univ.filter (fun y ↦ G.Short T y ∧ ¬target y)).card *
        (Fintype.card (Fin (2*t) → I):ℝ)^3 ≤
          ∑ y, (if target y then (1:ℝ) else -1) *
            (triples s v c p (change (t:=t) w) y).card

/-- The finite list estimate, through the choice of coloring and the
signed splice. The supports may be arbitrary, even for the same code. -/
theorem colored_splice {s : Finset (Bits X)} {v : Bits X → ℕ → Word X}
    {w : Fin 3 → I ↪ X} {target : Bits X → Prop}
    (bound : ∀ c, G.midpoint_bound s T p t r v c w target)
    (C : Bits X → ℕ → Finset X) (dp : 0 < d) (np : 0 < Fintype.card I)
    (range : 4 * (3:ℝ)^d * m ≤ Fintype.card I)
    (small : 64 * ∑ x ∈ s, Color.price (Fintype.card I) (fun j : Fin p ↦ C x j) d ≤
      s.card * (d * (Fintype.card I:ℝ)^2))
    (few : 16 * (listVolume s v C p : ℝ) * r < (s.card:ℝ) * ((m:ℝ)^t)^2) :
    G.signedMass s T p t r v w target := by
  unfold signedMass
  obtain ⟨z,large⟩ := Color.choose s (fun x (j : Fin p) ↦ C x j) w dp np range small
  refine ⟨extendColor z, list_splice (bound _) C m ?_ few⟩
  simpa only [admitted_eq] using large

end Branching.Program.Witness.Graph
end

noncomputable section
namespace Branching.Program.Witness.Graph
open Finset TraceBias ThreeReturns ThreeReturns.Walk ClockEntropy
open scoped Classical
variable {N p T : ℕ} {Q I : Type} [Fintype I] {G : Graph (Fin N) Q}

set_option maxHeartbeats 600000 in
/-- From the covered inputs to a signed lower bound, for one group
per slot. Neither an endpoint class nor a coloring is supplied. The
two moment costs and the list volume are computed on that class. -/
theorem endpoint_lists [Fintype Q] {s : Finset (W N)} (ne : s.Nonempty)
    (cover : ∀ y ∈ s, G.Short T y) (hp : 0 < p) (target : W N → Prop)
    (pos : ∀ y ∈ s, target y) :
    ∃ P : Partition G s T p, s.card ≤ Fintype.card Q ^ p * P.domain.card ∧
    ∀ (w : Fin 3 → I ↪ Fin N) (d m t r : ℕ)
      (C : W N → ℕ → Finset (Fin N)) (v : W N → ℕ → Word (Fin N)),
    (∀ i k, i ≠ k → ∀ u b, w i u ≠ w k b) →
    (v = P.word ∨ ∀ c, G.mixed P.domain v c (change (t:=t) w) G.source P.lengths P.endpoints) →
    0 < d → 0 < Fintype.card I → 4 * (3:ℝ)^d * m ≤ Fintype.card I →
    64 * ∑ x ∈ P.domain, Color.price (Fintype.card I) (fun j : Fin p ↦ C x j) d ≤
      P.domain.card * (d * (Fintype.card I:ℝ)^2) →
    16 * (listVolume P.domain v C p : ℝ) * r < (P.domain.card:ℝ) * ((m:ℝ)^t)^2 →
    G.signedMass P.domain T p t r v w target := by
  obtain ⟨P,sz,core⟩ := endpoint_multiplicity (I:=I) ne cover hp target pos
  refine ⟨P,sz,?_⟩
  intro w d m t r C v sep rel dp np wide cost vol
  have bound (c) : G.midpoint_bound P.domain T p t r v c w target := by
    rcases rel with h | h
    · exact h.symm ▸ (core w c t r sep).1
    · exact (core w c t r sep).2 v (h c)
  exact colored_splice (d:=d) (m:=m) (v:=v) (G:=G) (w:=w) (s:=P.domain)
    (p:=p) (t:=t) (r:=r) (T:=T) (target:=target) bound C dp np wide cost vol

end Branching.Program.Witness.Graph
end

noncomputable section
namespace Branching.Program.Witness.Graph
open Finset TraceBias ThreeReturns ThreeReturns.Walk ClockEntropy
open scoped Classical
variable {N p T : ℕ} {Q I : Type} [Fintype I] {G : Graph (Fin N) Q} {s : Finset (W N)}

/-- The sum over the cube counts each distinct matching word only once,
irrespective of how many walks realize it. -/
def matchVolume {X : Type} [Fintype X] (s : Finset (Bits X)) (v : Bits X → ℕ → Word X)
    (p : ℕ) : ℕ :=
  ∑ z : Bits X, ∏ j : Fin p, max 1
    ((s.filter fun x ↦ Fits z (v x j)).image fun x ↦ v x j).card

/-- On the support of a fitted word, matching the word is equivalent to agreeing on the support. -/
theorem list_matches {X : Type} [Fintype X] (s : Finset (Bits X)) (v : Bits X → ℕ → Word X)
    (C : Bits X → ℕ → Finset X) (ok : ∀ x ∈ s, ∀ j < p, Fits x (v x j))
    (supp : ∀ x ∈ s, ∀ j < p, ∀ k, k ∈ C x j ↔ k ∈ support (v x j)) :
    listVolume s v C p = matchVolume s v p := by
  unfold listVolume matchVolume
  apply sum_congr rfl
  intro z _
  apply prod_congr rfl
  intro j _
  have same : (s.filter fun x ↦ ∀ k ∈ C x j, z k = x k) =
      (s.filter fun x ↦ Fits z (v x j)) := by
    apply filter_congr
    intro x hx
    have h := ok x hx j j.isLt
    have e := supp x hx j j.isLt
    exact ⟨fun agree ↦ transfer h (fun k hk ↦ agree k ((e k).mpr hk)),
      fun hit k hk ↦ common h hit k ((e k).mp hk)⟩
  unfold possible
  rw [same]

namespace Partition
variable (P : Partition G s T p)

/-- All sites tested by the chosen word in this slot, repetitions removed. -/
def tested (x : W N) (j : ℕ) := (support (P.word x j)).toFinset

/-- For the selected words, the list count equals the actual matching volume. -/
theorem matching_volume : listVolume P.domain P.word P.tested p =
    matchVolume P.domain P.word p := by
  exact list_matches P.domain P.word P.tested P.fit
    (fun _ _ _ _ _ ↦ List.mem_toFinset)

/-- The common deadline and slot capacities bound both support moments at once. -/
theorem moments {x : W N} (hx : x ∈ P.domain) (n d : ℕ) :
    Color.price n (fun j : Fin p ↦ P.tested x j) d ≤
      (n:ℝ)*T + d * (3^d)^2 * (((T+p-1)/p:ℕ):ℝ) * T := by
  let f := fun j : Fin p ↦ ((P.tested x j).card:ℝ)
  have le (j : Fin p) : (P.tested x j).card ≤ (P.word x j).length :=
    (List.toFinset_card_le _).trans (by simp [support])
  have cost : ∑ j, f j ≤ (T:ℝ) := by
    have e := sum_le_sum (s:=univ) (fun j _ ↦ le j)
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ (P.word x j).length)] at e
    unfold f
    exact_mod_cast e.trans (P.total x hx)
  have sqcost : ∑ j, f j ^ 2 ≤ (((T+p-1)/p:ℕ):ℝ) * T := by
    apply le_trans _ (mul_le_mul_of_nonneg_left cost (by positivity))
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    obtain ⟨a,ha,e⟩ := (slot_spec (P.valid _ hx) j (by rw [P.length];exact j.isLt)).2
    rw [_root_.sq]
    apply mul_le_mul_of_nonneg_right _ (by unfold f; positivity)
    exact Nat.cast_le.mpr ((le j).trans (e.trans (P.limit a ha)))
  rw [Color.price,mul_assoc ((d:ℝ) * (3^d)^2) (((T+p-1)/p:ℕ):ℝ) (T:ℝ)]
  exact add_le_add (mul_le_mul_of_nonneg_left cost (by positivity))
    (mul_le_mul_of_nonneg_left sqcost (by positivity))

end Partition

set_option maxHeartbeats 600000 in
/-- A graph-level finite alternative in terms of its time, slot count and
list volume. Once the partition is chosen, the only test on its words
is the sum of products of the actual numbers of matching words. -/
theorem word_splice [Fintype Q] (ne : s.Nonempty) (cover : ∀ y ∈ s, G.Short T y)
    (hp : 0 < p) (target : W N → Prop) (pos : ∀ y ∈ s, target y) :
    ∃ P : Partition G s T p, s.card ≤ Fintype.card Q ^ p * P.domain.card ∧
    ∀ (w : Fin 3 → I ↪ Fin N) (d m t r : ℕ),
    (∀ i k, i ≠ k → ∀ u b, w i u ≠ w k b) →
    0 < d → 0 < Fintype.card I → 4 * (3:ℝ)^d * m ≤ Fintype.card I →
    64 * ((Fintype.card I:ℝ)*T + d * (3^d)^2 * (((T+p-1)/p:ℕ):ℝ) * T) ≤
      d * (Fintype.card I:ℝ)^2 →
    16 * (matchVolume P.domain P.word p : ℝ) * r <
      (P.domain.card:ℝ) * ((m:ℝ)^t)^2 →
    G.signedMass P.domain T p t r P.word w target := by
  obtain ⟨P,sz,core⟩ := endpoint_lists (I:=I) ne cover hp target pos
  refine ⟨P,sz,?_⟩
  intro w d m t r sep dp np wide cost vol
  rw [← P.matching_volume] at vol
  refine core w d m t r P.tested P.word sep (Or.inl rfl) dp np wide ?_ vol
  have avg := sum_le_sum (s:=P.domain) fun _ hx ↦ P.moments hx (Fintype.card I) d
  rw [sum_const,nsmul_eq_mul] at avg
  linarith only [avg,mul_le_mul_of_nonneg_left cost (Nat.cast_nonneg (α:=ℝ) P.domain.card)]

end Branching.Program.Witness.Graph
end

noncomputable section
namespace Branching.Program.Witness.Graph
open Finset TraceBias ThreeReturns ThreeReturns.Walk ClockEntropy
open scoped Classical
variable {X I Q : Type} [Fintype I] [Fintype X] {G : Graph X Q}
  {p k T t r d m : ℕ}

omit [Fintype X] in
/-- Exactly one visible component per group suffices, even with
repetitions of a group at nonconsecutive slots. -/
theorem grouped_tag (s : Finset (Bits X)) (v : Bits X → ℕ → Word X)
    (g c : ℕ → ℕ) (a : ℕ → Fin 3)
    (inside : ∀ j < p, g j < k) (onto : ∀ l < k, c l < p ∧ g (c l) = l)
    (i : Fin 3) (x : Bits X) :
    visible s (fun u ↦ v u ∘ g) (a ∘ g) p i x = visible s v a k i x := by
  ext y
  simp only [visible,mem_filter,Function.comp_apply]
  apply and_congr_right
  intro _
  constructor
  · intro h l hl
    obtain ⟨j,eq⟩ := onto l hl
    simpa only [eq] using h (c l) j
  · intro h j hj
    exact h (g j) (inside j hj)

/-- The volume and both moments are charged to groups, while the
mixed assignments must still be valid at every original slot. -/
theorem group_splice {s : Finset (Bits X)} {v : Bits X → ℕ → Word X}
    {w : Fin 3 → I ↪ X} {target : Bits X → Prop} {g : ℕ → ℕ}
    (inside : ∀ j < p, g j < k) (onto : ∀ l < k, ∃ j < p, g j = l)
    (bound : ∀ a, G.midpoint_bound s T p t r (fun x ↦ v x ∘ g) (a ∘ g) w target)
    (C : Bits X → ℕ → Finset X) (dp : 0 < d) (np : 0 < Fintype.card I)
    (range : 4 * (3:ℝ)^d * m ≤ Fintype.card I)
    (small : 64 * ∑ x ∈ s, Color.price (Fintype.card I) (fun j : Fin k ↦ C x j) d ≤
      s.card * (d * (Fintype.card I:ℝ)^2))
    (few : 16 * (listVolume s v C k : ℝ) * r < (s.card:ℝ) * ((m:ℝ)^t)^2) :
    G.signedMass s T p t r (fun x ↦ v x ∘ g) w target := by
  obtain ⟨z,large⟩ := Color.choose s (fun x (j : Fin k) ↦ C x j) w dp np range small
  let a := extendColor z
  refine ⟨a ∘ g,?_⟩
  rcases bound a with good | ⟨i,scarce⟩
  · exact good
  obtain ⟨B,vol,land⟩ := list_capacity s v C k a (w i) i t
  let U := freeSteps C k a (w i) i
  let D := s.filter fun x ↦ m ≤ (U x).card
  have cover : 16 * (s \ D).card ≤ 3 * s.card := by
    have many : 16 * (s.filter fun x ↦ (U x).card < m).card ≤ 3 * s.card := by
      simpa only [U,a,admitted_eq] using large i
    apply le_trans _ many
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro x hx
    obtain ⟨hx,miss⟩ := mem_sdiff.mp hx
    exact mem_filter.mpr ⟨hx,lt_of_not_ge fun ge ↦ miss (mem_filter.mpr ⟨hx,ge⟩)⟩
  have rep : ∀ l, ∃ j, l < k → j < p ∧ g j = l := by
    intro l
    by_cases h : l < k
    · obtain ⟨j,hj⟩ := onto l h
      exact ⟨j, fun _ ↦ hj⟩
    · exact ⟨0, fun hl ↦ (h hl).elim⟩
  choose c hc using rep
  have low := scarce D U B m cover (fun _ hx ↦ (mem_filter.mp hx).2) (by
    intro x hx l hl
    rw [grouped_tag s v g c a inside hc i x]
    exact land x (mem_filter.mp hx).1 l hl)
  exact (few.not_ge (low.trans (by gcongr))).elim

end Branching.Program.Witness.Graph
end

noncomputable section
namespace Branching.Program.Witness.Graph
open Finset TraceBias ThreeReturns ThreeReturns.Walk ClockEntropy
open scoped Classical
variable {N p T : ℕ} {Q I : Type} [Fintype I] {G : Graph (Fin N) Q}

set_option maxHeartbeats 600000 in
/-- The partition is independent of the subsequent grouping. A label
is used once per group in every quantitative test. -/
theorem endpoint_groups [Fintype Q] {s : Finset (W N)} (ne : s.Nonempty)
    (cover : ∀ y ∈ s, G.Short T y) (hp : 0 < p) (target : W N → Prop)
    (pos : ∀ y ∈ s, target y) :
    ∃ P : Partition G s T p, s.card ≤ Fintype.card Q ^ p * P.domain.card ∧
    ∀ (w : Fin 3 → I ↪ Fin N) (d m t r k : ℕ)
      (g : ℕ → ℕ) (C : W N → ℕ → Finset (Fin N)) (v : W N → ℕ → Word (Fin N)),
    (∀ i l, i ≠ l → ∀ u b, w i u ≠ w l b) →
    (∀ j < p, g j < k) → (∀ l < k, ∃ j < p, g j = l) →
    (∀ a : ℕ → Fin 3, G.mixed P.domain (fun x ↦ v x ∘ g) (a ∘ g)
      (change (t:=t) w) G.source P.lengths P.endpoints) →
    0 < d → 0 < Fintype.card I → 4 * (3:ℝ)^d * m ≤ Fintype.card I →
    64 * ∑ x ∈ P.domain, Color.price (Fintype.card I) (fun j : Fin k ↦ C x j) d ≤
      P.domain.card * (d * (Fintype.card I:ℝ)^2) →
    16 * (listVolume P.domain v C k : ℝ) * r < (P.domain.card:ℝ) * ((m:ℝ)^t)^2 →
    G.signedMass P.domain T p t r (fun x ↦ v x ∘ g) w target := by
  obtain ⟨P,sz,core⟩ := endpoint_multiplicity (I:=I) ne cover hp target pos
  refine ⟨P,sz,?_⟩
  intro w d m t r k g C v sep inside onto rel dp np wide cost vol
  have bound (a : ℕ → Fin 3) := (core w (a ∘ g) t r sep).2 _ (rel a)
  exact group_splice (v:=v) inside onto bound C dp np wide cost vol

end Branching.Program.Witness.Graph
end

noncomputable section
namespace Branching.OrderedCosts

/-- The two sufficient widths cannot both be of order k^(3/2)
if the common scale L grows. Only the upper bound on J is needed. -/
theorem width {k L r b u J M C : ℝ}
    (lp : 0 < L) (rp : 0 < r) (bp : 0 < b) (jp : 0 < J) (mp : 0 ≤ M)
    (upper : J ≤ C*r^2) (first : r*b*L ≤ 1) (second : r*u*L ≤ 1) (wide : J ≤ u*M) :
    k^6*L^4 ≤ C^2 * (max (k^2/(b*J)) M)^4 := by
  let W := max (k^2/(b*J)) M
  have lo : M ≤ W := le_max_right _ _
  have wp := mp.trans lo
  have cost : k^2 ≤ W * (b*J) := (div_le_iff₀ (by positivity)).mp (le_max_left _ _)
  have initial : k^2*r*L ≤ W*J := by
    calc
      _ ≤ W * (b*J) * r * L := by gcongr
      _ = W*J*(r*b*L) := by ring
      _ ≤ W*J := mul_le_of_le_one_right (by positivity) first
  have terminal : J*r*L ≤ W := by
    calc
      _ ≤ u*M*r*L := by gcongr
      _ = M*(r*u*L) := by ring
      _ ≤ M := mul_le_of_le_one_right mp second
      _ ≤ W := lo
  apply le_of_mul_le_mul_right _ (show 0 < r^4*J by positivity)
  change _ ≤ C^2 * W^4 * _
  calc
    _ = (k^2*r*L)^3 * (J*r*L) := by ring
    _ ≤ (W*J)^3 * W := by gcongr
    _ = J^2 * (J*W^4) := by ring
    _ ≤ (C*r^2)^2 * (J*W^4) := by gcongr
    _ = _ := by ring

end Branching.OrderedCosts
end

/-! ## Lifting entropy through the two independent masks -/

noncomputable section
namespace Branching.Program.ClockEntropy
open Finset Real
open scoped Classical
variable {X Y : Type} {p : ℝ}

/-- Retention only depends on the order of the trials through the order
in which the selected sites are returned. -/
theorem perm_E (p : ℝ) {a b : List X} (eq : a.Perm b) (f : List X → ℝ)
    (inv : ∀ u v : List X, u.Perm v → f u = f v) : E p a f = E p b f := by
  induction eq generalizing f with
  | nil => rfl
  | cons k h ih =>
    rw [ec,ec,ih f inv,ih (fun u ↦ f (k::u)) (fun _ _ e ↦ inv _ _ (e.cons k))]
  | swap k j l =>
    have e : E p l (fun u ↦ f (j::k::u)) = E p l (fun u ↦ f (k::j::u)) :=
      eqE _ _ (fun u _ ↦ inv _ _ (.swap k j u))
    simp only [ec,e]
    ring
  | trans h k ih ik => exact (ih f inv).trans (ik f inv)

/-- Couple the thinned list of a restriction to a thinned list of the
full set. The full list may contain additional sites in any order. -/
theorem compare_E (lo : 0 ≤ p) (hi : p ≤ 1) (w : X ↪ Y)
    (a : List X) (b : List Y) (nd : a.Nodup) (sub : ∀ j ∈ a, w j ∈ b)
    (f : List X → ℝ) (g : List Y → ℝ)
    (inv : ∀ u v : List Y, u.Perm v → g u = g v)
    (le : ∀ (u : List X) (v : List Y), (∀ j ∈ u, w j ∈ v) → f u ≤ g v) :
    E p a f ≤ E p b g := by
  induction a generalizing b f g with
  | nil =>
    rw [e0,← con p b (f [])]
    exact monoE lo hi b fun v _ ↦ le [] v (by simp)
  | cons k l ih =>
    have member := sub k (by simp)
    have sub' (j) (hj : j ∈ l) : w j ∈ b.erase (w k) := by
      have ne : w j ≠ w k := by
        intro e
        exact (List.nodup_cons.mp nd).1 (w.injective e ▸ hj)
      exact (List.mem_erase_of_ne ne).mpr (sub j (by simp [hj]))
    rw [perm_E p (List.perm_cons_erase member) g inv,ec,ec]
    obtain ⟨_,nd⟩ := List.nodup_cons.mp nd
    refine add_le_add (mul_le_mul_of_nonneg_left (ih _ nd sub' _ _ inv le)
        (by linarith)) (mul_le_mul_of_nonneg_left ?_ lo)
    apply ih _ nd sub'
    · exact fun _ _ e ↦ inv _ _ (e.cons _)
    · intro u v h
      apply le
      intro i h'
      rcases List.mem_cons.mp h' with rfl | hi
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (h i hi)

end Branching.Program.ClockEntropy
end

noncomputable section
namespace Branching.Program.ClockEntropy.Model
open Finset Real History
open scoped Classical
variable {n p : ℕ} (M : Model n p) {A B : Finset (W n)} {U : Finset (Fin n)} {x : W n}
    (ne : B.Nonempty) (sub : B ⊆ M.X) (fixed : ∀ y ∈ B, ∀ j, j ∉ U → y j = x j)

/-- The sites selected in a restriction, in the ambient coordinate system. -/
def embedSites (U : Finset (Fin n)) : Fin U.card ↪ Fin n :=
  (indexSites U).toEmbedding.trans (Function.Embedding.subtype fun j ↦ j ∈ U)

/-- The full cell contains a copy of the surviving cell of the restriction.
The assertion holds with the original ranks and any mask containing
the sampled sites of the restriction. -/
theorem cell_lift (ba : B ⊆ A) (yy : W n) (hy : yy ∈ B)
    (D : List (Fin U.card)) (D' : List (Fin n)) (I : List (Fin p))
    (inc : ∀ j ∈ D, embedSites U j ∈ D') :
    let R := M.restriction U x B ne sub fixed
    bits (R.Y D I (restrictBits U yy)) ≤ bits (cell A (M.tag I) D' yy) := by
  intro R
  have yr : restrictBits U yy ∈ R.X := mem_image_of_mem _ hy
  have pos : 0 < (R.Y D I (restrictBits U yy)).card :=
    card_pos.mpr ⟨_,inside _ _ yr⟩
  apply logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (by exact_mod_cast pos : (0:ℝ)<(R.Y D I (restrictBits U yy)).card)
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (restore U x)
  · intro z hz
    obtain ⟨hz,labels,eq⟩ := (R.memY yr).mp hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    rw [restore_restriction (fixed _ hu)]
    refine cell_iff.mpr ⟨ba hu,(M.tag_eq (sub hu) (sub hy) I).mpr ?_,?_⟩
    · intro i hi
      have h := labels i hi
      change M.f i (restore U x (restrictBits U u)) = M.f i (restore U x (restrictBits U yy)) at h
      rwa [restore_restriction (fixed _ hu),restore_restriction (fixed _ hy)] at h
    intro k hk
    by_cases mem : k ∈ U
    · let j := (indexSites U).symm ⟨k,mem⟩
      have e : (indexSites U j).val = k :=
        congrArg Subtype.val ((indexSites U).apply_symm_apply ⟨k,mem⟩)
      have h : embedSites U j = k := e
      have out : j ∉ D := fun hj ↦ hk (h ▸ inc j hj)
      have v := eq j out
      simpa only [restrictBits,e] using v
    exact (fixed u hu _ mem).trans (fixed yy hy _ mem).symm
  · intro u _ v _ e
    funext j
    have a := congrFun e (indexSites U j).val
    simpa [restore,(indexSites U j).property] using a

/-- Fixed disclosure experiment on the original set of centers. -/
def atMask (A : Finset (W n)) (s : ℝ) (D : List (Fin n)) (y : W n) :=
  E (exp (-s)) (allL p) fun I ↦ bits (cell A (M.tag I) D y)

/-- Transfer the cell comparison through the independent clocks of the labels. -/
theorem lift_clock (ba : B ⊆ A) {s : ℝ} (hs : 0 ≤ s)
    (D : List (Fin U.card)) (D' : List (Fin n))
    (inc : ∀ j ∈ D, embedSites U j ∈ D') :
    (M.restriction U x B ne sub fixed).clockH D s ≤ av B (M.atMask A s D') := by
  let R := M.restriction U x B ne sub fixed
  have inj : Set.InjOn (restrictBits U) B := by
    intro y hy z hz e
    rw [← restore_restriction (fixed _ hy),← restore_restriction (fixed _ hz),e]
  change E _ _ (R.raw D) ≤ _
  unfold raw
  rw [eav]
  unfold av
  change (∑ y ∈ B.image (restrictBits U), _) / ((B.image (restrictBits U)).card:ℝ) ≤ _
  rw [card_image_of_injOn inj,sum_image inj]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro y hy
  exact monoE (exp_pos _).le (surv_le hs) _ (fun I _ ↦ M.cell_lift ne sub fixed ba y hy D D' I inc)

end Branching.Program.ClockEntropy.Model
end

noncomputable section
namespace Branching.Program.ClockEntropy.Model
open Finset Real History LightSites
open scoped Classical
variable {n p : ℕ} (M : Model n p) {A B : Finset (W n)}
    {U V F : Finset (Fin n)} {x : W n}
    (ne : B.Nonempty) (sub : B ⊆ M.X) (fixed : ∀ y ∈ B, ∀ j, j ∉ U → y j = x j)
    {s t : ℝ}

/-- Expected log cell size when every site of V is sampled and only the
sampled sites inside F are hidden. -/
def secondMask (A : Finset (W n)) (s t : ℝ) (V F : Finset (Fin n)) (y : W n) :=
  E t V.toList fun D ↦ M.atMask A s (D.filter fun k ↦ decide (k ∈ F)) y

/-- Every realized cell contains its center and hence has nonnegative log size. -/
theorem mask_nonneg (F V : Finset (Fin n)) (hy : x ∈ A) (hs : 0 ≤ s)
    (lo : 0 ≤ t) (hi : t ≤ 1) : 0 ≤ M.secondMask A s t V F x := by
  unfold secondMask atMask
  rw [← con t V.toList 0]
  apply monoE lo hi
  intro D _
  rw [← con _ (allL p) 0]
  apply monoE (exp_pos _).le (surv_le hs)
  intro I _
  have b (d : List (Fin n)) : 1 ≤ (cell A (M.tag I) d x).card :=
    card_pos.mpr ⟨x,inside _ _ hy⟩
  exact Real.logb_nonneg (by norm_num) (by exact_mod_cast b _)

/-- Thinning the larger mask leaves at least the entropy on the restricted coordinates. -/
theorem lift_entropy (ba : B ⊆ A) (uf : U ⊆ F) (fv : F ⊆ V) (hs : 0 ≤ s)
    (lo : 0 ≤ t) (hi : t ≤ 1) :
    (M.restriction U x B ne sub fixed).H s t ≤ av B (M.secondMask A s t V F) := by
  let R := M.restriction U x B ne sub fixed
  let sel (D : List (Fin n)) := D.filter fun k ↦ decide (k ∈ F)
  have main : R.H s t ≤ E t V.toList (fun D ↦ av B (M.atMask A s (sel D))) := by
    apply compare_E lo hi (embedSites U) _ _ (nodup_toList _) (fun j _ ↦
      mem_toList.mpr (fv (uf (indexSites U j).property)))
    · intro u v same
      apply av_eq
      intro y _
      apply eqE
      intro I _
      apply congrArg bits
      ext z
      have agree (j) : j ∈ sel u ↔ j ∈ sel v := by simp only [sel,List.mem_filter,same.mem_iff]
      simp only [cell_iff,agree]
    · intro D D' inc
      apply M.lift_clock ne sub fixed ba hs
      intro j hj
      exact List.mem_filter.mpr ⟨inc j hj,decide_eq_true (uf (indexSites U j).property)⟩
  exact main.trans_eq (eav _ _ _ _)

/-- Averaging first within each adaptive fiber preserves the uniform mean. -/
theorem fiber_average (F : Finset (Fin n)) (L : W n → Fin n → Prop) (f : W n → ℝ) :
    av A (fun x ↦ av (LightSites.fiber M.X L F A x) f) = av A f := by
  let z := agrees M.X L F
  have eq (x) : cell A z (List.finRange n) x = LightSites.fiber M.X L F A x := by
    ext y
    simp only [cell_iff,LightSites.fiber,mem_filter,List.mem_finRange,
      not_true_eq_false,IsEmpty.forall_iff,
      implies_true,and_true]
    apply and_congr_right
    intro _
    exact ⟨fun h ↦ (congrFun h y).mp (show z y y from fun _ _ ↦ rfl),fun h ↦ (agreements _ _ h).2⟩
  have h := tower A z (List.finRange n) (fun _ ↦ f)
  simpa only [eq] using h

end Branching.Program.ClockEntropy.Model
end

noncomputable section
namespace Branching.Program.ClockEntropy.Model
open Finset Real History LightSites
open scoped Classical
variable {n p : ℕ} (M : Model n p) {A : Finset (W n)}
    {V F : Finset (Fin n)} {s t : ℝ}

/-- Average over the adaptive partition for one fixed first mask.
The extra information that specifies the fiber can only lower entropy. -/
theorem mask_average (L : W n → Fin n → Prop) (h b : ℝ)
    (fv : F ⊆ V) (hs : 0 ≤ s) (lo : 0 < t) (hi : t ≤ 1)
    (bound : ∀ x ∈ A, h * LightSites.loss M.X L F A x < (sites M.X L F x).card →
      let U := sites M.X L F x
      let B := LightSites.fiber M.X L F A x
      ∃ (ne : B.Nonempty) (sub : B ⊆ M.X) (fixed : ∀ y ∈ B, ∀ j, j ∉ U → y j = x j),
        0 < U.card ∧ b ≤ (M.restriction U x B ne sub fixed).F s t) :
    (∑ x ∈ A, kept M.X L F A x h) * (t*b) ≤ ∑ x ∈ A, M.secondMask A s t V F x := by
  by_cases ha : A.Nonempty
  · have k : av A (fun x ↦ kept M.X L F A x h * (t*b)) ≤
        av A (M.secondMask A s t V F) := by
      rw [← M.fiber_average F L (M.secondMask A s t V F)]
      apply av_le
      intro x hx
      unfold kept
      split
      · rw [zero_mul]
        exact av_nonneg _ _ fun y hy ↦ M.mask_nonneg F V (mem_filter.mp hy).1 hs lo.le hi
      rename_i hot
      obtain ⟨ne,sub,fixed,dim,lower⟩ := bound x hx (lt_of_not_ge hot)
      have uf : sites M.X L F x ⊆ F := filter_subset _ _
      apply le_trans _ (M.lift_entropy ne sub fixed (filter_subset _ _) uf fv hs lo.le hi)
      rw [Model.F,Model.size] at lower
      simp only [restriction,card_univ,Fintype.card_fin] at lower
      rw [← mul_assoc,mul_comm _ b]
      exact (le_div_iff₀ (by positivity)).mp lower
    rw [av,av,← sum_mul] at k
    exact (div_le_div_iff_of_pos_right (by exact_mod_cast card_pos.mpr ha : (0:ℝ)<A.card)).mp k
  · simp [not_nonempty_iff_eq_empty.mp ha]

end Branching.Program.ClockEntropy.Model
end

noncomputable section
namespace Branching.Program.ClockEntropy
open Finset LightSites
open scoped Classical
variable {X C : Type} [Fintype X] [Fintype C]

/-- Restriction by independent uniform colors is Bernoulli retention.
The equality holds for every real test function on the ordered list. -/
theorem select_color (a : C) (D : List X) (nd : D.Nodup) (f : List X → ℝ) :
    ∑ z : X → C, f (D.filter fun k ↦ decide (z k = a)) =
      Fintype.card (X → C) * E (1/Fintype.card C) D f := by
  let _ : Nonempty C := ⟨a⟩
  induction D generalizing f with
  | nil => simp [e0]
  | cons k D ih =>
    obtain ⟨out,nd⟩ := List.nodup_cons.mp nd
    let cut (z : X → C) := D.filter fun j ↦ decide (z j = a)
    let inc (z : X → C) := f (k :: cut z) - f (cut z)
    have off (z z' : X → C) (h : ∀ j, j ≠ k → z j = z' j) : inc z = inc z' := by
      have e : cut z = cut z' := by
        apply List.filter_congr
        intro j hj
        rw [h j (by rintro rfl; contradiction)]
      unfold inc
      rw [e]
    have part (z : X → C) : f ((k::D).filter fun j ↦ decide (z j = a)) =
        f (cut z) + (if z k = a then inc z else 0) := by
      by_cases e : z k = a
      · simp [inc,cut,e]
      · simp [cut,e]
    rw [sum_congr rfl (fun z _ ↦ part z),sum_add_distrib,ec]
    have f0 : ∑ z, f (cut z) = _ := ih nd f
    have f1 : ∑ z, f (k :: cut z) = _ := ih nd (fun b ↦ f (k::b))
    have eq := split_colors k a inc off
    have eq' : (∑ z, if z k = a then inc z else 0) =
        (∑ z, inc z) / Fintype.card C :=
      (eq_div_iff (by positivity)).mpr (by rw [mul_comm];exact eq)
    rw [eq',show ∑ z, inc z = (∑ z, f (k :: cut z)) - ∑ z, f (cut z) from sum_sub_distrib _ _,
      f0,f1]
    ring

omit [Fintype X] in
/-- Independent thinning of an ordered sample multiplies the two retention rates. -/
theorem thin_twice (t q : ℝ) (D : List X) (f : List X → ℝ) :
    E t D (fun d ↦ E q d f) = E (t*q) D f := by
  induction D generalizing f with
  | nil => rfl
  | cons k D ih =>
    simp only [ec,plus,times,ih]
    ring

/-- The final mask has the prescribed product law even though the
intermediate fibers were chosen as a function of the exterior. -/
theorem composite (a : C) (V : Finset X) (t : ℝ) (f : List X → ℝ) :
    (∑ z : X → C, E t V.toList fun D ↦ f (D.filter fun k ↦ decide (k ∈ mask V a z))) =
      Fintype.card (X → C) * E (t*(1/Fintype.card C)) V.toList f := by
  rw [← liftSum,← thin_twice,← times]
  apply eqE
  intro D hd
  rw [← select_color a D (hd.nodup (nodup_toList _))]
  apply sum_congr rfl
  intro z _
  apply congrArg f
  apply List.filter_congr
  intro k hk
  simp [mask,mem_toList.mp (hd.subset hk)]

end Branching.Program.ClockEntropy
end

noncomputable section
namespace Branching.Program.ClockEntropy.Model
open Finset Real History LightSites
open scoped Classical
variable {n p : ℕ} (M : Model n p) {A : Finset (W n)}
    {V : Finset (Fin n)} {s t : ℝ} {C : Type} [Fintype C]

/-- Bits of uncertainty left after applying the original clocks and
an ordinary product mask to the indicated subset of inputs. -/
def retainedEntropy (A : Finset (W n)) (V : Finset (Fin n)) (s t : ℝ) :=
  av A fun x ↦ E t V.toList fun D ↦ M.atMask A s D x

/-- Sum over the first colors to recover product sampling at the final density. -/
theorem second_total (c : C) (A : Finset (W n)) (V : Finset (Fin n)) (s t : ℝ) :
    (∑ z : Fin n → C, ∑ x ∈ A, M.secondMask A s t V (mask V c z) x) =
      Fintype.card (Fin n → C) * (∑ x ∈ A,
        E (t*(1/Fintype.card C)) V.toList fun D ↦ M.atMask A s D x) := by
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro x _
  unfold secondMask
  convert! composite c V t (fun D ↦ M.atMask A s D x) using 1 <;> congr!

/-- Transfer the entropy of the retained restrictions back to the
original set, under a product mask of density t divided by the number
of colors. The final entropy does not reveal the adaptive partition. -/
theorem original_mask (c : C) (ne : A.Nonempty) (hs : 0 ≤ s) (lo : 0 < t) (hi : t ≤ 1)
    (L : W n → Fin n → Prop) (h b : ℝ) (bp : 0 ≤ b)
    (mass : enough M.X A L V c h)
    (bound : ∀ (F : Finset (Fin n)) (x : W n), x ∈ A →
      h * LightSites.loss M.X L F A x < (sites M.X L F x).card →
      let U := sites M.X L F x
      let B := LightSites.fiber M.X L F A x
      ∃ (ne : B.Nonempty) (sub : B ⊆ M.X) (fixed : ∀ y ∈ B, ∀ j, j ∉ U → y j = x j),
        0 < U.card ∧ b ≤ (M.restriction U x B ne sub fixed).F s t) :
    ((55/256:ℝ) * V.card / Fintype.card C - (4+h) * gap A) * (t*b) ≤
      M.retainedEntropy A V s (t*(1/Fintype.card C)) := by
  let _ : Nonempty C := ⟨c⟩
  have agg := sum_le_sum (s:=univ) fun (z : Fin n → C) _ ↦
    M.mask_average L h b (show mask V c z ⊆ V from filter_subset _ _) hs lo hi (bound _)
  rw [← sum_mul,M.second_total] at agg
  have cost := mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mpr mass)
    (show 0 ≤ t*b by positivity)
  have ap : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr ne
  unfold retainedEntropy av
  rw [le_div_iff₀ ap]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card (Fin n → C) by positivity)
  apply le_trans _ agg
  refine le_trans (b:=((55/256:ℝ) * A.card * V.card * share (Fin n) C -
      (4+h) * Fintype.card (Fin n → C) * A.card * gap A) * (t*b)) ?_ ?_
  · have val : share (Fin n) C = (Fintype.card (Fin n → C):ℝ) / Fintype.card C := by
      unfold share
      congr!
    rw [val]
    exact le_of_eq (by ring)
  · convert! cost using 1 <;> congr!

end Branching.Program.ClockEntropy.Model
end

noncomputable section
namespace Branching.Program.Witness.Graph
open Finset TraceBias ClockEntropy LightSites Protection Real
open scoped Classical
variable {N p T : ℕ} {Q C : Type} [Fintype C] {G : Graph (Fin N) Q}

/-- From timely walks to the entropy retained by the original mask,
simultaneously for all large subsets. The selected sites, exterior
bits and adaptive fibers are absent from the final experiment. -/
theorem endpoint_mask [Fintype Q] {s : Finset (W N)} (ne : s.Nonempty)
    (cover : ∀ x ∈ s, G.Short T x) (hp : 0 < p) :
    ∃ P : Partition G s T p, s.card ≤ Fintype.card Q ^ p * P.domain.card ∧
      let M := P.model univ P.nonempty (Subset.refl _)
      ∀ (V : Finset (Fin N)) (_ : C) (b : ℕ) (a d y u : ℝ),
        Window d y → 0 < u → a+32*y/d^4 ≤ 0 → 64*b ≤ Fintype.card C →
        32 * (∑ x ∈ P.domain,
          (V.filter (fun i ↦ ¬ certified P.domain (M.lightAt (y/u)) b x i)).card) ≤
          P.domain.card * V.card →
        ∀ A ⊆ P.domain, A.Nonempty → P.domain.card ≤ 8 * A.card →
          let t := exp (a+32*y/d^4)
          let e := exp (-(4*y*(1+8192*d)))
          ((55/256:ℝ)*V.card/Fintype.card C - (4+Model.price a) * gap A) * (t*e) ≤
            M.retainedEntropy A V u (t*(1/Fintype.card C)) := by
  obtain ⟨P,sz,core⟩ := endpoint_slices (C:=C) ne cover hp
  refine ⟨P,sz,?_⟩
  intro M V c b a d y u win up room cb few A sub hn big t e
  have h := core V c b a d y u win up room cb few A sub hn big
  exact M.original_mask c hn up.le (exp_pos _) (exp_le_one_iff.mpr room)
    (M.lightAt (y/u)) (Model.price a) e (exp_pos _).le h.1 h.2

end Branching.Program.Witness.Graph
end
