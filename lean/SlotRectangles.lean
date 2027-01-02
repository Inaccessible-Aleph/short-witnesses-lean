import SpliceInformation

/-!
# Agreement of local witnesses under three perturbations

An orientation can be chosen separately at each slot after the perturbations.
A pair of lists at two shifted inputs always shares the original word when the
shifts avoid the assigned tests. Even the best pair per slot must have low
normalized agreement across the slots, except on a small set of trials.
-/

noncomputable section
namespace Branching.Program.SuperlinearTime
open Finset Real TraceBias ThreeReturns ThreeReturns.Walk Family.Canonical
open Witness Witness.Graph ClockEntropy ThreeReturns.Mixture
open scoped Classical
variable {N p t T D m : ℕ} {Q : Type} {G : Graph (Fin N) Q}
  {B L : Finset (Bits (Fin N))} {b : Bool} {S j : ℝ}

namespace Rectangles.Slots
variable {U : Type} [Fintype U]

section
/-- Record tuples may be indexed first by slot or first by color. -/
def together (p : ℕ) (U : Type) : (Fin p → Record U) ≃ Record (Fin p → U) where
  toFun a := (fun h ↦ (a h).1, fun h ↦ (a h).2.1, fun h ↦ (a h).2.2)
  invFun a h := (a.1 h,a.2.1 h,a.2.2 h)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The tensor product of all slot tests keeps each view separate. -/
def tensor (F : Fin p → Fin 3 → View N t → U × U → ℝ) (i : Fin 3)
    (z : View N t) (a : (Fin p → U) × (Fin p → U)) :=
  ∏ h, F h i z (a.1 h,a.2 h)

/-- Energy is multiplicative under the product of the tests. -/
theorem tensor_unit (F : Fin p → Fin 3 → View N t → U × U → ℝ)
    (ok : ∀ h i z, energy (F h i z) ≤ 1) (i : Fin 3) (z : View N t) :
    energy (tensor F i z) ≤ 1 := by
  have eq : energy (tensor F i z) = ∏ h, energy (F h i z) := by
    simp only [energy,tensor,← prod_pow,Fintype.prod_sum]
    symm
    exact Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin p) (fun _ ↦ U) (fun _ ↦ U))
      _ _ (fun a ↦ rfl)
  rw [eq]
  exact prod_le_one₀ (fun _ _ ↦ sum_nonneg fun _ _ ↦ _root_.sq_nonneg _) (fun h _ ↦ ok h i z)

/-- Products of contractions require no additional norm factor. -/
theorem tensor_contract (F : Fin p → Fin 3 → View N t → U × U → ℝ)
    (x : W N) (d : Directions N t) :
    (∏ h, contract (F h) x d) = contract (tensor F) x d := by
  simp only [contract,network_sum,Fintype.prod_sum,tensor]
  refine Fintype.sum_equiv (together p U) _ _ fun a ↦ ?_
  rw [prod_mul_distrib,prod_mul_distrib]
  rfl

end

section

/-- A test consists of three local matrices of Frobenius norm at most one. -/
structure Test (N t : ℕ) (U : Type) [Fintype U] where
  entry : Fin 3 → View N t → U × U → ℝ
  norm : ∀ i z, energy (entry i z) ≤ 1
  positive : ∀ x d, 0 ≤ contract entry x d

/-- The individual score of a triple of observers. -/
def score (F : Test N t U) := contract F.entry

/-- For a fixed choice of tests, positivity on every slot suffices for a splice. -/
theorem assignment_bound (F : Fin p → Test N t U)
    (splice : ∀ x d, (∀ h, 0 < score (F h) x d) → G.Short T x)
    (hn : 5 ≤ N) (hd : D ≤ N) (ht : 0 < t) (hj : 8 ≤ j)
    (js : (t:ℝ) * exp j ≤ 2*D) (ne : B.Nonempty) (cap : deficit N B.card ≤ t)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D)) :
    (∑ x ∈ B, avg fun d ↦ ∏ h, score (F h) x d) ≤ B.card * exp (-(t:ℝ) * (j-201)) := by
  have : Nonempty (Fin (N/5)) := ⟨⟨0,by omega⟩⟩
  obtain ⟨tn,bd⟩ := joint_scale hn hd ht hj js
  let K := tensor (fun h ↦ (F h).entry)
  have unit : ∀ i z, energy (K i z) ≤ 1 := tensor_unit _ fun h ↦ (F h).norm
  let f := fun x d ↦ ∏ h, score (F h) x d
  have eq : ∀ x d, f x d = contract K x d := tensor_contract _
  have uu : ∀ x d, 0 ≤ f x d ∧ f x d ≤ 1 := by
    intro x d
    refine ⟨prod_nonneg (fun h _ ↦ (F h).positive x d),?_⟩
    rw [eq]
    exact network_le (unit _ _) (unit _ _) (unit _ _)
  have ok : ∀ x d, 0 < f x d → G.Short T x := by
    intro x d pos
    refine splice x d fun h ↦ ((F h).positive x d).lt_of_ne fun h0 ↦ ?_
    exact pos.ne' (prod_eq_zero (mem_univ h) h0.symm)
  have raw := mean_signed B f uu (fun x ↦ quartic N x = b)
    (fun x ↦ G.Short T x ∧ quartic N x ≠ b) (fun x d pos bad ↦ ⟨ok x d pos,bad⟩)
  have est : (∑ x ∈ B, avg (f x)) / (Fintype.card (W N):ℝ) ≤
      2 * scaleLoss (N/5) t + 2 * exp (-((D:ℝ)*log 2)) := by
    refine raw.trans (add_le_add ?_
      (mul_le_mul_of_nonneg_left (deadline_error _ err) (by norm_num)))
    simp_rw [eq]
    convert! signed_contraction hn ht tn b K unit using 1
    congr!
  have pos : (0:ℝ) < B.card := by exact_mod_cast ne.card_pos
  apply (div_le_div_iff_of_pos_right (show 0 < (Fintype.card (W N):ℝ) by positivity)).mp
  have upper : 2 * scaleLoss (N/5) t + 2 * exp (-((D:ℝ)*log 2)) ≤
      exp (log 6 + -(t:ℝ)*(j-195)) := by
    rw [exp_add,exp_log (by norm_num)]
    unfold scaleLoss at *
    linarith only [bd,exp_pos (-(t:ℝ)*(log (((N/5:ℕ):ℝ)/t) - 190))]
  refine (est.trans upper).trans ?_
  rw [← div_mul_eq_mul_div, ← exp_log (div_pos pos (by positivity)),← exp_add,exp_le_exp,
    log_div pos.ne' (by positivity)]
  have d := mul_le_mul_of_nonneg_right cap (show (0:ℝ) ≤ log 2 by linarith [half_log_two])
  rw [deficit_nat] at d
  have l := mul_le_mul_of_nonneg_left
    (show log 2 ≤ 1 by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
    (Nat.cast_nonneg (α:=ℝ) t)
  linarith only [d,l,show (1:ℝ) ≤ t by exact_mod_cast ht,
    log_le_sub_one_of_pos (by norm_num : (0:ℝ)<6)]

end

section

variable {C : Type} [Fintype C] (F : Fin p → C → Test N t U)

/-- The ordering of the tests may depend on both the input and the strings. -/
def hit (u : ℝ) (x : W N) (d : Directions N t) :=
  ∃ c : Fin p → C, exp (-u) ≤ ∏ h, score (F h (c h)) x d

/-- Probability of an event under independent uniform strings and a uniform input. -/
def probability (B : Finset (W N)) (A : W N → Directions N t → Prop) :=
  (∑ x ∈ B, avg fun d ↦ if A x d then (1:ℝ) else 0) / B.card

/-- Adaptively choosing a different test at each slot loses just the number of assignments. -/
theorem adaptive_bound (splice : ∀ x d, (∀ h, ∃ i, 0 < score (F h i) x d) → G.Short T x)
    (hn : 5 ≤ N) (hd : D ≤ N) (ht : 0 < t) (hj : 8 ≤ j)
    (js : (t:ℝ) * exp j ≤ 2*D) (ne : B.Nonempty) (cap : deficit N B.card ≤ t)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D)) :
    ∀ u, probability B (hit F u) ≤ (Fintype.card C:ℝ)^p * exp (u-t*(j-201)) := by
  intro u
  let g := fun (c : Fin p → C) x d ↦ ∏ h, score (F h (c h)) x d
  have upper (c : Fin p → C) :
      (∑ x ∈ B, avg (g c x)) ≤ B.card * exp (-(t:ℝ) * (j-201)) :=
    assignment_bound (fun h ↦ F h (c h))
      (fun x d good ↦ splice x d (fun h ↦ ⟨c h,good h⟩)) hn hd ht hj js ne cap err
  have point (x : W N) (d : Directions N t) :
      exp (-u) * (if hit F u x d then (1:ℝ) else 0) ≤ ∑ c, g c x d := by
    have nn (c) (_ : c ∈ univ) : 0 ≤ g c x d :=
      prod_nonneg fun h _ ↦ (F h (c h)).positive x d
    split
    · rename_i a
      obtain ⟨c,hc⟩ := a
      rw [mul_one]
      exact hc.trans (single_le_sum nn (mem_univ c))
    · rw [mul_zero]
      exact sum_nonneg nn
  have one (x : W N) : exp (-u) * (avg fun d ↦ if hit F u x d then (1:ℝ) else 0) ≤
      ∑ c, avg (g c x) := by
    rw [← avg_mul]
    refine (avg_mono (point x)).trans_eq ?_
    simp_rw [avg_eq,← Finset.sum_div]
    rw [sum_comm]
  have many := sum_le_sum (s:=B) fun x _ ↦ one x
  rw [← mul_sum,sum_comm] at many
  have a := many.trans (sum_le_sum (s:=univ) fun c _ ↦ upper c)
  rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow] at a
  have bpos : (0:ℝ) < B.card := by exact_mod_cast ne.card_pos
  rw [probability,div_le_iff₀ bpos]
  apply (mul_le_mul_iff_right₀ (exp_pos (-u))).mp
  refine a.trans_eq ?_
  rw [show -(t:ℝ)*(j-201) = -u + (u-t*(j-201)) by ring,exp_add]
  ring

end

section

/-- The two observers sharing color i give square roots of subprobabilities
on the same alphabet. Only the two rows indexed by the other colors are used. -/
structure Pair (N t : ℕ) (U : Type) [Fintype U] where
  value : Fin 3 → View N t → U → ℝ
  norm : ∀ j z, energy (value j z) ≤ 1
  positive : ∀ j z r, 0 ≤ value j z r

variable (F : Pair N t U)

/-- The affinity of the two lists of weights on a slice. -/
def overlap (i : Fin 3) (x : W N) (d : Directions N t) :=
  ∑ r, F.value (leftIndex i) (missing (leftIndex i) x d) r *
    F.value (rightIndex i) (missing (rightIndex i) x d) r

/-- Positive overlap is equivalent to a common name with positive weights. -/
theorem coincides (i : Fin 3) (x : W N) (d : Directions N t) :
    0 < overlap F i x d ↔ ∃ r, 0 < F.value (leftIndex i) (missing (leftIndex i) x d) r ∧
      0 < F.value (rightIndex i) (missing (rightIndex i) x d) r := by
  have pos := fun r ↦ mul_nonneg (F.positive (leftIndex i) (missing (leftIndex i) x d) r)
    (F.positive (rightIndex i) (missing (rightIndex i) x d) r)
  constructor
  · intro h
    by_contra! no
    refine h.not_ge (sum_nonpos fun r _ ↦ ?_)
    rcases lt_or_ge 0 (F.value (leftIndex i) (missing (leftIndex i) x d) r) with a|a
    · exact mul_nonpos_of_nonneg_of_nonpos a.le (no r a)
    · exact mul_nonpos_of_nonpos_of_nonneg a (F.positive _ _ _)
  · rintro ⟨r,a,b⟩
    exact (mul_pos a b).trans_le (single_le_sum (fun r _ ↦ pos r) (mem_univ r))

variable [Inhabited U]

/-- Give a fixed symbol to each edge of the triangle outside this pair. -/
def pad (i k j : Fin 3) (z : View N t) (r : U) :=
  if k = i then F.value j z r else if r = default then 1 else 0

/-- Padding does not increase the norm. -/
theorem pad_unit (i k j : Fin 3) (z : View N t) : energy (pad F i k j z) ≤ 1 := by
  by_cases h : k = i
  · simpa [pad,h,energy] using F.norm j z
  · simp [pad,h,energy,ite_pow]

/-- Each observer takes the product of the weights on its incident edges. -/
def localMatrix (i j : Fin 3) (z : View N t) (a : U × U) :=
  pad F i (leftIndex j) j z a.1 * pad F i (rightIndex j) j z a.2

/-- Each observer can use a unit matrix. -/
theorem local_unit (i j : Fin 3) (z : View N t) : energy (localMatrix F i j z) ≤ 1 := by
  have h : energy (localMatrix F i j z) = energy (pad F i (leftIndex j) j z) *
      energy (pad F i (rightIndex j) j z) := by
    simp only [energy,localMatrix,Fintype.sum_prod_type,mul_pow,Finset.sum_mul,Finset.mul_sum]
    rw [sum_comm]
  rw [h]
  exact (mul_le_mul (pad_unit F _ _ _ _) (pad_unit F _ _ _ _)
    (sum_nonneg fun _ _ ↦ _root_.sq_nonneg _) zero_le_one).trans (by norm_num)

/-- Contracting the three padded matrices gives precisely the pair affinity. -/
theorem as_test (i : Fin 3) (x : W N) (d : Directions N t) :
    contract (localMatrix F i) x d = overlap F i x d := by
  fin_cases i <;> simp [contract,network_sum,Fintype.sum_prod_type,side,
    localMatrix,pad,overlap,leftIndex,rightIndex,ite_mul,mul_ite]

end

section

variable (F : ℕ → Fin 3 → Pair N t U)

/-- Every common name must permit the current slot. Different cells can use
different words, with no choice of a single word for a whole rectangle. -/
def certified (G : Graph (Fin N) Q) : Q → List ℕ → List Q → Prop
  | q, [], ts => ts = [] ∧ q = G.sink
  | q, a::l, v::ts =>
    (∀ x d i r, 0 < (F l.length i).value (leftIndex i) (missing (leftIndex i) x d) r →
      0 < (F l.length i).value (rightIndex i) (missing (rightIndex i) x d) r →
      ∃ w, G.Piece a q v w ∧ Fits x w) ∧ certified G v l ts
  | _, _::_, [] => False

/-- Common names in all slots concatenate at the fixed endpoints. -/
theorem slots_walk {q : Q} {l : List ℕ} {ts : List Q}
    (h : certified F G q l ts) (x : W N) (d : Directions N t)
    (obs : ∀ k < l.length, ∃ i, 0 < overlap (F k i) i x d) :
    ∃ w, G.Walk q w G.sink ∧ Fits x w ∧ w.length ≤ l.sum := by
  induction l generalizing q ts with
  | nil =>
    rw [certified] at h
    rw [h.2]
    exact ⟨[],.empty _,by simp [Fits],by simp⟩
  | cons a l ih =>
    cases ts with
    | nil => simp [certified] at h
    | cons v ts =>
      rw [certified] at h
      obtain ⟨i,hi⟩ := obs l.length (by simp)
      obtain ⟨r,left,right⟩ := (coincides _ _ _ _).mp hi
      obtain ⟨u,⟨walk,le⟩,fit⟩ := h.1 x d i r left right
      obtain ⟨w,path,ok,cap⟩ := ih h.2 fun k hk ↦ obs k (by simp;omega)
      exact ⟨u++w,walk.join path,fits_append.mpr ⟨fit,ok⟩,
        by rw [List.length_append,List.sum_cons];exact Nat.add_le_add le cap⟩

/-- Every assignment may choose its orientation after seeing the entire sample. -/
def affordable (p : ℕ) (u : ℝ) (x : W N) (d : Directions N t) :=
  ∃ c : Fin p → Fin 3, exp (-u) ≤ ∏ h : Fin p, overlap (F h (c h)) (c h) x d

/-- Realize a pair of predictors as a test by three observers. -/
def test [Inhabited U] (h : Fin p) (i : Fin 3) : Test N t U where
  entry := localMatrix (F h i) i
  norm := local_unit _ _
  positive x d := by
    rw [as_test]
    exact sum_nonneg fun r _ ↦ mul_nonneg ((F h i).positive _ _ r) ((F h i).positive _ _ r)

end

section

variable (F : ℕ → Fin 3 → Pair N t U)

/-- Under the original deadline and error budget, an arbitrary fractional
cover has a large cost with high probability, even with adaptive orientations. -/
theorem slot_bound [Nonempty U] (P : Partition G L T p)
    (cert : certified F G G.source P.lengths P.endpoints)
    (hn : 5 ≤ N) (hd : D ≤ N) (ht : 0 < t) (hj : 8 ≤ j)
    (js : (t:ℝ) * exp j ≤ 2*D) (ne : B.Nonempty) (cap : deficit N B.card ≤ t)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D)) :
    ∀ u, probability B (affordable F p u) ≤ (3:ℝ)^p * exp (u-t*(j-201)) := by
  let : Inhabited U := ⟨Classical.arbitrary U⟩
  have eq (k : Fin p) (i : Fin 3) (x : W N) (d : Directions N t) :
      score (test F k i) x d = overlap (F k i) i x d := as_test _ _ _ _
  have ok : ∀ x d, (∀ k : Fin p, ∃ i, 0 < score (test F k i) x d) → G.Short T x := by
    intro x d obs
    have h (k : ℕ) (hk : k < P.lengths.length) : ∃ i, 0 < overlap (F k i) i x d := by
      obtain ⟨i,hi⟩ := obs ⟨k,hk.trans_eq P.length⟩
      rw [eq] at hi
      exact ⟨i,hi⟩
    rw [← P.budget]
    exact slots_walk F cert x d h
  intro u
  have a := adaptive_bound (test (p:=p) F) ok hn hd ht hj js ne cap err u
  have same : hit (test (p:=p) F) u = affordable F p u := by
    funext x d
    simp only [hit,affordable,eq]
  simpa only [same,Fintype.card_fin,Nat.cast_ofNat] using a

/-- The parameters are fixed before the weights or test directions are chosen. -/
theorem class_tail [Fintype Q] [Nonempty U] (hn : 5 ≤ N) (hd : D ≤ N)
    (ne : L.Nonempty) (pp : 0 < p) (space : (Fintype.card Q:ℝ) ≤ (2:ℝ)^S)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D))
    (hj : 8 ≤ j) (room : p * exp j ≤ budgetRatio N D S L.card)
    (P : Partition G L T p) (size : L.card ≤ Fintype.card Q ^ p * P.domain.card) :
    let t := ⌈p * (S + deficit N L.card + 2)⌉₊
    ∀ F : ℕ → Fin 3 → Pair N t U, certified F G G.source P.lengths P.endpoints →
    ∀ u, probability P.domain (affordable F p u) ≤ (3:ℝ)^p * exp (u-t*(j-201)) := by
  intro t F cert
  have cost := record_cost P ne pp size space
  have sp := nonnegativeSpace G space
  have hd' := deficit_nonneg L ne
  have hi := (le_div_iff₀ (show 0 < S + deficit N L.card + 2 by linarith)).mp room
  have aa : 1 ≤ (p:ℝ) * (S + deficit N L.card + 2) := by
    linarith only [cost,deficit_nonneg P.domain P.nonempty]
  obtain ⟨ht,_,js⟩ := steps_at (j:=j) hd aa (by linarith) (by linarith only [hi])
  have l : deficit N P.domain.card + 2 ≤ t := cost.trans (Nat.le_ceil _)
  exact slot_bound F P cert hn hd ht hj js P.nonempty (by linarith) err

end

section

/-- Normalize each list separately. Empty lists have score zero. -/
def lists (A : Fin 3 → View N t → Finset U) : Pair N t U where
  value i z r := if r ∈ A i z then (√((A i z).card:ℝ))⁻¹ else 0
  positive _ _ _ := by split <;> positivity
  norm i z := by
    unfold energy
    simp only [ite_pow,zero_pow (by decide : 2 ≠ 0),inv_pow,sq_sqrt (Nat.cast_nonneg _)]
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
    rcases eq_or_ne (A i z).card 0 with h|h
    · simp [h]
    exact (mul_inv_cancel₀ (by exact_mod_cast h)).le

/-- The normalized number of common names. -/
def fraction (A B : Finset U) :=
  ((A ∩ B).card:ℝ) / (√(A.card:ℝ)*√(B.card:ℝ))

/-- For uniform scores the affinity is the normalized intersection size. -/
theorem overlap_lists (A : Fin 3 → View N t → Finset U) (i : Fin 3)
    (x : W N) (d : Directions N t) :
    overlap (lists A) i x d = fraction (A (leftIndex i) (missing (leftIndex i) x d))
      (A (rightIndex i) (missing (rightIndex i) x d)) := by
  let a := A (leftIndex i) (missing (leftIndex i) x d)
  let b := A (rightIndex i) (missing (rightIndex i) x d)
  have f (r : U) : (if r ∈ a then (√(a.card:ℝ))⁻¹ else 0) *
      (if r ∈ b then (√(b.card:ℝ))⁻¹ else 0) =
      if r ∈ a ∩ b then (√(a.card:ℝ)*√(b.card:ℝ))⁻¹ else 0 := by
    by_cases u : r ∈ a <;> by_cases v : r ∈ b <;> simp [u,v,mul_comm]
  change (∑ r, (if r ∈ a then (√(a.card:ℝ))⁻¹ else 0) *
    (if r ∈ b then (√(b.card:ℝ))⁻¹ else 0)) = fraction a b
  simp_rw [f]
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,fraction,div_eq_mul_inv]

/-- Positive weight entails membership even if empty lists are allowed. -/
theorem listed {A : Fin 3 → View N t → Finset U} {r : U} {i : Fin 3} {z : View N t}
    (h : 0 < (lists A).value i z r) : r ∈ A i z := by
  by_contra a
  simp [lists,a] at h

end

section

/-- An absent string is not applied. -/
def translate {s : ℕ} (w : Fin (N/5) ↪ Fin N) (a : Option (Fin s → Fin (N/5)))
    (z : W N) := match a with
  | none => z
  | some d => move w d z

/-- A single shift can be recovered from the two visible strings. -/
def decode (z : View N t) :=
  translate (threePools N 2) z.2.2.2 <| translate (threePools N 0) z.2.1 <|
    translate (threePools N 1) z.2.2.1 z.1

/-- Recover the shifted input for any of the three observers. -/
theorem decode_missing (x : W N) (d : Directions N t) (i : Fin 3) :
    decode (missing i x d) = observations x d i := by
  let w := threePools N
  fin_cases i <;> simp [decode,missing,translate,center,shift,observations]
  · rw [move_twice,move_comm,move_twice]
  · rw [move_comm (w 0) (w 1),move_twice,move_comm,move_twice]
  · rw [move_twice,move_twice]

end

section

/-- Use a fixed index for each distinct word in the slot. -/
def key (w : W N → ℕ → Word (Fin N)) (k : ℕ) (x : W N) :=
  Classical.choose (show ∃ z, w z k = w x k from ⟨x,rfl⟩)

/-- Decode the slot representative. -/
theorem key_word (w : W N → ℕ → Word (Fin N)) (k : ℕ) (x : W N) :
    w (key w k x) k = w x k :=
  Classical.choose_spec (show ∃ z, w z k = w x k from ⟨x,rfl⟩)

/-- Exactly one name for each distinct slot word. -/
theorem key_eq (w : W N → ℕ → Word (Fin N)) (k : ℕ) (x y : W N) :
    key w k x = key w k y ↔ w x k = w y k := by
  constructor
  · intro a
    rw [← key_word w k x,a,key_word w k y]
  · intro a
    unfold key
    simp only [a]

/-- The catalogue contains the distinct selected words that fit this input. -/
def catalogue (B : Finset (W N)) (w : W N → ℕ → Word (Fin N)) (k : ℕ) (y : W N) :=
  (B.filter (fun x ↦ Fits y (w x k))).image (key w k)

/-- A slot certificate from the catalogue on each of two shifted inputs. -/
def proposed (B : Finset (W N)) (w : W N → ℕ → Word (Fin N)) (t k : ℕ) (_ : Fin 3) :
    Pair N t (W N) := lists fun _ z ↦ catalogue B w k (decode z)

/-- The shifted lists are sound for the slot, whatever the orientation. -/
theorem lists_certified {q : Q} {l : List ℕ} {ts : List Q}
    {w : W N → ℕ → Word (Fin N)}
    (ne : B.Nonempty) (read : ∀ y ∈ B, G.reads y (w y) q l ts) :
    certified (proposed B w t) G q l ts := by
  induction l generalizing q ts with
  | nil =>
    obtain ⟨x,hx⟩ := ne
    simpa [certified,reads] using read x hx
  | cons a l ih =>
    cases ts with
    | nil =>
      obtain ⟨x,hx⟩ := ne
      simpa [certified,reads] using read x hx
    | cons z ts =>
      simp only [reads] at read
      rw [certified]
      refine ⟨?_,ih fun y hy ↦ (read y hy).2.2⟩
      intro x d i r left right
      obtain ⟨y,hy,ry⟩ := mem_image.mp (listed left)
      obtain ⟨v,hv,rv⟩ := mem_image.mp (listed right)
      obtain ⟨mem,fy⟩ := mem_filter.mp hy
      have fv := (mem_filter.mp hv).2
      rw [decode_missing] at fy fv
      have eq := (key_eq w l.length y v).mp (ry.trans rv.symm)
      refine ⟨w y l.length,(read y mem).1,?_⟩
      intro u hu
      rcases separated_observations x d (leftIndex i) (rightIndex i)
        ((show ∀ i, leftIndex i ≠ rightIndex i by decide) i) u.1 with e|e
      · exact e.trans (fy u hu)
      · exact e.trans (fv u (eq ▸ hu))

end

section

/-- Condition on an allowed set of strings for each starting input separately. -/
def conditional (B : Finset (W N)) (A : W N → Finset (Directions N t))
    (event : W N → Directions N t → Prop) :=
  (∑ x ∈ B, (∑ d ∈ A x, if event x d then (1:ℝ) else 0) / (A x).card) / B.card

/-- Paying for conditional sampling uses the cardinality at each input. -/
theorem sample (event : W N → Directions N t → Prop)
    (A : W N → Finset (Directions N t)) (hn : 5 ≤ N)
    (mp : 0 < m) (free : ∀ x ∈ B, m^(14*t) ≤ (A x).card) :
    conditional B A event ≤ exp (14*t*log (((N/5:ℕ):ℝ)/m)) * probability B event := by
  let n := N/5
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by unfold n;omega)
  have mp' : (0:ℝ) < m := by exact_mod_cast mp
  have pow : exp (14*t*log (((N/5:ℕ):ℝ)/m)) = (n:ℝ)^(14*t)/(m:ℝ)^(14*t) := by
    rw [← div_pow,← exp_log (div_pos np mp'),← exp_nat_mul]
    simp [n]
  rw [pow,probability,conditional,← mul_div_assoc,mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun x hx ↦ ?_) (by positivity)
  let f := fun d ↦ if event x d then (1:ℝ) else 0
  have hf (d) : 0 ≤ f d := by unfold f;split <;> norm_num
  have l : (m:ℝ)^(14*t) ≤ (A x).card := by exact_mod_cast free x hx
  have c : (0:ℝ) < m^(14*t) := by positivity
  have h := div_le_div₀ (sum_nonneg fun d _ ↦ hf d)
    (sum_le_sum_of_subset_of_nonneg (f:=f) (subset_univ (A x)) (fun d _ _ ↦ hf d)) c l
  refine h.trans_eq ?_
  rw [avg_eq,Forecast.card_directions,Nat.cast_pow]
  change (∑ d, f d) / (m:ℝ)^(14*t) =
    (n:ℝ)^(14*t)/(m:ℝ)^(14*t) * ((∑ d, f d) / (n:ℝ)^(14*t))
  field_simp

end

section

variable (P : Partition G L T p) (c : ℕ → Fin 3)

/-- Compare the sets of fitting words after two different shifts. -/
def agreement (k : ℕ) (i : Fin 3) (x : W N) (d : Directions N t) :=
  let A := catalogue P.domain P.word k
  fraction (A (observations x d (leftIndex i))) (A (observations x d (rightIndex i)))

/-- Existence of a successful adaptive choice of pairs. -/
def substantial (u : ℝ) (x : W N) (d : Directions N t) :=
  ∃ a : Fin p → Fin 3, exp (-u) ≤ ∏ k : Fin p, agreement P k (a k) x d

/-- Random addresses drawn only from sites untested in the visible slots. -/
def freeStrings (t : ℕ) (x : W N) := sequences P.word c p t x (x,x,x)

/-- The catalogue overlap is the score achieved by the normalized lists. -/
theorem agreement_eq (k : ℕ) (i : Fin 3) (x : W N) (d : Directions N t) :
    overlap (proposed P.domain P.word t k i) i x d = agreement P k i x d := by
  rw [proposed,overlap_lists,decode_missing,decode_missing]
  rfl

/-- The chosen word still fits after a shift outside its assigned color. -/
theorem survives {x : W N} (ok : eligible P P.word c m x (x,x,x))
    {d : Directions N t} (hd : d ∈ freeStrings P c t x)
    {k : ℕ} (hk : k < p) {i : Fin 3} (neq : i ≠ c k) :
    Fits (observations x d i) (P.word x k) := by
  have e : recordWord P.word c (x,x,x) k = P.word x k := by
    unfold recordWord
    generalize c k = j
    fin_cases j <;> rfl
  rw [← e]
  have l : k < P.lengths.length := hk.trans_eq P.length.symm
  obtain ⟨a,hb⟩ := mem_product.mp hd
  obtain ⟨b,r⟩ := mem_product.mp hb
  fin_cases i
  · exact unchanged_slot ok a l neq
  · exact unchanged_slot ok b l neq
  · exact unchanged_slot ok r l neq

/-- Thus in the assigned orientation the intersection is never empty. -/
theorem common_word {x : W N} (hx : x ∈ P.domain) (ok : eligible P P.word c m x (x,x,x))
    {d : Directions N t} (hd : d ∈ freeStrings P c t x) {k : ℕ} (hk : k < p) :
    let A := catalogue P.domain P.word k
    key P.word k x ∈ A (observations x d (leftIndex (c k))) ∩
      A (observations x d (rightIndex (c k))) := by
  have h (i : Fin 3) (eq : i ≠ c k) :
      key P.word k x ∈ catalogue P.domain P.word k (observations x d i) :=
    mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,survives P c ok hd hk eq⟩,rfl⟩
  exact mem_inter.mpr ⟨h _ ((show ∀ i, leftIndex i ≠ i by decide) _),
    h _ ((show ∀ i, rightIndex i ≠ i by decide) _)⟩

end

section

/-- A bound on joint list agreement, after sampling only at free coordinates. -/
theorem catalogues (P : Partition G L T p) (c : ℕ → Fin 3) (mp : 0 < m)
    (ok : ∀ x ∈ B, eligible P P.word c m x (x,x,x))
    (hn : 5 ≤ N) (hd : D ≤ N) (ht : 0 < t) (hj : 8 ≤ j)
    (js : (t:ℝ) * exp j ≤ 2*D) (ne : B.Nonempty) (cap : deficit N B.card ≤ t)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D)) :
    ∀ u, conditional B (freeStrings P c t) (substantial P u) ≤
      (3:ℝ)^p * exp (u-t*(j-201-14*log (((N/5:ℕ):ℝ)/m))) := by
  intro u
  have a := slot_bound (proposed P.domain P.word t) P (lists_certified P.nonempty P.valid)
    hn hd ht hj js ne cap err u
  have ev : affordable (proposed P.domain P.word t) p u = substantial (t:=t) P u := by
    funext x d
    simp only [affordable,substantial,agreement_eq]
  rw [ev] at a
  refine (sample _ _ hn mp (fun x hx ↦ sequences_card (ok x hx))).trans
    ((mul_le_mul_of_nonneg_left a (exp_pos _).le).trans_eq ?_)
  rw [mul_left_comm,← exp_add]
  congr 2
  ring

variable {d : ℕ}

/-- A common set of starts with a guaranteed intersection but small normalized overlap. -/
def separation (P : Partition G L T p) (m t : ℕ) (j : ℝ) :=
  ∃ (c : ℕ → Fin 3) (B : Finset (W N)), B ⊆ P.domain ∧ B.Nonempty ∧
    P.domain.card ≤ 4*B.card ∧ (∀ x ∈ B, eligible P P.word c m x (x,x,x)) ∧
    (∀ x ∈ B, ∀ a ∈ freeStrings P c t x, ∀ k < p,
      let A := catalogue P.domain P.word k
      key P.word k x ∈ A (observations x a (leftIndex (c k))) ∩
        A (observations x a (rightIndex (c k)))) ∧
    ∀ u, conditional B (freeStrings P c t) (substantial P u) ≤
      (3:ℝ)^p * exp (u-t*(j-201-14*log (((N/5:ℕ):ℝ)/m)))

/-- The separation applies to any endpoint class of the guaranteed size. -/
theorem class_separation [Fintype Q] {j : ℝ} (hn : 5 ≤ N) (hd : D ≤ N)
    (ne : L.Nonempty) (ok : ∀ x ∈ L, quartic N x = b ∧ G.Short T x)
    (space : (Fintype.card Q:ℝ) ≤ (2:ℝ)^S)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D))
    (dp : 0 < d) (time : 128 * (T:ℝ) ≤ d * ((N/5:ℕ):ℝ))
    (big : exp (16*d) ≤ (p:ℝ)) (hj : 8 ≤ j) (room : p * exp j ≤ budgetRatio N D S L.card)
    (P : Partition G L T p) (size : L.card ≤ Fintype.card Q ^ p * P.domain.card) :
    ∃ m : ℕ, 0 < m ∧ log (((N/5:ℕ):ℝ)/m) ≤ 5*d ∧
       separation P m ⌈p * (S + deficit N L.card + 2)⌉₊ j := by
  obtain ⟨m,mp,small,c,B,sub,nb,bigB,okB,ht,js,cap⟩ :=
    record_selection hn hd ne ok space err dp time big hj room P size
  exact ⟨m,mp,small,c,B,sub,nb,bigB,okB,
    fun x hx _ ha _ hk ↦ common_word P c (sub hx) (okB x hx) ha hk,
    catalogues P c mp okB hn hd ht hj js nb cap err⟩

/-- Apply the result at the original graph, without any hypothesis about the catalogues. -/
theorem graph_separation [Fintype Q] {j : ℝ} (hn : 5 ≤ N) (hd : D ≤ N)
    (ne : L.Nonempty) (ok : ∀ x ∈ L, quartic N x = b ∧ G.Short T x)
    (space : (Fintype.card Q:ℝ) ≤ (2:ℝ)^S)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D))
    (dp : 0 < d) (time : 128 * (T:ℝ) ≤ d * ((N/5:ℕ):ℝ))
    (big : exp (16*d) ≤ (p:ℝ)) (hj : 8 ≤ j) (room : p * exp j ≤ budgetRatio N D S L.card) :
    ∃ P : Partition G L T p, L.card ≤ Fintype.card Q ^ p * P.domain.card ∧
    ∃ m : ℕ, 0 < m ∧ log (((N/5:ℕ):ℝ)/m) ≤ 5*d ∧
       separation P m ⌈p * (S + deficit N L.card + 2)⌉₊ j := by
  have pp : 0 < p := by exact_mod_cast ((exp_pos _).trans_le big)
  obtain ⟨P,size⟩ := partition_size ne (fun x hx ↦ (ok x hx).2) pp
  exact ⟨P,size,class_separation hn hd ne ok space err dp time big hj room P size⟩

end

end Rectangles.Slots
end Branching.Program.SuperlinearTime
end
