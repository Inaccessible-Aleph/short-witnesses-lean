import SlotRectangles

/-!
# How many positions account for poor agreement?

For the slots with small normalized intersections we bound the number of
distinct positions that their witnesses must read. First we price a union
of supports by summing over the words of the omitted slots. The second
estimate uses a random mask shared by all observers. It permits a different
word at each point of a two-pool fiber. The final counting lemmas pass from a statement
about typical triples of shifts to the number of distinct input strings.
-/

noncomputable section
namespace Branching.Program.SuperlinearTime
open Finset Real TraceBias ThreeReturns ThreeReturns.Walk Family.Canonical
open Witness Witness.Graph ClockEntropy ThreeReturns.Mixture
open scoped Classical
variable {N p t T D m : ℕ} {Q : Type} {G : Graph (Fin N) Q}
  {B L : Finset (Bits (Fin N))} {b : Bool} {S j : ℝ}

namespace Rectangles.Slots
open Ordered

section

/-- The uniform reference law. -/
def fair (N : ℕ) : Ordered.Product (Fin N) where
  prob _ _ := 1/2
  pos _ _ := by norm_num
  total _ := by norm_num

/-- The certificate price per distinct position at exponent one half. -/
def literalWeight : ℝ := √2 - 1

/-- Each literal has strictly positive weight. -/
theorem literal_weight_pos : 0 < literalWeight := by
  unfold literalWeight
  have a := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  nlinarith [Real.sqrt_nonneg 2]

/-- Each additional distinct literal decreases the weight. -/
theorem literal_weight_lt : literalWeight < 1 := by
  unfold literalWeight
  have a := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  nlinarith

/-- Under fair bits a cell is charged in proportion to its cardinality. -/
theorem uniform_volume (X : Cell (Fin N)) :
    volume (fair N) univ X = (X.card:ℝ) / 2^N := by
  simp [volume,atom,fair,div_eq_mul_inv]

/-- Literal prices multiply over the fixed sites. -/
theorem uniform_charge (c : Cert (Fin N)) :
    Ordered.charge (fair N) (1/2) univ c =
      literalWeight ^ (univ.filter fun k ↦ (c k).isSome).card := by
  rw [Ordered.charge,← prod_const,prod_filter]
  refine prod_congr rfl fun k _ ↦ ?_
  cases h : c k with
  | none => simp [Ordered.factor]
  | some e =>
    simp only [Ordered.factor,Ordered.weight,Ordered.pin,fair,Option.isSome_some,
      ↓reduceIte,literalWeight,← Real.sqrt_eq_rpow]
    rw [show 1 - 1 / (2:ℝ) = 1/2 by norm_num,one_div,sqrt_inv]
    have h2 : 0 < √2 := by positivity
    field_simp

end

section
variable (P : Partition G L T p) (R : Finset (Fin p))

/-- Each tested site in an omitted slot counts once, even if shared. -/
def sites (x : W N) := R.biUnion fun k ↦ (support (P.word x k)).toFinset

/-- Joint rank of the omitted slot words. The tag records all slots outside its argument,
so it is evaluated on the complement of R. -/
def bundle (x : W N) :=
  (P.model univ P.nonempty (Subset.refl _)).tag (Rᶜ).toList x

/-- A joint rank remembers precisely the words used in the selected slots. -/
theorem bundle_eq {x y : W N} (hx : x ∈ P.domain) (hy : y ∈ P.domain) :
    bundle P R x = bundle P R y ↔ ∀ k ∈ R, P.word x k = P.word y k := by
  unfold bundle
  rw [Model.tag_eq _ hx hy]
  simp only [mem_toList,mem_compl,not_not]
  exact forall_congr' fun i ↦ imp_congr_right fun _ ↦
    P.label_eq univ P.nonempty (Subset.refl _) i hx hy

/-- The joint certificate fixes the union of the tested positions. -/
theorem sites_eq {x : W N} (hx : x ∈ P.domain) :
    let M := P.model univ P.nonempty (Subset.refl _)
    (univ.filter fun k ↦ (M.stamp (Rᶜ).toList (bundle P R x) k).isSome) =
      sites P R x := by
  intro M
  ext k
  simp only [mem_filter,sites,mem_biUnion,mem_univ,true_and]
  change (M.stamp _ (M.tag _ x) k).isSome = true ↔ _
  rw [M.stamp_eq hx]
  simp only [apply_ite Option.isSome,Option.isSome_some,Option.isSome_none,
    ite_eq_left_iff, Bool.false_eq_true,imp_false,not_not,Model.Hit,Model.marks,
    mem_filter,mem_univ,true_and,mem_toList,mem_compl,List.mem_toFinset]
  push Not
  apply exists_congr
  intro i
  have hit : M.c i (M.f i x) k = literals (fun z ↦ P.word z i.val) x k :=
    congrFun (letters_eq hx (f:=fun z ↦ P.word z i.val) (r:=P.order.rank i)
      (fun z hz ↦ P.fit z hz _ i.isLt)
      (fun _ ha _ hb ↦ P.label_eq univ P.nonempty (Subset.refl _) i ha hb)) k
  simp [hit,literals,apply_ite,and_comm]

end

section
variable (P : Partition G L T p) (R : Finset (Fin p))

/-- Number of positions fixed by a joint rank. -/
def width (v : ℕ) :=
  let M := P.model univ P.nonempty (Subset.refl _)
  (univ.filter fun k ↦ (M.stamp (Rᶜ).toList v k).isSome).card

/-- The width of a realized rank counts each tested position just once. -/
theorem width_eq {x : W N} (hx : x ∈ P.domain) :
    width P R (bundle P R x) = (sites P R x).card :=
  congrArg Finset.card (sites_eq P R hx)

/-- Ordered certificates charge a union of supports only once. -/
theorem bundle_mass (sub : B ⊆ P.domain) :
    ∑ v ∈ B.image (bundle P R),
      √(((B.filter fun x ↦ bundle P R x = v).card : ℝ) / 2^N) *
        literalWeight ^ width P R v ≤ 1 := by
  let M := P.model univ P.nonempty (Subset.refl _)
  have ord := M.ordered (Rᶜ).toList (X:=B) sub univ (by simp)
  have cost := Ordered.kraft (a:=1/2) (fair N) (by norm_num) (by norm_num)
    (B.image (bundle P R)) ord
  simp only [term,uniform_volume,uniform_charge,← Real.sqrt_eq_rpow] at cost
  exact cost

/-- Shared positions can only reduce the price compared with slot capacities. -/
theorem sites_bound {x : W N} (hx : x ∈ P.domain) :
    (sites P R x).card ≤ R.card * ((T+p-1)/p) := by
  refine (card_biUnion_le).trans ?_
  rw [← smul_eq_mul,← sum_const]
  refine sum_le_sum fun i _ ↦ ?_
  obtain ⟨a,ha,le⟩ := (slot_spec (P.valid x hx) i.val (by rw [P.length]; exact i.isLt)).2
  exact (List.toFinset_card_le _).trans ((show (support (P.word x i)).length =
    (P.word x i).length by simp [support]).trans_le (le.trans (P.limit _ ha)))

end

section
variable {U : Type} [Fintype U] [Inhabited U] (F : ℕ → Fin 3 → Pair N t U)

/-- Use one fixed word in every omitted slot. -/
def restore (R : Finset (Fin p)) (w : ℕ → Word (Fin N)) (k : ℕ) (i : Fin 3) :=
  if k ∈ R.image Fin.val then
    lists fun _ z ↦ if Fits (decode z) (w k) then {default} else ∅
  else F k i

/-- A positive score for any pair of observers certifies passage between the endpoints. -/
theorem restore_certified {q : Q} {l : List ℕ} {ts : List Q} {y : W N}
    {w : ℕ → Word (Fin N)} (R : Finset (Fin p))
    (hy : G.reads y w q l ts) (cert : certified F G q l ts) :
    certified (restore F R w) G q l ts := by
  induction l generalizing q ts with
  | nil => simpa [certified,reads] using hy
  | cons a l ih =>
    cases ts with
    | nil => exact False.elim hy
    | cons z ts =>
      rw [certified] at cert ⊢
      rw [reads] at hy
      refine ⟨?_,ih hy.2.2 cert.2⟩
      by_cases e : l.length ∈ R.image Fin.val
      · simp only [restore,e,↓reduceIte]
        intro x d i r left right
        have get (k : Fin 3) (h : r ∈
            (if Fits (decode (missing k x d)) (w l.length) then {default} else ∅ : Finset U)) :
            Fits (observations x d k) (w l.length) := by
          rw [decode_missing] at h
          split at h
          · assumption
          · simp at h
        have a := get _ (listed left)
        have b := get _ (listed right)
        refine ⟨w l.length,hy.1,?_⟩
        intro u hu
        rcases separated_observations x d (leftIndex i) (rightIndex i)
          ((show ∀ i, leftIndex i ≠ rightIndex i by decide) i) u.1 with ht|ht
        · exact ht.trans (a u hu)
        · exact ht.trans (b u hu)
      simpa only [restore,e,↓reduceIte] using cert.1

end

section
variable {U : Type} [Fintype U] [Inhabited U] (F : ℕ → Fin 3 → Pair N t U)

variable (P : Partition G L T p) (R : Finset (Fin p))
variable (c : ℕ → Fin 3)

/-- On the designated cell each slot assigned its fixed word scores one on its chosen pair. -/
theorem restore_score {x y : W N} (hx : x ∈ P.domain) (hy : y ∈ P.domain)
    (eq : bundle P R x = bundle P R y) (ok : eligible P P.word c m x (x,x,x))
    {d : Directions N t} (hd : d ∈ freeStrings P c t x) (a : Fin p → Fin 3) (k : Fin p) :
    let i := if k ∈ R then c k else a k
    overlap (restore F R (P.word y) k i) i x d =
      if k ∈ R then 1 else overlap (F k (a k)) (a k) x d := by
  intro i
  have mem : (k:ℕ) ∈ R.image Fin.val ↔ k ∈ R := by simp [Fin.val_inj]
  by_cases e : k ∈ R
  · have both (v : Fin 3) (hv : v ≠ c k) : Fits (observations x d v) (P.word y k) := by
      rw [← (bundle_eq P R hx hy).mp eq k e]
      exact survives P c ok hd k.isLt hv
    have l := both _ ((show ∀ z, leftIndex z ≠ z by decide) (c k))
    have r := both _ ((show ∀ z, rightIndex z ≠ z by decide) (c k))
    simp only [restore,mem,e,i,↓reduceIte,overlap_lists,decode_missing,l,r]
    simp [fraction]
  simp only [restore,mem,e,i,↓reduceIte]

/-- Scores in the retained slots, with the pair selected after the three shifts. -/
def partialScore (u : ℝ) (x : W N) (d : Directions N t) :=
  ∃ a : Fin p → Fin 3, exp (-u) ≤ ∏ k : Fin p,
    if k ∈ R then 1 else overlap (F k (a k)) (a k) x d

/-- A lower bound on the retained product survives completion within the same cell. -/
theorem restore_event {x y : W N} (hx : x ∈ P.domain) (hy : y ∈ P.domain)
    (eq : bundle P R x = bundle P R y) (ok : eligible P P.word c m x (x,x,x))
    {d : Directions N t} (hd : d ∈ freeStrings P c t x) {u : ℝ}
    (e : partialScore F R u x d) : affordable (restore F R (P.word y)) p u x d := by
  obtain ⟨a,ha⟩ := e
  exact ⟨fun k ↦ if k ∈ R then c k else a k,
    ha.trans_eq (prod_congr rfl fun k _ ↦ (restore_score F P R c hx hy eq ok hd a k).symm)⟩

end

section
variable (A : W N → Finset (Directions N t))

/-- Union bound for samples drawn from input-dependent sets. -/
theorem conditional_union {I : Type} (I₀ : Finset I)
    {E : W N → Directions N t → Prop} {H : I → W N → Directions N t → Prop}
    (incl : ∀ x ∈ B, ∀ d ∈ A x, E x d → ∃ i ∈ I₀, H i x d) :
    conditional B A E ≤ ∑ i ∈ I₀, conditional B A (H i) := by
  unfold conditional
  rw [← sum_div,sum_comm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun x hx ↦ ?_
  rw [← sum_div,sum_comm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun d hd ↦ ?_
  have pos (i : I) (_ : i ∈ I₀) : (0:ℝ) ≤ if H i x d then 1 else 0 := by split <;> norm_num
  split
  · rename_i e
    obtain ⟨i,hi,b⟩ := incl x hx d hd e
    exact (ite_eq_left b).symm.trans_le (single_le_sum pos hi)
  exact sum_nonneg pos

/-- A probability bound remains valid after imposing another event. -/
theorem conditional_le {E H : W N → Directions N t → Prop}
    (incl : ∀ x ∈ B, ∀ d ∈ A x, E x d → H x d) :
    conditional B A E ≤ conditional B A H := by
  unfold conditional
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun x hx ↦ div_le_div_of_nonneg_right ?_ (by positivity)
  refine sum_le_sum fun d hd ↦ ?_
  split
  · next e => rw [ite_eq_left (incl x hx d hd e)]
  split <;> norm_num

/-- A second bound from the mass of the cell of starting inputs. -/
theorem cell_probability (e : W N → Prop) [DecidablePred e]
    {E : W N → Directions N t → Prop}
    (incl : ∀ x ∈ B, ∀ d ∈ A x, E x d → e x) :
    conditional B A E ≤ ((B.filter e).card:ℝ) / B.card := by
  unfold conditional
  apply div_le_div_of_nonneg_right _ (by positivity)
  have eq : ((B.filter e).card : ℝ) = ∑ x ∈ B, if e x then (1:ℝ) else 0 := by
    rw [← sum_filter];simp
  rw [eq]
  refine sum_le_sum fun x hx ↦ ?_
  by_cases h : e x
  · rw [ite_eq_left h]
    refine div_le_one_of_le₀ ?_ (by positivity)
    calc
      _ ≤ ∑ _ ∈ A x, (1:ℝ) := sum_le_sum fun _ _ ↦ by split <;> norm_num
      _ = _ := by simp
  rw [ite_eq_right h,sum_eq_zero (fun d hd ↦ ite_eq_right (fun v ↦ h (incl x hx d hd v))),zero_div]

end

section

/-- Compare the bound from a single certificate with the entire mass of its cell. -/
theorem cell_estimate {a b l : ℕ} {y u J : ℝ}
    (sm : y ≤ (a:ℝ) / b)
    (sc : y ≤ (3:ℝ)^p * exp ((u + 2*l*log literalWeight) - J)) :
    y ≤ √((2:ℝ)^N / b * 3^p * exp (u-J)) *
      (√((a:ℝ) / 2^N) * literalWeight^l) := by
  have pos := literal_weight_pos
  rw [show u + 2*l*log literalWeight - J =
        u-J+((l:ℝ)*log literalWeight+(l:ℝ)*log literalWeight) by ring,
    exp_add,exp_add,exp_nat_mul,exp_log pos] at sc
  rcases le_or_gt y 0 with hy|hy
  · exact hy.trans (by positivity)
  rw [← sqrt_sq (pow_nonneg pos.le l),← sqrt_mul (by positivity),
    ← sqrt_mul (by positivity)]
  apply le_sqrt_of_sq_le
  refine (show y^2 = y*y by ring).trans_le
    ((mul_le_mul sm sc hy.le (by positivity)).trans_eq ?_)
  rw [div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv]
  have h : (2:ℝ)^N ≠ 0 := by positivity
  field_simp

end

section
variable {U : Type} [Fintype U] [Inhabited U] (F : ℕ → Fin 3 → Pair N t U)

variable (P : Partition G L T p) (R : Finset (Fin p))
variable (c : ℕ → Fin 3)

/-- A fixed set of slots may be omitted. Each distinct site costs
-2 log(√2 - 1) = 2 log(1 + √2). -/
def weightedEvent (u : ℝ) (x : W N) (d : Directions N t) :=
  partialScore F R (u + 2*(sites P R x).card*log literalWeight) x d

/-- Sum over the joint ranks of the omitted words. -/
theorem specified_omissions
    (cert : certified F G G.source P.lengths P.endpoints) (sub : B ⊆ P.domain)
    (mp : 0 < m) (ok : ∀ x ∈ B, eligible P P.word c m x (x,x,x))
    (hn : 5 ≤ N) (hd : D ≤ N) (ht : 0 < t) (hj : 8 ≤ j)
    (js : (t:ℝ) * exp j ≤ 2*D) (ne : B.Nonempty) (cap : deficit N B.card ≤ t)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D)) (u : ℝ) :
    conditional B (freeStrings P c t) (weightedEvent F P R u) ≤
      √((2:ℝ)^N / B.card * 3^p * exp (u-t*(j-201-14*log (((N/5:ℕ):ℝ)/m)))) := by
  let cell (v : ℕ) (x : W N) (d : Directions N t) :=
    bundle P R x = v ∧ weightedEvent F P R u x d
  let ranks := B.image (bundle P R)
  let C := √((2:ℝ)^N / B.card * 3^p * exp (u-t*(j-201-14*log (((N/5:ℕ):ℝ)/m))))
  have av : ∀ x ∈ B, ∀ d ∈ freeStrings P c t x,
      weightedEvent F P R u x d → ∃ v ∈ ranks, cell v x d :=
    fun x hx _ _ e ↦ ⟨_,mem_image_of_mem _ hx,rfl,e⟩
  refine (conditional_union _ ranks av).trans ?_
  have price := mul_le_mul_of_nonneg_left (bundle_mass P R sub) (show 0 ≤ C by positivity)
  rw [mul_one,mul_sum] at price
  refine le_trans (sum_le_sum ?_) price
  intro v hv
  unfold C
  refine cell_estimate ?_ ?_
  · exact cell_probability (E:=cell v) (B:=B) (freeStrings P c t) (fun x ↦ bundle P R x = v)
      (fun _ _ _ _ e ↦ e.1)
  obtain ⟨y,hy,ey⟩ := mem_image.mp hv
  let v' := u + 2*width P R v*log literalWeight
  have aff : ∀ x ∈ B, ∀ d ∈ freeStrings P c t x,
      cell v x d → affordable (restore F R (P.word y)) p v' x d := by
    intro x hx d h e
    apply restore_event F P R c (sub hx) (sub hy) (e.1.trans ey.symm) (ok x hx) h
    unfold v'
    rw [← e.1,width_eq P R (sub hx)]
    exact e.2
  have a := slot_bound _ P (restore_certified F R (P.valid y (sub hy)) cert)
    hn hd ht hj js ne cap err v'
  refine (conditional_le _ aff).trans
    ((sample _ _ hn mp (fun x hx ↦ sequences_card (ok x hx))).trans
      ((mul_le_mul_of_nonneg_left a (exp_pos _).le).trans_eq ?_))
  rw [mul_left_comm,← exp_add]
  congr 2
  unfold v'
  ring

end

section
variable {U : Type} [Fintype U] [Inhabited U] (F : ℕ → Fin 3 → Pair N t U)

variable (P : Partition G L T p) (R : Finset (Fin p))
variable (c : ℕ → Fin 3)

/-- Choose both the omissions and all remaining pairs after seeing the entire sample. -/
def omissions (u : ℝ) (x : W N) (d : Directions N t) :=
  ∃ R : Finset (Fin p), weightedEvent F P R u x d

/-- All subsets at once. No regularity of the slot lengths is needed. -/
theorem omission_bound
    (cert : certified F G G.source P.lengths P.endpoints) (sub : B ⊆ P.domain)
    (mp : 0 < m) (ok : ∀ x ∈ B, eligible P P.word c m x (x,x,x))
    (hn : 5 ≤ N) (hd : D ≤ N) (ht : 0 < t) (hj : 8 ≤ j)
    (js : (t:ℝ) * exp j ≤ 2*D) (ne : B.Nonempty) (cap : deficit N B.card ≤ t)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D)) (u : ℝ) :
    conditional B (freeStrings P c t) (omissions F P u) ≤
      2^p * √((2:ℝ)^N / B.card * 3^p * exp (u-t*(j-201-14*log (((N/5:ℕ):ℝ)/m)))) := by
  have av : ∀ x ∈ B, ∀ d ∈ freeStrings P c t x,
      omissions F P u x d → ∃ R ∈ (univ : Finset (Finset (Fin p))),
        weightedEvent F P R u x d := by
    rintro _ _ _ _ ⟨R,e⟩
    exact ⟨R,mem_univ _,e⟩
  refine (conditional_union (H:=fun R ↦ weightedEvent F P R u) _ univ av).trans ?_
  have bound := sum_le_sum (s:=univ) fun R _ ↦
    specified_omissions F P R c cert sub mp ok hn hd ht hj js ne cap err u
  rwa [sum_const,card_univ,Fintype.card_finset,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_pow,Nat.cast_ofNat] at bound

end

section
variable (P : Partition G L T p) (R : Finset (Fin p))

/-- Omit slots only if each omitted position is paid for. -/
def agreementEvent (u : ℝ) (x : W N) (d : Directions N t) :=
  ∃ (R : Finset (Fin p)) (a : Fin p → Fin 3),
    exp (-(u + 2*(sites P R x).card*log literalWeight)) ≤
      ∏ k : Fin p, if k ∈ R then 1 else agreement P k (a k) x d

/-- The list intersection event is the score event for uniform weights on words. -/
theorem agreement_event (u : ℝ) :
    agreementEvent (t:=t) P u = omissions (proposed P.domain P.word t) P u := by
  funext x d
  simp only [agreementEvent,omissions,weightedEvent,partialScore,agreement_eq]

/-- In these slots all three choices of a pair have small overlap. -/
def smallOverlap (v : ℝ) (x : W N) (d : Directions N t) :=
  univ.filter fun k : Fin p ↦ ∀ i, agreement P k i x d < exp (-v)

/-- There is one pair in each retained slot meeting the overlap threshold. -/
theorem retained_product (x : W N) (d : Directions N t) {v : ℝ} (hv : 0 ≤ v) :
    ∃ a : Fin p → Fin 3, exp (-(p*v)) ≤ ∏ k : Fin p,
      if k ∈ smallOverlap P v x d then 1 else agreement P k (a k) x d := by
  let R := smallOverlap P v x d
  have good (k : Fin p) : ∃ i, exp (-v) ≤ if k ∈ R then 1 else agreement P k i x d := by
    by_cases h : k ∈ R
    · exact ⟨0,by rw [ite_eq_left h]; exact exp_le_one_iff.mpr (by linarith)⟩
    simp only [ite_eq_right h]
    simp [R,smallOverlap] at h
    exact h
  choose a ha using good
  refine ⟨a,le_trans ?_ (prod_le_prod₀ (s:=univ) (fun _ _ ↦ (exp_pos _).le)
    (fun k _ ↦ ha k))⟩
  rw [prod_const,card_univ,Fintype.card_fin,← exp_nat_mul,mul_neg]

/-- A small union of tested sites implies the weighted agreement event. -/
theorem small_overlap_sites {x : W N} {d : Directions N t} {u v : ℝ} (hv : 0 ≤ v)
    (few : -2 * log literalWeight * (sites P (smallOverlap P v x d) x).card + p*v ≤ u) :
    agreementEvent P u x d := by
  obtain ⟨a,ha⟩ := retained_product P x d hv
  refine ⟨smallOverlap P v x d,a,le_trans ?_ ha⟩
  apply exp_le_exp.mpr
  linarith

end

section
variable {d : ℕ}

/-- Uniform control of deletion choices, for all tests with the same endpoints. -/
def agreementBounds (P : Partition G L T p) (m t : ℕ) (j : ℝ) :=
  ∃ (c : ℕ → Fin 3) (B : Finset (W N)), B ⊆ P.domain ∧ B.Nonempty ∧
    P.domain.card ≤ 4*B.card ∧ (∀ x ∈ B, eligible P P.word c m x (x,x,x)) ∧
    (∀ x ∈ B, ∀ a ∈ freeStrings P c t x, ∀ k < p,
      let A := catalogue P.domain P.word k
      key P.word k x ∈ A (observations x a (leftIndex (c k))) ∩
        A (observations x a (rightIndex (c k)))) ∧
    (∀ u, conditional B (freeStrings P c t) (substantial P u) ≤
      (3:ℝ)^p * exp (u-t*(j-201-14*log (((N/5:ℕ):ℝ)/m)))) ∧
    (∀ u, conditional B (freeStrings P c t) (agreementEvent P u) ≤
      2^p * √((2:ℝ)^N / B.card * 3^p * exp (u-t*(j-201-14*log (((N/5:ℕ):ℝ)/m))))) ∧
    ∀ (U : Type) [Fintype U] [Inhabited U] (F : ℕ → Fin 3 → Pair N t U),
      certified F G G.source P.lengths P.endpoints →
    ∀ u, conditional B (freeStrings P c t) (omissions F P u) ≤
      2^p * √((2:ℝ)^N / B.card * 3^p * exp (u-t*(j-201-14*log (((N/5:ℕ):ℝ)/m))))

/-- The free sets and starting class do not depend on the scores. -/
theorem class_intersections [Fintype Q] {j : ℝ} (hn : 5 ≤ N) (hd : D ≤ N)
    (ne : L.Nonempty) (ok : ∀ x ∈ L, quartic N x = b ∧ G.Short T x)
    (space : (Fintype.card Q:ℝ) ≤ (2:ℝ)^S)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D))
    (dp : 0 < d) (time : 128 * (T:ℝ) ≤ d * ((N/5:ℕ):ℝ))
    (big : exp (16*d) ≤ (p:ℝ)) (hj : 8 ≤ j) (room : p * exp j ≤ budgetRatio N D S L.card)
    (P : Partition G L T p) (size : L.card ≤ Fintype.card Q ^ p * P.domain.card) :
    ∃ m : ℕ, 0 < m ∧ log (((N/5:ℕ):ℝ)/m) ≤ 5*d ∧
       agreementBounds P m ⌈p * (S + deficit N L.card + 2)⌉₊ j := by
  obtain ⟨m,mp,small,c,B,sub,nb,bigB,okB,ht,js,cap⟩ :=
    record_selection hn hd ne ok space err dp time big hj room P size
  refine ⟨m,mp,small,c,B,sub,nb,bigB,okB,
    fun x hx _ ha _ hk ↦ common_word P c (sub hx) (okB x hx) ha hk,
    catalogues P c mp okB hn hd ht hj js nb cap err,?_,?_⟩
  · intro u
    rw [agreement_event]
    exact omission_bound _ P c (lists_certified P.nonempty P.valid)
      sub mp okB hn hd ht hj js nb cap err u
  · intro U _ _ F cert u
    exact omission_bound F P c cert sub mp okB hn hd ht hj js nb cap err u

/-- The graph application requires only the deadline, size and error bounds. -/
theorem graph_intersections [Fintype Q] {j : ℝ} (hn : 5 ≤ N) (hd : D ≤ N)
    (ne : L.Nonempty) (ok : ∀ x ∈ L, quartic N x = b ∧ G.Short T x)
    (space : (Fintype.card Q:ℝ) ≤ (2:ℝ)^S)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D))
    (dp : 0 < d) (time : 128 * (T:ℝ) ≤ d * ((N/5:ℕ):ℝ))
    (big : exp (16*d) ≤ (p:ℝ)) (hj : 8 ≤ j) (room : p * exp j ≤ budgetRatio N D S L.card) :
    ∃ P : Partition G L T p, L.card ≤ Fintype.card Q ^ p * P.domain.card ∧
    ∃ m : ℕ, 0 < m ∧ log (((N/5:ℕ):ℝ)/m) ≤ 5*d ∧
       agreementBounds P m ⌈p * (S + deficit N L.card + 2)⌉₊ j := by
  have pp : 0 < p := by exact_mod_cast ((exp_pos _).trans_le big)
  obtain ⟨P,size⟩ := partition_size ne (fun x hx ↦ (ok x hx).2) pp
  exact ⟨P,size,class_intersections hn hd ne ok space err dp time big hj room P size⟩

end

/-! ## Completion on an entire fiber -/

section

/-- Words admitted by the slot, without any test on a particular input. -/
def language (G : Graph (Fin N) Q) : Q → List ℕ → List Q → ℕ → Word (Fin N) → Prop
  | _, [], _ => fun _ _ ↦ False
  | q, a::l, v::ts => fun k ↦ if k = l.length then G.Piece a q v else language G v l ts k
  | _, _::_, [] => fun _ _ ↦ False

/-- A word on a timely walk is admitted by its slot. -/
theorem in_language {x : W N} {w : ℕ → Word (Fin N)} {q : Q}
    {l : List ℕ} {ts : List Q} (h : G.reads x w q l ts) (k : ℕ) (hk : k < l.length) :
    language G q l ts k (w k) := by
  induction l generalizing q ts with
  | nil => simp at hk
  | cons a l ih =>
    cases ts with
    | nil => exact False.elim h
    | cons v ts =>
      rw [language]
      rw [reads] at h
      split
      · next e => rw [e]; exact h.1
      simp only [List.length_cons] at hk
      exact ih h.2.2 (by omega)

/-- All inputs with a timely passage between the two prescribed endpoints. -/
def passage (P : Partition G L T p) (k : ℕ) (y : W N) :=
  ∃ w, language G G.source P.lengths P.endpoints k w ∧ Fits y w

end

section

/-- The sites that may be hidden from one of the two observers. -/
def otherPools (i : Fin 3) : Finset (Fin N) :=
  univ.filter fun v ↦ ∃ j : Fin 3, j ≠ i ∧ ∃ a, threePools N j a = v

/-- Changes made by the three strings, after cancelling repetitions. -/
def displaced (x : W N) (d : Directions N t) :=
  univ.filter fun v ↦ ∃ j : Fin 3, observations x d j v ≠ x v

/-- A change at an observer is in each pair of pools containing that observer. -/
theorem changed_site {x : W N} {d : Directions N t} {v : Fin N} {i j : Fin 3}
    (diff : observations x d j v ≠ x v) (ne : j ≠ i) :
    v ∈ otherPools (N:=N) i := by
  obtain ⟨_,a,eq⟩ := observed_move x d j
  refine mem_filter.mpr ⟨mem_univ _,j,ne,?_⟩
  by_contra! h
  exact diff (eq.symm ▸ unchanged_off_pool _ _ a v h)

/-- A displacement belongs to just one pool. -/
theorem unique_shift {x : W N} {d : Directions N t} {v : Fin N} {i : Fin 3}
    (diff : observations x d i v ≠ x v) : v ∉ otherPools (N:=N) i := by
  intro h
  obtain ⟨j,ne,a,ha⟩ := (mem_filter.mp h).2
  obtain ⟨_,b,eq⟩ := observed_move x d i
  rw [eq] at diff
  exact diff (unchanged_off_pool _ _ b v
    (fun u hu ↦ (table N).pools.apart j i ne a u (ha.trans hu.symm)))

/-- A shifted coordinate is among the addresses in the string. -/
theorem visited {r : ℕ} (w : Fin (N/5) ↪ Fin N) (d : Fin r → Fin (N/5))
    {x : W N} {v : Fin N} (change : move w d x v ≠ x v) : ∃ a, w (d a) = v := by
  induction r generalizing x with
  | zero => exact False.elim (change rfl)
  | succ r ih =>
    by_cases h : w (d 0) = v
    · exact ⟨0,h⟩
    have sm : Cube.flip (w (d 0)) x v = x v := by simp [Cube.flip,Ne.symm h]
    have small : move w (Fin.tail d) (Cube.flip (w (d 0)) x) v ≠ Cube.flip (w (d 0)) x v := by
      rw [sm]; exact change
    obtain ⟨a,ha⟩ := ih _ small
    exact ⟨a.succ,ha⟩

/-- The cost of including every displacement in a common random mask. -/
theorem displaced_card (x : W N) (d : Directions N t) :
    (displaced x d).card ≤ 14*t := by
  let L (j : Fin 3) {r : ℕ} (u : Fin r → Fin (N/5)) := univ.image (fun k ↦ threePools N j (u k))
  have small (j : Fin 3) {r : ℕ} (u : Fin r → Fin (N/5)) : (L j u).card ≤ r :=
    card_image_le.trans (by simp)
  have sub : displaced x d ⊆ L 0 d.1 ∪ (L 1 d.2.1 ∪ L 2 d.2.2) := by
    intro v hv
    obtain ⟨i,hi⟩ := (mem_filter.mp hv).2
    simp only [L,mem_union,mem_image,mem_univ,true_and]
    fin_cases i
    · exact Or.inl (visited (threePools N 0) d.1 (x:=x) hi)
    · exact Or.inr (Or.inl (visited (threePools N 1) d.2.1 (x:=x) hi))
    · exact Or.inr (Or.inr (visited (threePools N 2) d.2.2 (x:=x) hi))
  refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
  have a := small 0 d.1
  have b := small 1 d.2.1
  have c := small 2 d.2.2
  have e := card_union_le (L 1 d.2.1) (L 2 d.2.2)
  omega

end

section

/-- Expose exactly the coordinates outside a finite set. -/
def exterior (A : Finset (Fin N)) (x : W N) : W N := fun v ↦ if v ∈ A then false else x v

/-- Two strings have the same exterior exactly when they agree off the mask. -/
theorem exterior_eq (A : Finset (Fin N)) (x y : W N) :
    exterior A x = exterior A y ↔ ∀ v ∉ A, x v = y v := by
  constructor
  · intro e v h
    simpa [exterior,h] using congrFun e v
  intro e
  funext v
  by_cases h : v ∈ A
  · simp [exterior,h]
  simp [exterior,h,e v h]

/-- Reachability throughout the fiber over the exposed bits. -/
def complete (S : W N → Prop) (A : Finset (Fin N)) (x : W N) :=
  ∀ y, exterior A y = exterior A x → S y

/-- Fixing more coordinates preserves passage throughout the fiber. -/
theorem complete_mono {S : W N → Prop} {A C : Finset (Fin N)} {x : W N}
    (sub : A ⊆ C) (h : complete S C x) : complete S A x := by
  intro y e
  exact h y ((exterior_eq _ _ _).mpr fun v nv ↦
    (exterior_eq _ _ _).mp e _ (fun hv ↦ nv (sub hv)))

variable (S : W N → Prop) (A : Finset (Fin N))

/-- Give a single name to the entire fiber, whatever path witnesses each of its points. -/
def acceptedFiber (y : W N) : Finset (W N) :=
  if complete S A y then {exterior A y} else ∅

/-- The two tests compare the names of their fibers. -/
def fiberTest (t : ℕ) : Pair N t (W N) := lists fun _ z ↦ acceptedFiber S A (decode z)

/-- If both observers give the same name, then the center completes it. -/
theorem fiber_sound {x : W N} {d : Directions N t} {i : Fin 3} {r : W N}
    (left : 0 < (fiberTest S A t).value (leftIndex i) (missing (leftIndex i) x d) r)
    (right : 0 < (fiberTest S A t).value (rightIndex i) (missing (rightIndex i) x d) r) :
    S x := by
  have get (j : Fin 3) (h : 0 < (fiberTest S A t).value j (missing j x d) r) :
      complete S A (observations x d j) ∧ r = exterior A (observations x d j) := by
    have y : r ∈ acceptedFiber S A (decode (missing j x d)) := listed h
    rw [decode_missing,acceptedFiber] at y
    split at y
    · exact ⟨by assumption,mem_singleton.mp y⟩
    simp at y
  obtain ⟨all,al⟩ := get _ left
  have e := al.symm.trans (get _ right).2
  refine all x ((exterior_eq _ _ _).mpr fun v nv ↦ ?_)
  rcases separated_observations x d (leftIndex i) (rightIndex i)
    ((show ∀ j, leftIndex j ≠ rightIndex j by decide) i) v with h|h
  · exact h
  exact h.trans ((exterior_eq _ _ _).mp e v nv).symm

/-- On a common accepting fiber the two singleton lists score one. -/
theorem fiber_score {x : W N} {d : Directions N t} {i : Fin 3}
    (on : complete S A x)
    (matchOn : ∀ j ≠ i, exterior A (observations x d j) = exterior A x) :
    overlap (fiberTest S A t) i x d = 1 := by
  have same (j : Fin 3) (ne : j ≠ i) : acceptedFiber S A (observations x d j) = {exterior A x} := by
    have e := matchOn j ne
    have ok : complete S A (observations x d j) := fun y hy ↦ on y (hy.trans e)
    rw [acceptedFiber,ite_eq_left ok,e]
  rw [fiberTest,overlap_lists,decode_missing,decode_missing,
    same _ ((show ∀ i, leftIndex i ≠ i by decide) i),
    same _ ((show ∀ i, rightIndex i ≠ i by decide) i)]
  simp [fraction]

end

section

variable (F : ℕ → Fin 3 → Pair N t (W N))

variable (U : Finset (Fin N)) (R : Finset (Fin p))

/-- In the omitted slots use only the fiber on the two pools at issue. -/
def replaceByFiber (H : ℕ → W N → Prop) (k : ℕ) (i : Fin 3) :=
  if k ∈ R.image Fin.val then fiberTest (H k) (U ∩ otherPools i) t else F k i

/-- The tests always certify passage, including outside the sampled set. -/
theorem fiber_certified {q : Q} {l : List ℕ} {ts : List Q}
    {H : ℕ → W N → Prop}
    (ok : ∀ k < l.length, ∀ x, H k x → ∃ w, language G q l ts k w ∧ Fits x w)
    (cert : certified F G q l ts) : certified (replaceByFiber F U R H) G q l ts := by
  induction l generalizing q ts with
  | nil => simpa [certified] using cert
  | cons a l ih =>
    cases ts with
    | nil => exact False.elim cert
    | cons v ts =>
      rw [certified] at cert ⊢
      refine ⟨?_,ih ?_ cert.2⟩
      · by_cases e : l.length ∈ R.image Fin.val
        · simp only [replaceByFiber,e,↓reduceIte]
          intro x d i r left right
          have on := fiber_sound (H l.length) (U ∩ otherPools i) (i:=i) left right
          simpa [language] using ok l.length (by simp) x on
        simpa only [replaceByFiber,e,↓reduceIte] using cert.1
      intro k hk x hx
      simpa [language,hk.ne] using ok k (by simp;omega) x hx

variable (P : Partition G L T p)

/-- Every omitted slot works throughout its own two-pool fiber. -/
def fills (x : W N) :=
  ∀ k ∈ R, ∃ i, complete (passage P k) (U ∩ otherPools i) x

/-- When the mask hides all the changes, a filled slot admits a pair scoring one. -/
theorem filled_score {x : W N} {d : Directions N t} (sub : displaced x d ⊆ U)
    (ok : fills U R P x) (k : Fin p) (hk : k ∈ R) :
    ∃ i, overlap (replaceByFiber F U R (passage P) k i) i x d = 1 := by
  obtain ⟨i,hi⟩ := ok k hk
  refine ⟨i,?_⟩
  rw [replaceByFiber,ite_eq_left (mem_image_of_mem _ hk)]
  refine fiber_score _ _ hi fun j h ↦ (exterior_eq _ _ _).mpr fun v hv ↦ ?_
  by_contra ne
  exact hv (mem_inter.mpr ⟨sub (mem_filter.mpr ⟨mem_univ _,j,ne⟩),changed_site ne h⟩)

/-- A mask filling all omitted slots converts agreement on the remainder into a full test. -/
theorem filled_product {x : W N} {d : Directions N t} (sub : displaced x d ⊆ U)
    (ok : fills U R P x) (a : Fin p → Fin 3) :
    ∃ b : Fin p → Fin 3, (∏ k : Fin p, if k ∈ R then 1 else overlap (F k (a k)) (a k) x d) =
      ∏ k : Fin p, overlap (replaceByFiber F U R (passage P) k (b k)) (b k) x d := by
  have term (k : Fin p) : ∃ i, overlap (replaceByFiber F U R (passage P) k i) i x d =
      if k ∈ R then 1 else overlap (F k (a k)) (a k) x d := by
    by_cases hk : k ∈ R
    · rw [ite_eq_left hk]
      exact filled_score F U R P sub ok k hk
    have ne : k.val ∉ R.image Fin.val := by simp [Fin.val_inj,hk]
    exact ⟨a k,by simp only [replaceByFiber,ne,hk,↓reduceIte]⟩
  choose b hb using term
  exact ⟨b,prod_congr rfl fun k _ ↦ (hb k).symm⟩

end

section

variable (F : ℕ → Fin 3 → Pair N t (W N))

/-- Sum of the products over the three choices in each slot. -/
def aggregate (p : ℕ) (x : W N) (d : Directions N t) :=
  ∑ a : Fin p → Fin 3, ∏ k : Fin p, overlap (F k (a k)) (a k) x d

/-- Two nonnegative vectors have nonnegative inner product. -/
theorem value_nonneg (P : Pair N t (W N)) (i : Fin 3) (x : W N) (d : Directions N t) :
    0 ≤ overlap P i x d :=
  sum_nonneg fun r _ ↦ mul_nonneg (P.positive _ _ r) (P.positive _ _ r)

/-- Additional choices of pairs can only increase the sum of products. -/
theorem aggregate_nonneg (p : ℕ) (x : W N) (d : Directions N t) : 0 ≤ aggregate F p x d :=
  sum_nonneg fun _ _ ↦ prod_nonneg fun _ _ ↦ value_nonneg _ _ _ _

/-- Sum the contraction estimate over the three choices in each slot. -/
theorem aggregate_bound (P : Partition G L T p)
    (cert : certified F G G.source P.lengths P.endpoints)
    (hn : 5 ≤ N) (hd : D ≤ N) (ht : 0 < t) (hj : 8 ≤ j)
    (js : (t:ℝ) * exp j ≤ 2*D) (ne : B.Nonempty) (cap : deficit N B.card ≤ t)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D)) :
    (∑ x ∈ B, avg (aggregate F p x)) ≤ (3:ℝ)^p * (B.card * exp (-(t:ℝ) * (j-201))) := by
  have ok (a : Fin p → Fin 3) (x : W N) (d : Directions N t)
      (obs : ∀ k : Fin p, 0 < score (test F k (a k)) x d) : G.Short T x := by
    have h (k : ℕ) (hk : k < P.lengths.length) : ∃ i, 0 < overlap (F k i) i x d := by
      let l : Fin p := ⟨k,hk.trans_eq P.length⟩
      have a' := obs l
      change 0 < contract (localMatrix (F k (a l)) (a l)) x d at a'
      rw [as_test] at a'
      exact ⟨a l,a'⟩
    rw [← P.budget]
    exact slots_walk F cert x d h
  have upper := sum_le_sum (s:=univ) fun (a : Fin p → Fin 3) _ ↦ assignment_bound
    (fun k ↦ test F k (a k)) (ok a) hn hd ht hj js ne cap err
  have eq (k : Fin p) (i : Fin 3) (x : W N) (d : Directions N t) :
      score (test F k i) x d = overlap (F k i) i x d := as_test _ _ _ _
  simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_pow,Nat.cast_ofNat,eq] at upper
  refine le_trans (le_of_eq ?_) upper
  rw [sum_comm (s:=univ) (t:=B)]
  refine sum_congr rfl fun x _ ↦ ?_
  unfold aggregate
  simp_rw [avg_eq,← sum_div]
  rw [sum_comm]

end

section

variable (F : ℕ → Fin 3 → Pair N t (W N))
variable {ι : Type} [Fintype ι] (μ : ι → ℝ) (mask : ι → Finset (Fin N))
variable (P : Partition G L T p) (R : Finset (Fin p))

/-- The mass of masks that hide all the changes and fill every omitted slot. -/
def fillMass (x : W N) (d : Directions N t) :=
  ∑ z, if displaced x d ⊆ mask z ∧ fills (mask z) R P x then μ z else 0

/-- A single draw of the mask is shared among all omitted slots. -/
def fiberEvent (u : ℝ) (x : W N) (d : Directions N t) :=
  ∃ a : Fin p → Fin 3, exp (-u) ≤ fillMass μ mask P R x d *
    ∏ k : Fin p, if k ∈ R then 1 else overlap (F k (a k)) (a k) x d

/-- Averaging over masks pays once for the chance of completing every missing slot. -/
theorem fill_product (pos : ∀ z, 0 ≤ μ z)
    (u : ℝ) (x : W N) (d : Directions N t) :
    exp (-u) * (if fiberEvent F μ mask P R u x d then 1 else 0) ≤
      ∑ z, μ z * aggregate (replaceByFiber F (mask z) R (passage P)) p x d := by
  split
  · next h =>
    obtain ⟨a,ha⟩ := h
    rw [mul_one]
    refine ha.trans ?_
    rw [fillMass,sum_mul]
    refine sum_le_sum fun z _ ↦ ?_
    split
    · next ok =>
      obtain ⟨b,hb⟩ := filled_product F (mask z) R P ok.1 ok.2 a
      rw [hb]
      refine mul_le_mul_of_nonneg_left ?_ (pos z)
      exact single_le_sum (f:=fun b : Fin p → Fin 3 ↦
        ∏ k : Fin p, overlap (replaceByFiber F (mask z) R (passage P) k (b k)) (b k) x d)
        (fun _ _ ↦ prod_nonneg fun _ _ ↦ value_nonneg _ _ _ _) (mem_univ b)
    rw [zero_mul]
    exact mul_nonneg (pos z) (aggregate_nonneg _ _ _ _)
  rw [mul_zero]
  exact sum_nonneg fun z _ ↦ mul_nonneg (pos z) (aggregate_nonneg _ _ _ _)

end

section

variable (F : ℕ → Fin 3 → Pair N t (W N))
variable {ι : Type} [Fintype ι] (μ : ι → ℝ) (mask : ι → Finset (Fin N))
variable (P : Partition G L T p) (R : Finset (Fin p))

/-- For a fixed set of slots, average the sum over all choices of pairs over masks. -/
theorem mask_bound (pos : ∀ z, 0 ≤ μ z) (mass : ∑ z, μ z = 1)
    (cert : certified F G G.source P.lengths P.endpoints)
    (hn : 5 ≤ N) (hd : D ≤ N) (ht : 0 < t) (hj : 8 ≤ j)
    (js : (t:ℝ) * exp j ≤ 2*D) (ne : B.Nonempty) (cap : deficit N B.card ≤ t)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D)) (u : ℝ) :
    probability B (fiberEvent F μ mask P R u) ≤ (3:ℝ)^p * exp (u-t*(j-201)) := by
  let H (z : ι) := replaceByFiber F (mask z) R (passage P)
  have upper (z : ι) :
      (∑ x ∈ B, avg (aggregate (H z) p x)) ≤ (3:ℝ)^p * (B.card * exp (-(t:ℝ)*(j-201))) :=
    aggregate_bound (H z) P (fiber_certified _ _ _ (fun _ _ _ h ↦ h) cert) hn hd ht hj js ne cap err
  have one (x : W N) :
      exp (-u) * (avg fun d ↦ if fiberEvent F μ mask P R u x d then 1 else 0) ≤
        ∑ z, μ z * avg (aggregate (H z) p x) := by
    rw [← avg_mul]
    refine (avg_mono (fill_product F μ mask P R pos u x)).trans_eq ?_
    simp_rw [← avg_mul,avg_eq,← sum_div]
    rw [sum_comm]
  have all := sum_le_sum (s:=B) fun x _ ↦ one x
  rw [← mul_sum,sum_comm] at all
  have a := sum_le_sum (s:=univ) fun z _ ↦ mul_le_mul_of_nonneg_left (upper z) (pos z)
  simp_rw [← mul_sum] at all
  rw [← sum_mul,mass,one_mul] at a
  have bpos : (0:ℝ) < B.card := by exact_mod_cast ne.card_pos
  rw [probability,div_le_iff₀ bpos]
  apply (mul_le_mul_iff_right₀ (exp_pos (-u))).mp
  refine (all.trans a).trans_eq ?_
  rw [show -(t:ℝ)*(j-201) = -u + (u-t*(j-201)) by ring,exp_add]
  ring

end

section

variable (F : ℕ → Fin 3 → Pair N t (W N))
variable {ι : Type} [Fintype ι] (μ : ι → ℝ) (mask : ι → Finset (Fin N))

variable (P : Partition G L T p) (c : ℕ → Fin 3)

/-- Both the set of omissions and all pairs may use the full sample. -/
def weightedAgreement (u : ℝ) (x : W N) (d : Directions N t) :=
  ∃ R : Finset (Fin p), fiberEvent F μ mask P R u x d

/-- One price for all omissions under the actual distribution of strings. -/
theorem mask_estimate (pos : ∀ z, 0 ≤ μ z) (mass : ∑ z, μ z = 1)
    (mp : 0 < m) (ok : ∀ x ∈ B, eligible P P.word c m x (x,x,x))
    (cert : certified F G G.source P.lengths P.endpoints)
    (hn : 5 ≤ N) (hd : D ≤ N) (ht : 0 < t) (hj : 8 ≤ j)
    (js : (t:ℝ) * exp j ≤ 2*D) (ne : B.Nonempty) (cap : deficit N B.card ≤ t)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D)) (u : ℝ) :
    conditional B (freeStrings P c t) (weightedAgreement F μ mask P u) ≤
    6^p * exp (u-t*(j-201-14*log (((N/5:ℕ):ℝ)/m))) := by
  let E (R : Finset (Fin p)) := fiberEvent F μ mask P R u
  refine (conditional_union (H:=E) _ univ ?_).trans ?_
  · rintro x hx d hd ⟨R,hR⟩
    exact ⟨R,mem_univ _,hR⟩
  have fixed (R : Finset (Fin p)) :
      conditional B (freeStrings P c t) (E R) ≤
      (3:ℝ)^p * exp (u-t*(j-201-14*log (((N/5:ℕ):ℝ)/m))) := by
    refine (sample _ _ hn mp (fun x hx ↦ sequences_card (ok x hx))).trans ?_
    refine (mul_le_mul_of_nonneg_left
      (mask_bound F μ mask P R pos mass cert hn hd ht hj js ne cap err u)
        (exp_pos _).le).trans_eq ?_
    rw [mul_left_comm,← exp_add];congr 2; ring
  refine (sum_le_sum fun R _ ↦ fixed R).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_finset,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,
    Nat.cast_ofNat,← mul_assoc,← mul_pow]
  norm_num

/-- The product of normalized intersection sizes is discounted by the probability of
filling the omitted slots. -/
def conditionalAgreement (u : ℝ) (x : W N) (d : Directions N t) :=
  ∃ (R : Finset (Fin p)) (a : Fin p → Fin 3), exp (-u) ≤ fillMass μ mask P R x d *
    ∏ k : Fin p, if k ∈ R then 1 else agreement P k (a k) x d

/-- With normalized lists the score in every retained slot is its relative overlap. -/
theorem conditional_agreement_eq (u : ℝ) :
    conditionalAgreement (t:=t) μ mask P u =
      weightedAgreement (proposed P.domain P.word t) μ mask P u := by
  funext x d
  simp only [conditionalAgreement,weightedAgreement,fiberEvent,agreement_eq]

end

section

variable (q : Fin N → ℝ)

/-- A mask may use a different bias at every position. -/
def selected (z : Fin N → Bool) := univ.filter fun v ↦ z v = true

/-- Mass of a single mask under independent inclusion at each coordinate. -/
def coinWeight (z : Fin N → Bool) := ∏ v, if z v then q v else 1 - q v

/-- Valid inclusion probabilities give nonnegative mass to every mask. -/
theorem coin_weight_nonneg (pos : ∀ v, 0 ≤ q v) (le : ∀ v, q v ≤ 1) (z : Fin N → Bool) :
    0 ≤ coinWeight q z := by
  refine prod_nonneg fun v _ ↦ ?_
  split
  · exact pos v
  exact sub_nonneg.mpr (le v)

/-- The product of the two-point laws has total mass one. -/
theorem coin_weight_sum : ∑ z, coinWeight q z = 1 := by
  let f (v : Fin N) (b : Bool) := if b then q v else 1 - q v
  change (∑ z : Fin N → Bool, ∏ v, f v (z v)) = 1
  rw [← Fintype.prod_sum f]
  exact prod_eq_one fun v _ ↦ by simp [f]

/-- The probability of hiding the changes and exposing the certifying bits. -/
theorem select_avoid (A V : Finset (Fin N)) (apart : Disjoint A V) :
    (∑ z : Fin N → Bool, if A ⊆ selected z ∧ Disjoint (selected z) V then coinWeight q z else 0) =
    (∏ v ∈ A, q v) * ∏ v ∈ V, (1-q v) := by
  let chooseBit (v : Fin N) (b : Bool) := (v ∈ A → b = true) ∧ (v ∈ V → b ≠ true)
  let f (v : Fin N) (b : Bool) := if chooseBit v b then (if b then q v else 1 - q v) else 0
  have sum_v (v : Fin N) : (∑ b, f v b) =
      (if v ∈ A then q v else 1) * (if v ∈ V then 1 - q v else 1) := by
    by_cases ha : v ∈ A
    · have hv := disjoint_left.mp apart ha
      simp [f,chooseBit,ha,hv]
    by_cases hv : v ∈ V <;> simp [f,chooseBit,ha,hv]
  have prod_z (z : Fin N → Bool) :
      (∏ v, f v (z v)) =
        if A ⊆ selected z ∧ Disjoint (selected z) V then coinWeight q z else 0 := by
    have same : (∀ v ∈ univ, chooseBit v (z v)) ↔ A ⊆ selected z ∧ Disjoint (selected z) V := by
      simp only [chooseBit,selected,mem_univ,true_implies,disjoint_left,subset_iff,
        mem_filter,true_and]
      grind
    unfold f
    rw [prod_ite_zero]
    split
    · rw [ite_eq_left (same.mp (by assumption))]; rfl
    · rw [ite_eq_right (mt same.mpr (by assumption))]
  simp_rw [← prod_z]
  rw [← Fintype.prod_sum f]
  simp_rw [sum_v]
  rw [prod_mul_distrib,← prod_filter,← prod_filter]
  simp

end

section

variable (P : Partition G L T p) (R : Finset (Fin p))

variable (V : Finset (Fin N)) (x : W N) (d : Directions N t)

/-- Fixing the sites in V leaves a full two-pool fiber for each omitted slot.
The pair of pools may vary. No changed site can be used for this purpose. -/
def certifies := Disjoint (displaced x d) V ∧ fills Vᶜ R P x

/-- A smaller mask through the same center also works. -/
theorem gives_fibers (h : certifies P R V x d)
    {U : Finset (Fin N)} (e : Disjoint U V) : fills U R P x := by
  intro k hk
  obtain ⟨i,hi⟩ := h.2 k hk
  refine ⟨i, complete_mono ?_ hi⟩
  intro v hv
  obtain ⟨u,a⟩ := mem_inter.mp hv
  exact mem_inter.mpr ⟨mem_compl.mpr (disjoint_left.mp e u),a⟩

/-- A single certificate gives one term of the exact mask price. -/
theorem certificate_price (q : Fin N → ℝ) (pos : ∀ v, 0 ≤ q v) (le : ∀ v, q v ≤ 1)
    (h : certifies P R V x d) :
    (∏ v ∈ displaced x d, q v) * (∏ v ∈ V, (1-q v)) ≤ fillMass (coinWeight q) selected P R x d := by
  rw [← select_avoid _ _ _ h.1]
  refine sum_le_sum fun z _ ↦ ?_
  split
  · next e =>
    rw [ite_eq_left (And.intro e.1 (gives_fibers P R V x d h e.2))]
  split
  · exact coin_weight_nonneg q pos le z
  exact le_rfl

/-- For a common bias only the certificate size and total string length are needed. -/
theorem uniform_price {q : ℝ} (pos : 0 ≤ q) (le : q ≤ 1) (h : certifies P R V x d) :
    q^(14*t) * (1-q)^V.card ≤ fillMass (coinWeight (fun _ ↦ q)) selected P R x d := by
  have l := certificate_price P R V x d (fun _ ↦ q) (fun _ ↦ pos) (fun _ ↦ le) h
  rw [prod_const,prod_const] at l
  exact le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one pos le (displaced_card x d)) (pow_nonneg (sub_nonneg.mpr le) _)) l

end

section

variable (P : Partition G L T p) (R : Finset (Fin p)) (c : ℕ → Fin 3)

/-- Count only tests in the two pools whose shifts avoid the selected word. -/
def visibleSites (x : W N) :=
  R.biUnion fun k ↦ (support (P.word x k)).toFinset ∩ otherPools (c k)

/-- The restriction to the visible pools can only reduce the number of sites. -/
theorem visible_subset (x : W N) : visibleSites P R c x ⊆ sites P R x := by
  intro v hv
  obtain ⟨k,hk,h⟩ := mem_biUnion.mp hv
  exact mem_biUnion.mpr ⟨k,hk,(mem_inter.mp h).1⟩

/-- Tests in the original orientation give a joint certificate, including repeated sites. -/
theorem visible_certificate {x : W N} {d : Directions N t}
    (hx : x ∈ P.domain) (ok : eligible P P.word c m x (x,x,x))
    (hd : d ∈ freeStrings P c t x) : certifies P R (visibleSites P R c x) x d := by
  constructor
  · refine disjoint_left.mpr ?_
    intro v hv used
    obtain ⟨i,diff⟩ := (mem_filter.mp hv).2
    obtain ⟨k,hk,mem⟩ := mem_biUnion.mp used
    obtain ⟨read,pool⟩ := mem_inter.mp mem
    have ne : i ≠ c k := by
      intro e
      exact unique_shift diff (e.symm ▸ pool)
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp read)
    exact diff ((survives P c ok hd k.isLt ne a ha).trans (P.fit x hx _ k.isLt a ha).symm)
  intro k hk
  refine ⟨c k,?_⟩
  intro y hy
  refine ⟨P.word x k, in_language (P.valid x hx) _ (k.isLt.trans_eq P.length.symm),?_⟩
  intro a ha
  refine ((exterior_eq _ _ _).mp hy a.1 ?_).trans (P.fit x hx _ k.isLt _ ha)
  intro h
  obtain ⟨left,right⟩ := mem_inter.mp h
  have read : a.1 ∈ (support (P.word x k)).toFinset :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,ha,rfl⟩)
  exact mem_compl.mp left (mem_biUnion.mpr ⟨k,hk,mem_inter.mpr ⟨read,right⟩⟩)

end

section

/-- At mask density exp(-l), exposing at most t exp(l) sites costs at most 2t nats. -/
theorem mask_price {l : ℝ} {a : ℕ} (large : 2 ≤ exp l) (small : a ≤ (t:ℝ)*exp l) :
    exp (-(t:ℝ)*(14*l+2)) ≤ exp (-l)^(14*t) * (1-exp (-l))^a := by
  have pos := exp_pos (-l)
  have le : exp (-l) ≤ 1/2 := by rw [exp_neg,← one_div];gcongr
  have hp : 0 < 1-exp (-l) := by linarith
  have lower : -2*exp (-l) ≤ log (1-exp (-l)) := by
    have h := log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [log_inv] at h
    have d : (1-exp (-l))⁻¹ ≤ 1+2*exp (-l) := by
      rw [inv_le_iff_one_le_mul₀ hp]
      nlinarith only [pos,le]
    linarith
  have mv : (a:ℝ) * exp (-l) ≤ t := by
    rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    exact small
  have eq : (1-exp (-l))^a = exp (a*log (1-exp (-l))) := by
    rw [exp_nat_mul,exp_log hp]
  rw [eq,← exp_nat_mul,← exp_add,exp_le_exp,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [mv,mul_le_mul_of_nonneg_left lower (Nat.cast_nonneg (α:=ℝ) a)]

variable (P : Partition G L T p)

/-- Omit any subfamily admitting a common set of at most t exp(l) tests. -/
def cheapCertificate (u l : ℝ) (x : W N) (d : Directions N t) :=
  ∃ (R : Finset (Fin p)) (V : Finset (Fin N)) (a : Fin p → Fin 3),
    certifies P R V x d ∧ (V.card : ℝ) ≤ t*exp l ∧
    exp (-u) ≤ ∏ k : Fin p, if k ∈ R then 1 else agreement P k (a k) x d

/-- The certificate budget gives an explicit lower bound on the mask discount. -/
theorem certificate_event {x : W N} {d : Directions N t} {u l : ℝ} (large : 2 ≤ exp l)
    (h : cheapCertificate P u l x d) :
    conditionalAgreement (coinWeight fun _ ↦ exp (-l)) selected P (u+t*(14*l+2)) x d := by
  obtain ⟨R,V,a,cert,cost,hit⟩ := h
  have le : exp (-l) ≤ 1 := by rw [exp_neg,inv_le_one₀ (exp_pos _)]; linarith
  refine ⟨R,a,?_⟩
  rw [show -(u+t*(14*l+2)) = -(t:ℝ)*(14*l+2)+ -u by ring,exp_add]
  have est := (mask_price large cost).trans (uniform_price P R V x d (exp_pos _).le le cert)
  exact mul_le_mul est hit (exp_pos _).le ((exp_pos _).le.trans est)

end

section

variable (P : Partition G L T p) (c : ℕ → Fin 3)

/-- Some set of at most b positions certifies all slots with small overlap. -/
def confined (v b : ℝ) (x : W N) (d : Directions N t) :=
  ∃ V : Finset (Fin N), certifies P (smallOverlap P v x d) V x d ∧ (V.card:ℝ) ≤ b

/-- The certifying set need not consist of positions tested by any one path. -/
theorem confined_event {x : W N} {d : Directions N t} {v l b : ℝ}
    (hv : 0 ≤ v) (hb : b ≤ t * exp l) (h : confined P v b x d) :
    cheapCertificate P (p*v) l x d := by
  obtain ⟨V,cert,size⟩ := h
  obtain ⟨a,ha⟩ := retained_product P x d hv
  exact ⟨_,V,a,cert,size.trans hb,ha⟩

/-- The visible positions in the selected words have small union. -/
def localized (v l : ℝ) (x : W N) (d : Directions N t) :=
  ((visibleSites P (smallOverlap P v x d) c x).card : ℝ) ≤ t*exp l

/-- The selected words supply one possible certificate. -/
theorem localized_certificate {x : W N} {d : Directions N t}
    (hx : x ∈ P.domain) (ok : eligible P P.word c m x (x,x,x))
    (hd : d ∈ freeStrings P c t x) {v l : ℝ} (e : localized P c v l x d) :
    confined P v (t * exp l) x d :=
  ⟨_,visible_certificate P _ c hx ok hd,e⟩

/-- The retained slots can be scored while masking all slots with small overlap. -/
theorem localized_event {x : W N} {d : Directions N t}
    (hx : x ∈ P.domain) (ok : eligible P P.word c m x (x,x,x))
    (hd : d ∈ freeStrings P c t x) {v l : ℝ} (hv : 0 ≤ v) (e : localized P c v l x d) :
    cheapCertificate P (p*v) l x d :=
  confined_event P hv le_rfl (localized_certificate P c hx ok hd e)

/-- The slot capacities turn a bound on the number of slots into one on their union. -/
theorem few_slots {x : W N} {d : Directions N t} {v l : ℝ} (hx : x ∈ P.domain)
    (h : ((smallOverlap P v x d).card:ℝ) * ((T+p-1)/p:ℕ) ≤ t*exp l) :
    localized P c v l x d := by
  unfold localized
  refine le_trans ?_ h
  exact_mod_cast (card_le_card (visible_subset P _ c x)).trans (sites_bound P _ hx)

end

section

variable (P : Partition G L T p) (c : ℕ → Fin 3)

/-- Cost of certifying all omitted slots with an adaptively chosen set of sites. -/
theorem certificate_bound (mp : 0 < m) (ok : ∀ x ∈ B, eligible P P.word c m x (x,x,x))
    (hn : 5 ≤ N) (hd : D ≤ N) (ht : 0 < t) (hj : 8 ≤ j)
    (js : (t:ℝ) * exp j ≤ 2*D) (ne : B.Nonempty) (cap : deficit N B.card ≤ t)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D))
    (u l : ℝ) (large : 2 ≤ exp l) :
    conditional B (freeStrings P c t) (cheapCertificate P u l) ≤
      6^p * exp (u+t*(14*l+2)-t*(j-201-14*log (((N/5:ℕ):ℝ)/m))) := by
  let q := fun _ : Fin N ↦ exp (-l)
  have le (v : Fin N) : q v ≤ 1 := by
    unfold q; rw [exp_neg,inv_le_one₀ (exp_pos _)]; linarith
  refine (conditional_le _ (fun x _ d _ ↦ certificate_event P (x:=x) (d:=d) large)).trans ?_
  rw [conditional_agreement_eq]
  exact mask_estimate _ _ _ P c (coin_weight_nonneg q (fun _ ↦ (exp_pos _).le) le)
    (coin_weight_sum q) mp ok (lists_certified P.nonempty P.valid) hn hd ht hj js ne cap err _

/-- The original words witness a lower bound on the union of visible positions. -/
theorem dispersion_bound (sub : B ⊆ P.domain) (mp : 0 < m)
    (ok : ∀ x ∈ B, eligible P P.word c m x (x,x,x))
    (hn : 5 ≤ N) (hd : D ≤ N) (ht : 0 < t) (hj : 8 ≤ j)
    (js : (t:ℝ) * exp j ≤ 2*D) (ne : B.Nonempty) (cap : deficit N B.card ≤ t)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D))
    (v l : ℝ) (hv : 0 ≤ v) (large : 2 ≤ exp l) :
    conditional B (freeStrings P c t) (localized P c v l) ≤
      6^p * exp (p*v+t*(14*l+2)-t*(j-201-14*log (((N/5:ℕ):ℝ)/m))) :=
  (conditional_le _ (fun x hx _ ha ↦ localized_event P c (sub hx) (ok x hx) ha hv)).trans
    (certificate_bound P c mp ok hn hd ht hj js ne cap err _ l large)

end

section

/-- With 14t draws, the mask at scale r/28 costs tr/2 for inclusion.
The threshold 56 absorbs the factor 6^p and the cost of avoiding the certificate. -/
theorem certificate_rate (P : Partition G L T p) (c : ℕ → Fin 3)
    (pt : p ≤ t) (mp : 0 < m)
    (ok : ∀ x ∈ B, eligible P P.word c m x (x,x,x))
    (hn : 5 ≤ N) (hd : D ≤ N) (ht : 0 < t) (hj : 8 ≤ j)
    (js : (t:ℝ) * exp j ≤ 2*D) (ne : B.Nonempty) (cap : deficit N B.card ≤ t)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D)) :
    let r := j-201-14*log (((N/5:ℕ):ℝ)/m)
    56 ≤ r → ∀ v a : ℝ, 0 ≤ v → p*v ≤ t*r/4 → a ≤ t*exp (r/28) →
      conditional B (freeStrings P c t) (confined P v a) ≤ exp (-t*r/8) := by
  intro r large v a hv hcost ha
  have high : 2 ≤ exp (r/28) := by linarith only [large,add_one_le_exp (r/28)]
  refine (conditional_le _ (fun x _ d _ ↦ confined_event P (x:=x) (d:=d) hv ha)).trans ?_
  refine (certificate_bound P c mp ok hn hd ht hj js ne cap err _ _ high).trans ?_
  have hp : (p:ℝ) ≤ t := by exact_mod_cast pt
  have fee : (6:ℝ)^p ≤ exp (5*t) := by
    have lower : 6 ≤ exp 5 := by linarith only [add_one_le_exp 5]
    exact (pow_le_pow_left₀ (by norm_num) lower p).trans
      (by rw [← exp_nat_mul,exp_le_exp]; linarith)
  refine (mul_le_mul_of_nonneg_right fee (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  change 5*t+(p*v+t*(14*(r/28)+2)-t*r) ≤ -(t:ℝ)*r/8
  linarith only [hcost,mul_le_mul_of_nonneg_left large (Nat.cast_nonneg (α:=ℝ) t)]

/-- In the nontrivial regime at least t exp(r/28) distinct positions are needed,
except with probability at most exp(-tr/8). -/
theorem dispersion_rate (P : Partition G L T p) (c : ℕ → Fin 3)
    (pp : 0 < p) (pt : p ≤ t) (sub : B ⊆ P.domain) (mp : 0 < m)
    (ok : ∀ x ∈ B, eligible P P.word c m x (x,x,x))
    (hn : 5 ≤ N) (hd : D ≤ N) (ht : 0 < t) (hj : 8 ≤ j)
    (js : (t:ℝ) * exp j ≤ 2*D) (ne : B.Nonempty) (cap : deficit N B.card ≤ t)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D)) :
    let r := j-201-14*log (((N/5:ℕ):ℝ)/m)
    56 ≤ r →
      conditional B (freeStrings P c t) (localized P c (t*r/(4*p)) (r/28)) ≤ exp (-t*r/8) := by
  intro r large
  have rp : 0 < r := by linarith
  have ppos : (0:ℝ) < p := by positivity
  have eq : (p:ℝ)*(t*r/(4*p)) = t*r/4 := by field_simp
  refine (conditional_le _
    (fun x hx _ ha ↦ localized_certificate P c (sub hx) (ok x hx) ha)).trans ?_
  exact certificate_rate P c pt mp ok hn hd ht hj js ne cap err large
    _ _ (by positivity) eq.le le_rfl

end

section

variable {d : ℕ}

/-- All mask laws use the same set of starting inputs and the same coloring. -/
def fiberBounds (P : Partition G L T p) (m t : ℕ) (j : ℝ) :=
  ∃ (c : ℕ → Fin 3) (B : Finset (W N)), B ⊆ P.domain ∧ B.Nonempty ∧
    P.domain.card ≤ 4*B.card ∧ (∀ x ∈ B, eligible P P.word c m x (x,x,x)) ∧
    (∀ x ∈ B, ∀ a ∈ freeStrings P c t x, ∀ k < p,
      let A := catalogue P.domain P.word k
      key P.word k x ∈ A (observations x a (leftIndex (c k))) ∩
        A (observations x a (rightIndex (c k)))) ∧
    (∀ u, conditional B (freeStrings P c t) (substantial P u) ≤
      (3:ℝ)^p * exp (u-t*(j-201-14*log (((N/5:ℕ):ℝ)/m)))) ∧
    (∀ (ι : Type) [Fintype ι] (μ : ι → ℝ) (mask : ι → Finset (Fin N)), (∀ z, 0 ≤ μ z) →
      ∑ z, μ z = 1 → ∀ u, conditional B (freeStrings P c t) (conditionalAgreement μ mask P u) ≤
        6^p * exp (u-t*(j-201-14*log (((N/5:ℕ):ℝ)/m)))) ∧
    (∀ u l, 2 ≤ exp l → conditional B (freeStrings P c t) (cheapCertificate P u l) ≤
      6^p * exp (u+t*(14*l+2)-t*(j-201-14*log (((N/5:ℕ):ℝ)/m)))) ∧
    (∀ v l, 0 ≤ v → 2 ≤ exp l → conditional B (freeStrings P c t) (localized P c v l) ≤
      6^p * exp (p*v+t*(14*l+2)-t*(j-201-14*log (((N/5:ℕ):ℝ)/m)))) ∧
    let r := j-201-14*log (((N/5:ℕ):ℝ)/m)
    (56 ≤ r → ∀ v a : ℝ, 0 ≤ v → p*v ≤ t*r/4 → a ≤ t*exp (r/28) →
      conditional B (freeStrings P c t) (confined P v a) ≤ exp (-t*r/8)) ∧
    (56 ≤ r → conditional B (freeStrings P c t) (localized P c (t*r/(4*p)) (r/28)) ≤ exp (-t*r/8))

/-- The free sets and starting class do not depend on the scores. -/
theorem class_fibers [Fintype Q] {j : ℝ} (hn : 5 ≤ N) (hd : D ≤ N)
    (ne : L.Nonempty) (ok : ∀ x ∈ L, quartic N x = b ∧ G.Short T x)
    (space : (Fintype.card Q:ℝ) ≤ (2:ℝ)^S)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D))
    (dp : 0 < d) (time : 128 * (T:ℝ) ≤ d * ((N/5:ℕ):ℝ))
    (big : exp (16*d) ≤ (p:ℝ)) (hj : 8 ≤ j) (room : p * exp j ≤ budgetRatio N D S L.card)
    (P : Partition G L T p) (size : L.card ≤ Fintype.card Q ^ p * P.domain.card) :
    ∃ m : ℕ, 0 < m ∧ log (((N/5:ℕ):ℝ)/m) ≤ 5*d ∧
       fiberBounds P m ⌈p * (S + deficit N L.card + 2)⌉₊ j := by
  obtain ⟨m,mp,small,c,B,sub,nb,bigB,okB,ht,js,cap⟩ :=
    record_selection hn hd ne ok space err dp time big hj room P size
  have pp : 0 < p := by exact_mod_cast ((exp_pos _).trans_le big)
  have pt : p ≤ ⌈p * (S + deficit N L.card + 2)⌉₊ := by
    have h : (p:ℝ) ≤ p * (S + deficit N L.card + 2) :=
      le_mul_of_one_le_right (by positivity)
        (by linarith [nonnegativeSpace G space,deficit_nonneg L ne])
    exact_mod_cast h.trans (Nat.le_ceil _)
  refine ⟨m,mp,small,c,B,sub,nb,bigB,okB,
    fun x hx _ ha _ hk ↦ common_word P c (sub hx) (okB x hx) ha hk,
    catalogues P c mp okB hn hd ht hj js nb cap err,?_,
    certificate_bound P c mp okB hn hd ht hj js nb cap err,
    dispersion_bound P c sub mp okB hn hd ht hj js nb cap err,
    certificate_rate P c pt mp okB hn hd ht hj js nb cap err,
    dispersion_rate P c pp pt sub mp okB hn hd ht hj js nb cap err⟩
  intro ι _ μ mask pos mass u
  rw [conditional_agreement_eq]
  exact mask_estimate _ _ _ P c pos mass mp okB (lists_certified P.nonempty P.valid)
    hn hd ht hj js nb cap err u

/-- The graph application requires only the deadline, size and error bounds. -/
theorem graph_fibers [Fintype Q] {j : ℝ} (hn : 5 ≤ N) (hd : D ≤ N)
    (ne : L.Nonempty) (ok : ∀ x ∈ L, quartic N x = b ∧ G.Short T x)
    (space : (Fintype.card Q:ℝ) ≤ (2:ℝ)^S)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D))
    (dp : 0 < d) (time : 128 * (T:ℝ) ≤ d * ((N/5:ℕ):ℝ))
    (big : exp (16*d) ≤ (p:ℝ)) (hj : 8 ≤ j) (room : p * exp j ≤ budgetRatio N D S L.card) :
    ∃ P : Partition G L T p, L.card ≤ Fintype.card Q ^ p * P.domain.card ∧
    ∃ m : ℕ, 0 < m ∧ log (((N/5:ℕ):ℝ)/m) ≤ 5*d ∧
       fiberBounds P m ⌈p * (S + deficit N L.card + 2)⌉₊ j := by
  have pp : 0 < p := by exact_mod_cast ((exp_pos _).trans_le big)
  obtain ⟨P,size⟩ := partition_size ne (fun x hx ↦ (ok x hx).2) pp
  exact ⟨P,size,class_fibers hn hd ne ok space err dp time big hj room P size⟩

end

/-! ## One input with many local choices -/

section

/-- Every pair of short lists sharing a word has substantial normalized overlap. -/
theorem short_lists {U : Type} {A B : Finset U} {v : ℝ}
    {z : U} (inBoth : z ∈ A ∧ z ∈ B) (ha : A.card ≤ exp v) (hb : B.card ≤ exp v) :
    exp (-v) ≤ fraction A B := by
  have hit : (A ∩ B).Nonempty := ⟨z,mem_inter.mpr inBoth⟩
  have ap : (0:ℝ) < A.card := by
    exact_mod_cast card_pos.mpr (hit.mono inter_subset_left)
  have bp : (0:ℝ) < B.card := by
    exact_mod_cast card_pos.mpr (hit.mono inter_subset_right)
  rw [fraction,le_div_iff₀ (by positivity),exp_neg,← Real.sqrt_mul ap.le]
  have le : √((A.card:ℝ) * B.card) ≤ exp v := by
    rw [Real.sqrt_le_iff]
    exact ⟨(exp_pos _).le,by rw [pow_two]; exact mul_le_mul ha hb bp.le (exp_pos _).le⟩
  refine le_trans (mul_le_mul_of_nonneg_left le (by positivity)) ?_
  rw [inv_mul_cancel₀ (exp_pos v).ne']
  exact_mod_cast (show 1 ≤ (A ∩ B).card from card_pos.mpr hit)

variable (P : Partition G L T p)

/-- Slots with more than exp(v) distinct fitting words from the original class. -/
def numerous (v : ℝ) (y : W N) :=
  univ.filter fun k : Fin p ↦ exp v < (catalogue P.domain P.word k y).card

/-- Each small intersection forces one long list. -/
theorem covered_by_lists (v : ℝ) {x : W N} {d : Directions N t} {c : ℕ → Fin 3}
    (hit : ∀ k < p, let A := catalogue P.domain P.word k
      key P.word k x ∈ A (observations x d (leftIndex (c k))) ∩
        A (observations x d (rightIndex (c k)))) :
    smallOverlap P v x d ⊆ univ.biUnion fun i ↦ numerous P v (observations x d i) := by
  intro k h
  have less := (mem_filter.mp h).2 (c k)
  by_contra bad
  have le (i : Fin 3) : (catalogue P.domain P.word k (observations x d i)).card ≤ exp v :=
    le_of_not_gt fun g ↦ bad (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,g⟩⟩)
  exact less.not_ge (short_lists (mem_inter.mp (hit k k.isLt)) (le _) (le _))

end

section

variable (P : Partition G L T p)

/-- One input realizes more than a third of the required number of long lists. -/
def crowded (v z : ℝ) (y : W N) :=
  z < 3*((numerous P v y).card:ℝ)

/-- All the separated slots are covered by the three lists of slots with many choices. -/
theorem one_observation {v z : ℝ} {x : W N} {d : Directions N t} {c : ℕ → Fin 3}
    (hit : ∀ k < p, let A := catalogue P.domain P.word k
      key P.word k x ∈ A (observations x d (leftIndex (c k))) ∩
        A (observations x d (rightIndex (c k))))
    (many : z < (smallOverlap P v x d).card) :
    ∃ i, crowded P v z (observations x d i) := by
  by_contra! h
  let s := fun i ↦ numerous P v (observations x d i)
  have le (i : Fin 3) : (s i).card ≤ z/3 := by
    have hi : 3*((s i).card:ℝ) ≤ z := le_of_not_gt (h i)
    linarith
  have sub : (smallOverlap P v x d).card ≤ ∑ i, (s i).card :=
    (card_le_card (covered_by_lists P v hit)).trans card_biUnion_le
  refine many.not_ge ((Nat.cast_le.mpr sub).trans ?_)
  rw [Nat.cast_sum]
  refine (sum_le_sum (s:=univ) fun i _ ↦ le i).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num
  linarith

/-- For fixed strings each observation is a translation of the cube. -/
theorem size_at_shift (d : Directions N t) (i : Fin 3) (E : W N → Prop) :
    (∑ x ∈ B, if E (observations x d i) then (1:ℝ) else 0) ≤ (events E).card := by
  have inj : Function.Injective fun x ↦ observations x d i := by
    fin_cases i
    · exact (move_twice (threePools N 0) d.1).injective
    · exact (move_twice (threePools N 1) d.2.1).injective
    · exact (move_twice (threePools N 2) d.2.2).injective
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact Nat.cast_le.mpr (card_le_card_of_injOn _ (fun _ hx ↦
    mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩) inj.injOn)

end

section

/-- Upper bound on the number of starts and strings having any observation in E. -/
theorem observation_count (A : W N → Finset (Directions N t)) (E : W N → Prop) :
    (∑ x ∈ B, ∑ d ∈ A x, if ∃ i, E (observations x d i) then (1:ℝ) else 0)
      ≤ (3:ℝ)*((N/5:ℕ):ℝ)^(14*t)*(events E).card := by
  let f := fun (x : W N) (d : Directions N t) (i : Fin 3) ↦
    if E (observations x d i) then (1:ℝ) else 0
  have pos (x d i) : 0 ≤ f x d i := by unfold f; split <;> norm_num
  have count : Fintype.card (Directions N t) = (N/5)^(14*t) := by
    simp only [Directions,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,← pow_add]
    congr 1
    omega
  calc
    _ ≤ ∑ x ∈ B, ∑ d : Directions N t, ∑ i, f x d i := by
      refine sum_le_sum fun x _ ↦ le_trans ?_ (sum_le_sum_of_subset_of_nonneg
        (subset_univ (A x)) (fun d _ _ ↦ sum_nonneg fun i _ ↦ pos x d i))
      refine sum_le_sum fun d _ ↦ ?_
      split
      · next h =>
          obtain ⟨i,hi⟩ := h
          exact (show (1:ℝ) ≤ f x d i by simp [f,hi]).trans
            (single_le_sum (fun i _ ↦ pos x d i) (mem_univ i))
      exact sum_nonneg fun i _ ↦ pos x d i
    _ ≤ ∑ _d : Directions N t, ∑ _i : Fin 3, ((events E).card:ℝ) := by
      rw [sum_comm]
      refine sum_le_sum fun d _ ↦ ?_
      rw [sum_comm]
      exact sum_le_sum fun i _ ↦ size_at_shift d i E
    _ = _ := by
      simp only [sum_const,card_univ,Fintype.card_fin,count,nsmul_eq_mul,Nat.cast_pow,
        Nat.cast_ofNat]
      ring

end

section

/-- Restricted sampling charges at most the reciprocal of the least number of strings. -/
theorem observation_volume (A : W N → Finset (Directions N t)) (E : W N → Prop)
    (bad : W N → Directions N t → Prop) (mp : 0 < m) (ne : B.Nonempty)
    (size : ∀ x ∈ B, m^(14*t) ≤ (A x).card)
    (hit : ∀ x ∈ B, ∀ d ∈ A x, ¬ bad x d → ∃ i, E (observations x d i))
    {ε : ℝ} (prob : conditional B A bad ≤ ε) :
    B.card * (1-ε) * (m:ℝ)^(14*t) ≤ (3:ℝ)*((N/5:ℕ):ℝ)^(14*t)*(events E).card := by
  let f := fun x d ↦ if bad x d then (1:ℝ) else 0
  let b := fun x ↦ (∑ d ∈ A x, f x d) / (A x).card
  have pos : (0:ℝ) < B.card := by exact_mod_cast card_pos.mpr ne
  have sum : ∑ x ∈ B, b x ≤ ε * B.card := (div_le_iff₀ pos).mp prob
  refine le_trans ?_ (observation_count (B:=B) A E)
  calc
    _ ≤ (∑ x ∈ B, (1-b x)) * (m:ℝ)^(14*t) := by
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ _ := by
      rw [sum_mul]
      refine sum_le_sum fun x hx ↦ ?_
      have low : (m:ℝ)^(14*t) ≤ (A x).card := by exact_mod_cast size x hx
      have ax := (by positivity : (0:ℝ) < m^(14*t)).trans_le low
      have fb : b x ≤ 1 := by
        unfold b
        rw [div_le_iff₀ ax,one_mul]
        convert sum_le_sum (s:=A x) (g:=fun _ ↦ (1:ℝ)) (f:=f x)
          (fun d _ ↦ by unfold f; split <;> norm_num) using 1
        simp
      refine (mul_le_mul_of_nonneg_left low (sub_nonneg.mpr fb)).trans ?_
      unfold b
      rw [sub_mul,one_mul,div_mul_cancel₀ _ ax.ne']
      have h : ((A x).card:ℝ) = ∑ _ ∈ A x, (1:ℝ) := by simp
      rw [h,← sum_sub_distrib]
      refine sum_le_sum fun d hd ↦ ?_
      by_cases he : bad x d
      · simp only [f,he,↓reduceIte,sub_self]
        split <;> norm_num
      simp [f,he,hit x hx d hd he]

end

end Rectangles.Slots
end Branching.Program.SuperlinearTime
end
