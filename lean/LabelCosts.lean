import ProfileCosts

/-!
# One disclosure out of a list of available tests

Within each current cell, all the tests are evaluated on the same
distribution. The marginal product law used to price them is shared.
Only the number of actual certificates using a coordinate is bounded.
-/
namespace Branching.Program.Information

open TraceBias Certificate Logarithm Sample Color
open scoped Classical

variable {K I X : Type} {n k : Nat} {r : Rat}

def card (l : List X) := (l.length:Rat)

theorem card_nn (l : List X) : 0 ≤ card l := Rat.natCast_nonneg

theorem card_pos {l : List X} (h : l ≠ []) : 0 < card l :=
  rn (List.length_pos_iff.mpr h)

theorem constant (ls : List X) (c : Rat) :
    Mass.count ls (fun _ ↦ c) = card ls * c := size_const ls c

theorem split_cost (ls : List X) (f : X → Bool) (g : Bool → Rat) :
    Mass.count ls (fun x ↦ g (f x)) =
    card (fiber ls f false)*g false + card (fiber ls f true)*g true := by
  rw [split_count ls f]
  have a (e : Bool) :
      Mass.count (fiber ls f e) (fun x ↦ g (f x)) = card (fiber ls f e)*g e := by
    rw [←constant]
    exact count_agree _ _ _ (fun _ h ↦ congrArg g (mem_fiber.mp h).2)
  rw [a,a]

theorem split_card (ls : List X) (f : X → Bool) :
    card (fiber ls f false) + card (fiber ls f true) = card ls := by
  have h := split_cost ls f (fun _ ↦ 1)
  rw [constant] at h
  grind

noncomputable def bits (k : Nat) (ls : List X) (f : X → I) (x : X) :=
  lg k (card ls) - lg k (card (fiber ls f (f x)))

noncomputable def entropy (k : Nat) (ls : List X) (f : X → I) :=
  Mass.count ls (bits k ls f)

noncomputable def bulk (k : Nat) (ls : List X) := card ls * lg k (card ls)

abbrev query (i : K) (x : Bits K) := x i

noncomputable def marginals (k : Nat) (ls : List (Bits K)) (xs : List K) :=
  Mass.count xs (fun i ↦ entropy k ls (query i))

theorem observe {ls : List (Bits K)} (h : ls ≠ []) :
    ∃ Q : Marginal K, ∀ i e, card ls * Q.q i e = card (fiber ls (query i) e) := by
  have p := card_pos h
  let q := fun i e ↦ (card ls)⁻¹ * card (fiber ls (query i) e)
  have eq (i : K) (e : Bool) : card ls * q i e = card (fiber ls (query i) e) := by
    unfold q
    rw [←Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt p),Rat.one_mul]
  have full (i : K) : q i false + q i true = 1 := by
    unfold q
    rw [←Rat.mul_add,split_card,Rat.inv_mul_cancel _ (Rat.ne_of_gt p)]
  exact ⟨⟨q,fun _ _ ↦ Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr p)) (card_nn _),full⟩,eq⟩

noncomputable def crossBits (k : Nat) (A : Profile K n) (i : K) (x : Bits K) :=
  -lg k (A.p i (x i))

noncomputable def paid (k : Nat) (A : Profile K n) (i : K) (x : Bits K) :=
  clip (cost k A i (x i))

variable (D : Resolution n k r)
variable {ls : List (Bits K)} {xs : List K}

/-- One reference law, with two separate bounds for each coordinate. -/
theorem rates (D : Resolution n k r) (ne : ls ≠ []) :
    ∃ A : Profile K n, Strong A ∧ ∀ i,
      Mass.count ls (crossBits k A i) ≤ entropy k ls (query i) + card ls*(8*r+2*prec k) ∧
      Mass.count ls (paid k A i) ≤ 33*Mass.count ls (crossBits k A i) +
        card ls*(66*((n:Rat)+1)*(r+prec k)) := by
  obtain ⟨Q,eq⟩ := observe ne
  obtain ⟨A,h,s⟩ := Q.build D
  refine ⟨A,h,fun i ↦ ⟨?_,?_⟩⟩
  · have a (x : Bits K) (hx : x ∈ ls) :
        crossBits k A i x ≤ bits k ls (query i) x + (8*r+2*prec k) := by
      have m : x ∈ fiber ls (query i) (x i) := mem_fiber.mpr ⟨hx,rfl⟩
      have b := (s i (x i)).loss D (card_pos (List.ne_nil_of_mem m))
        (card_pos ne) (eq i (x i)) (Q.nn i (x i)) (Q.le i (x i))
      unfold crossBits bits query Profile.p
      unfold query at b
      grind
    have b := count_le _ _ _ a
    rwa [Mass.add,constant] at b
  have u := Rat.mul_le_mul_of_nonneg_left (Q.charges D A s i) (card_nn ls)
  have a := split_cost ls (query i) (fun e ↦ clip (cost k A i e))
  have b := split_cost ls (query i) (fun e ↦ -lg k (A.p i e))
  have j := eq i false
  have l := eq i true
  unfold crossBits paid
  unfold query at a b j l
  rw [a,b,←j,←l]
  grind

/-- The stamp is the certificate of the actual answer on this input. -/
structure Test (K : Type) where
  pick : Bits K → Nat
  bound : Nat
  stamp : Bits K → Mask K

namespace Test

variable (T : Test K)

structure Valid (ls : List (Bits K)) : Prop where
  small : ∀ x ∈ ls, T.pick x < T.bound
  correct : ∀ x ∈ ls, Satisfies (T.stamp x) x
  same : ∀ x ∈ ls, ∀ y ∈ ls, T.pick x = T.pick y → T.stamp x = T.stamp y
  order : ∀ x ∈ ls, ∀ y ∈ ls, Satisfies (T.stamp y) x → T.pick x ≤ T.pick y

theorem Valid.restrict {ys : List (Bits K)} (h : T.Valid ls) (b : ys ⊆ ls) :
    T.Valid ys :=
  ⟨fun x hx ↦ h.small x (b hx), fun x hx ↦ h.correct x (b hx),
   fun x hx y hy ↦ h.same x (b hx) y (b hy),
   fun x hx y hy ↦ h.order x (b hx) y (b hy)⟩

noncomputable def Used (ls : List (Bits K)) (j : Nat) : Prop :=
  ∃ x ∈ ls, T.pick x = j
noncomputable def keys (ls : List (Bits K)) :=
  (List.range T.bound).filter (fun j ↦ decide (T.Used ls j))
noncomputable def code (ls : List (Bits K)) (j : Nat) : Mask K :=
  if h : T.Used ls j then T.stamp (Classical.choose h) else blank

theorem keys_mem (j : Nat) : j ∈ T.keys ls ↔ j < T.bound ∧ T.Used ls j := by
  simp only [keys,List.mem_filter,List.mem_range,decide_eq_true_eq]

theorem chosen (h : T.Valid ls) (x : Bits K) (hx : x ∈ ls) :
    T.code ls (T.pick x) = T.stamp x := by
  have a : T.Used ls (T.pick x) := ⟨x,hx,rfl⟩
  have b := Classical.choose_spec a
  rw [code,dite_eq_left a]
  exact h.same _ b.1 x hx b.2

noncomputable def localTable (h : T.Valid ls) (nd : ls.Nodup)
    (ds : xs.Nodup) (x : Bits K) (fixed : ∀ y ∈ ls, Outside xs y x) : Table K Nat where
  inputs := ls
  unique := nd
  xs := xs
  distinct := ds
  exterior := x
  fixed := fixed
  pick := T.pick
  cert := T.code ls
  labels := T.keys ls
  keys := List.nodup_range.filter _
  covers y hy := (T.keys_mem _).mpr ⟨h.small y hy,y,hy,rfl⟩
  correct y hy := by rw [T.chosen h y hy]; exact h.correct _ hy
  later := by
    apply (List.pairwise_lt_range.filter _).imp_of_mem
    intro i j hi _ lt y hy sat
    obtain ⟨w,hw,e⟩ := ((T.keys_mem i).mp hi).2
    rw [←e,T.chosen h w hw] at sat
    have a := h.order y hy.1 w hw sat
    rw [e,hy.2] at a
    omega

def touch (x : Bits K) (i : K) : Rat :=
  match T.stamp x i with
  | none => 0
  | some _ => 1

theorem touch_nn (x : Bits K) (i : K) : 0 ≤ T.touch x i := by
  unfold touch
  split <;> grind

theorem fee_le (h : T.Valid ls) (k : Nat) (A : Profile K n)
    (x : Bits K) (hx : x ∈ ls) (i : K) :
    fee k A (T.stamp x) i ≤ T.touch x i * paid k A i x := by
  unfold fee touch paid
  cases z : T.stamp x i with
  | none => simp
  | some e =>
    have a := h.correct x hx i e z
    rw [Rat.one_mul,a]
    exact (clip_ge _).2

noncomputable def expense (k : Nat) (A : Profile K n)
    (ls : List (Bits K)) (xs : List K) :=
  Mass.count ls fun x ↦ Mass.count xs fun i ↦ T.touch x i * paid k A i x

noncomputable def crossTotal (k : Nat) (A : Profile K n)
    (ls : List (Bits K)) (xs : List K) :=
  Mass.count xs fun i ↦ Mass.count ls (crossBits k A i)

theorem sum_neg (l : List X) (f : X → Rat) :
    Mass.count l (fun x ↦ -f x) = - Mass.count l f := by
  have e := (Mass.count l).scale (-1) f
  have h : (fun x ↦ -f x) = (fun x ↦ (-1)*f x) := by funext; grind
  rw [h,e]
  grind

theorem info (h : T.Valid ls) (nd : ls.Nodup)
    (ds : xs.Nodup) (x : Bits K) (fixed : ∀ y ∈ ls, Outside xs y x)
    (A : Profile K n) (s : Strong A) (hn : 0 < n) (hk : 0 < k) :
    entropy k ls T.pick ≤ (n:Rat)*(crossTotal k A ls xs - bulk k ls) +
      T.expense k A ls xs + card ls*((3*(n:Rat)+2)*prec k) := by
  let L := T.localTable h nd ds x fixed
  have z := L.ordered A s hn hk
  have a : Mass.count L.inputs (L.bill A k) ≤ T.expense k A ls xs := by
    apply count_le ls
    intro y hy
    change Mass.count xs (fee k A (T.code ls (T.pick y))) ≤ _
    rw [T.chosen h y hy]
    exact count_le _ _ _ (fun i _ ↦ T.fee_le h k A y hy i)
  have b : Mass.count L.inputs (L.deficit A k) = crossTotal k A ls xs - bulk k ls := by
    change Mass.count ls (fun y ↦ -lg k (card ls) -
      Mass.count xs (fun i ↦ lg k (A.p i (y i)))) = _
    unfold crossTotal crossBits bulk
    rw [Mass.sub,constant,Mass.commute_count (Mass.count ls) xs]
    simp only [sum_neg]
    grind
  change Mass.count L.inputs (L.bits k) ≤
    (n:Rat)*(crossTotal k A ls xs - bulk k ls) + T.expense k A ls xs +
      L.total*((3*(n:Rat)+2)*prec k)
  apply Rat.le_trans z
  rw [b]
  exact (show ∀ u v a b : Rat, a ≤ b → u+a+v ≤ u+b+v from by intros; grind) _ _ _ _ a

end Test

variable (T : I → Test K) (ps : List I)

def Reads (ls : List (Bits K)) : Prop :=
  ∀ y ∈ ls, ∀ i, Mass.count ps (fun j ↦ (T j).touch y i) ≤ 2

theorem expense_bound (R : Reads T ps ls) (k : Nat) (A : Profile K n) (xs : List K) :
    Mass.count ps (fun j ↦ (T j).expense k A ls xs) ≤
    2 * Mass.count xs (fun i ↦ Mass.count ls (paid k A i)) := by
  unfold Test.expense
  rw [Mass.commute_count, Mass.commute_count (Mass.count xs) ls, ←Mass.scale]
  apply count_le
  intro x hx
  rw [Mass.commute_count, ←Mass.scale]
  apply count_le
  intro i _
  rw [Mass.right]
  exact Rat.mul_le_mul_of_nonneg_right (R x hx i) (clip_ge _).1

theorem raw_total (nd : ls.Nodup) (ds : xs.Nodup)
    (x : Bits K) (fixed : ∀ y ∈ ls, Outside xs y x)
    (valid : ∀ j ∈ ps, (T j).Valid ls) (R : Reads T ps ls)
    (A : Profile K n) (s : Strong A) (hn : 0 < n) (hk : 0 < k) :
    Mass.count ps (fun j ↦ entropy k ls (T j).pick) ≤
      card ps*((n:Rat)*(Test.crossTotal k A ls xs - bulk k ls)) +
      2 * Mass.count xs (fun i ↦ Mass.count ls (paid k A i)) +
      card ps*(card ls*((3*(n:Rat)+2)*prec k)) := by
  have z := count_le ps _ _ (fun j hj ↦ (T j).info (valid j hj) nd ds x fixed A s hn hk)
  rw [Mass.add,Mass.add,constant,constant] at z
  have a := expense_bound T ps R k A xs
  grind

def slack (n k : Nat) (r : Rat) := 16*((n:Rat)+1)*(r+prec k)

include D in
theorem slack_pos : 0 < slack n k r :=
  Rat.mul_pos (Rat.mul_pos (by decide) (by grind))
    (by have := D.positive; have := prec_pos D.fine; grind)

theorem combine_cost {q j v d a b c g h o : Rat}
    (hq : 66 ≤ q) (hj : 1 ≤ j) (hv : 0 ≤ v) (hd : 0 ≤ d)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (one : c ≤ g+j*(v*(8*a+2*b)))
    (two : o ≤ 33*c+j*(v*(66*(d+1)*(a+b)))) :
    q*(d*(c-h))+2*o+q*(v*((3*d+2)*b)) ≤
    q*d*(g-h)+66*g+q*j*v*(16*(d+1)*(a+b)) := by
  have qp : 0 ≤ q := by grind
  have jp : 0 ≤ j := by grind
  have m := Rat.mul_le_mul_of_nonneg_left one (Rat.mul_nonneg qp hd)
  have z := Rat.mul_le_mul_of_nonneg_right (show 66 ≤ q by grind)
    (Rat.mul_nonneg (Rat.mul_nonneg jp hv) (Rat.add_nonneg ha hb))
  have z' := Rat.mul_le_mul_of_nonneg_right hq
    (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg jp hv) hd) (Rat.add_nonneg ha hb))
  have t := Rat.mul_le_mul_of_nonneg_right hj
    (Rat.mul_nonneg (Rat.mul_nonneg qp hv) (Rat.mul_nonneg (show 0 ≤ 3*d+2 by grind) hb))
  have v₀ := Rat.mul_nonneg (Rat.mul_nonneg qp jp) hv
  have u := Rat.mul_nonneg v₀ ha
  have u' := Rat.mul_nonneg v₀ hb
  have w := Rat.mul_nonneg v₀ (Rat.mul_nonneg hd ha)
  have w' := Rat.mul_nonneg v₀ (Rat.mul_nonneg hd hb)
  have l := Rat.mul_nonneg (Rat.mul_nonneg jp hv) hb
  grind

/-- The sum of all individual information drops, before choosing any test. -/
theorem sum_next (D : Resolution n k r) (nd : ls.Nodup) (ds : xs.Nodup)
    (x : Bits K) (fixed : ∀ y ∈ ls, Outside xs y x)
    (valid : ∀ j ∈ ps, (T j).Valid ls) (R : Reads T ps ls)
    (hq : 66 ≤ card ps) (hj : 1 ≤ card xs) :
    Mass.count ps (fun j ↦ entropy k ls (T j).pick) ≤
      card ps*(n:Rat)*(marginals k ls xs-bulk k ls) +
        66*marginals k ls xs + card ps*card xs*card ls*slack n k r := by
  by_cases e : ls = []
  · subst ls
    simp only [entropy,marginals,bulk,card,List.length_nil,Mass.count_nil, Mass.zero]
    grind
  obtain ⟨A,s,h⟩ := rates D e
  have a := count_le xs _ _ (fun i _ ↦ (h i).1)
  rw [Mass.add,constant] at a
  have b := count_le xs _ _ (fun i _ ↦ (h i).2)
  rw [Mass.add,Mass.scale,constant] at b
  have y := raw_total T ps nd ds x fixed valid R A s D.nonzero D.fine
  exact Rat.le_trans y (combine_cost hq hj (card_nn ls) Rat.natCast_nonneg
    (Rat.le_of_lt D.positive) (Rat.le_of_lt (prec_pos D.fine)) a b)

end Branching.Program.Information
