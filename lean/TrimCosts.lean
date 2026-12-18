import MissPotential

/-!
# Removing fixed coordinates, and charging exceptional high frequencies

The unbounded degree is paid for with a single table of nonnegative
weights. The table is chosen before any of the later labels are made public.
-/
namespace Branching.Program.Information

open TraceBias TraceBias.Cube Certificate Logarithm Sample Color Branching.Program.Dyadic
open Witness Witness.Graph
open scoped Classical

variable {K I : Type} {ls : List (Bits K)} {xs : List K}
variable {n k s A : Nat} {r y : Rat}

def ceiling (n : Nat) : Rat := 5*((n:Rat)+1)

theorem ceiling_nn (n : Nat) : 0 ≤ ceiling n := by unfold ceiling; grind

theorem max_paid (D : Resolution n k r) (Q : Marginal K) (F : Profile K n)
    (h : ∀ i e, Root n r (Q.q i e) (F.f i e)) (i : K) (x : Bits K) :
    paid k F i x ≤ ceiling n := by
  let e := x i
  obtain ⟨t,ht,lt,b,_⟩ := pin_slack D (h i e) (h i (!e)) (Q.both i e)
  have l := (h i e).floor_log D.fine
  have f : lg k ((F.f i e)^(n+1))-lg k (1-(F.f i (!e))^n) ≤ 4 := by
    have := log_discount D.fine ht lt (h i e).pos b
    have := prec_two D.fine
    grind
  have c := Rat.mul_le_mul_of_nonneg_left f (show 0 ≤ (n:Rat)+1 by grind)
  change clip ((n:Rat)*lg k ((F.f i e)^(n+1))-((n:Rat)+1)*lg k (1-(F.f i (!e))^n)) ≤ _
  unfold clip ceiling
  split <;> grind

theorem safe_rates (D : Resolution n k r) (ne : ls ≠ []) :
    ∃ A : Profile K n, Strong A ∧ (∀ i x, paid k A i x ≤ ceiling n) ∧ ∀ i,
      Mass.count ls (crossBits k A i) ≤ entropy k ls (query i) + card ls*(8*r+2*prec k) ∧
      Mass.count ls (paid k A i) ≤ 33*Mass.count ls (crossBits k A i) +
        card ls*(66*((n:Rat)+1)*(r+prec k)) := by
  obtain ⟨Q,eq⟩ := observe ne
  obtain ⟨A,h,s⟩ := Q.build D
  refine ⟨A,h,max_paid D Q A s,fun i ↦ ⟨?_,?_⟩⟩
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

variable (T : I → Test K) (rs ps : List I)

noncomputable def trimTest (J : Test K) : Test K where
  pick := J.pick
  bound := J.bound
  stamp x i := if Unseen T rs x i then J.stamp x i else none

theorem trim_valid (J : Test K) (v : J.Valid ls)
    (old : ∀ j ∈ rs, (T j).Valid ls)
    (same : ∀ x ∈ ls, ∀ y ∈ ls, Agree T rs x y) :
    (trimTest T rs J).Valid ls := by
  have eq (x : Bits K) (hx : x ∈ ls) (y : Bits K) (hy : y ∈ ls)
      (j : I) (hj : j ∈ rs) : (T j).stamp x=(T j).stamp y :=
    (old j hj).same x hx y hy (same x hx y hy j hj)
  refine ⟨v.small,?_,?_,?_⟩
  · intro x hx i e b
    simp only [trimTest] at b
    split at b
    · exact v.correct x hx i e b
    contradiction
  · intro x hx y hy e
    funext i
    have a : Unseen T rs x i ↔ Unseen T rs y i := by
      constructor
      · intro h j hj
        rw [←eq x hx y hy j hj]
        exact h j hj
      intro h j hj
      rw [eq x hx y hy j hj]
      exact h j hj
    change J.pick x=J.pick y at e
    simp only [trimTest,a,v.same x hx y hy e]
  intro x hx y hy sat
  apply v.order x hx y hy
  intro i e q
  by_cases u : Unseen T rs y i
  · exact sat i e (by simp [trimTest,u,q])
  unfold Unseen at u
  have j : ∃ j ∈ rs, (T j).stamp y i ≠ none := by grind
  obtain ⟨a,ha,z⟩ := j
  cases b : (T a).stamp y i with
  | none => contradiction
  | some l =>
    have m := (old a ha).correct y hy i l b
    have o := (old a ha).correct x hx i l (by rw [eq x hx y hy a ha,b])
    exact o.trans (m.symm.trans (v.correct y hy i e q))

theorem trimmed_total (x : Bits K) (i : K) :
    totalTouch (fun j ↦ trimTest T rs (T j)) ps x i =
      if Unseen T rs x i then totalTouch T ps x i else 0 := by
  unfold totalTouch
  split
  · next h => simp only [Test.touch,trimTest,h,↓reduceIte]
  · next h => simp only [Test.touch,trimTest,h,↓reduceIte,Mass.zero]

variable {g : Bits K → K → Rat} {d : Nat}

/-- This condition is stable under extending rs and shrinking ps. -/
def Tail (g : Bits K → K → Rat) (d s : Nat) : Prop :=
  (∀ x i, 0 ≤ g x i) ∧
  ∀ x i, Unseen T rs x i → d ≤ degree T ps x i → big s ≤ g x i

theorem tail_miss (base : 1 ≤ y) (large : 2 ≤ y^A) (s : Nat) :
    Tail T rs ps (miss T ps rs y) (A*s) s :=
  ⟨miss_nn T ps rs (by grind),fun z i h t ↦ miss_tail T ps rs base large z i h t⟩

theorem Tail.restrict {qs ws : List I} (h : Tail T rs ps g d s)
    (a : rs ⊆ ws) (b : qs.Sublist ps) : Tail T ws qs g d s := by
  refine ⟨h.1,?_⟩
  intro x i u v
  apply h.2 x i (fun j hj ↦ u j (a hj))
  exact Nat.le_trans v (List.Sublist.length_le (List.Sublist.filter _ b))

theorem total_cap (x : Bits K) (i : K) : totalTouch T ps x i ≤ card ps := by
  rw [←degree_cast]
  exact Rat.natCast_le_natCast.mpr (List.length_filter_le _ _)

theorem line_charge {F : Profile K n} (cap : ∀ i x, paid k F i x ≤ ceiling n)
    (h : Tail T rs ps g d s) (x : Bits K) (i : K) :
    totalTouch (fun j ↦ trimTest T rs (T j)) ps x i * paid k F i x ≤
      (d:Rat)*paid k F i x + card ps*ceiling n*tiny s*g x i := by
  have a := (clip_ge (cost k F i (x i))).1
  change 0 ≤ paid k F i x at a
  have b := Rat.mul_nonneg (Rat.natCast_nonneg (a:=d)) a
  have c := Rat.mul_nonneg (card_nn ps) (ceiling_nn n)
  have e := Rat.mul_nonneg (Rat.mul_nonneg c (tiny_nn s)) (h.1 x i)
  rw [trimmed_total]
  split
  · next u =>
    by_cases low : degree T ps x i ≤ d
    · have l := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr low) a
      rw [degree_cast] at l
      grind
    have z := Rat.mul_le_mul_of_nonneg_left (h.2 x i u (by omega)) (Rat.mul_nonneg c (tiny_nn s))
    have eq := congrArg (fun q ↦ card ps*ceiling n*q) (two_one s)
    have f := Rat.mul_le_mul_of_nonneg_right (total_cap T ps x i) a
    have j := Rat.mul_le_mul_of_nonneg_left (cap i x) (card_nn ps)
    grind
  grind

theorem weighted_expense {F : Profile K n} (cap : ∀ i x, paid k F i x ≤ ceiling n)
    (h : Tail T rs ps g d s) (ls : List (Bits K)) (xs : List K) :
    Mass.count ps (fun j ↦ (trimTest T rs (T j)).expense k F ls xs) ≤
      (d:Rat)*Mass.count xs (fun i ↦ Mass.count ls (paid k F i)) +
        card ps*ceiling n*tiny s*tariff g ls xs := by
  unfold Test.expense tariff
  rw [Mass.commute_count, Mass.commute_count (Mass.count xs) ls,←Mass.scale,
    ←Mass.scale,←Mass.add]
  apply count_le
  intro x _
  rw [Mass.commute_count,←Mass.scale,←Mass.scale,←Mass.add]
  apply count_le
  intro i _
  rw [Mass.right]
  exact line_charge T rs ps cap h x i

end Branching.Program.Information
