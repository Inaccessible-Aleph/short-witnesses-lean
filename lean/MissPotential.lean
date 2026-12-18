import JointTest

/-!
# Selecting a prefix which misses few frequent coordinates

The prefix may sample indices with replacement. Its labels are later
reused in the pool of all tests. No independence assumption is made
about the certificates on a fixed input.
-/
namespace Branching.Program.Information

open TraceBias TraceBias.Cube Certificate Logarithm Sample Color Branching.Program.Dyadic
open Witness Witness.Graph
open scoped Classical

variable {K I : Type} {x y : Rat} {s b A : Nat}

theorem bernoulli (m : Nat) (h : 1 ≤ x) :
    1+(m:Rat)*(x-1) ≤ x^m := by
  cases m with
  | zero => rw [Rat.pow_zero]; grind
  | succ m =>
    have a := (slope m (show (0:Rat) ≤ 1 by decide) h).1
    rw [opower,opower] at a
    rw [Rat.natCast_add]
    grind

theorem forward_price (m : Nat) (h : 1 ≤ y) (hy : y ≤ x) :
    x^m-y^m ≤ (m:Rat)*(x-y)*x^m := by
  cases m with
  | zero => rw [Rat.pow_zero,Rat.pow_zero]; grind
  | succ m =>
    have e : 0 ≤ y := by grind
    have a := (slope m e hy).2
    have b := Rat.mul_le_mul_of_nonneg_left (show 1 ≤ x by grind)
      (Rat.pow_nonneg (n:=m) (show 0 ≤ x by grind))
    have c := Rat.mul_le_mul_of_nonneg_left b
      (Rat.mul_nonneg (Rat.le_of_lt (s_pos m)) (show 0 ≤ x-y by grind))
    rw [Rat.natCast_add] at c ⊢
    rw [Rat.pow_succ x] at a ⊢
    grind

theorem raise_le (h : 1 ≤ x) (e : s ≤ b) : x^s ≤ x^b := by
  induction e with
  | refl => exact Rat.le_refl
  | @step i _ ih =>
    have := Rat.mul_le_mul_of_nonneg_left h
      (Rat.pow_nonneg (n:=i) (show 0 ≤ x by grind))
    rw [Rat.pow_succ]
    grind

variable (T : I → Test K) (ps rs : List I)

def Unseen (x : Bits K) (i : K) : Prop :=
  ∀ j ∈ rs, (T j).stamp x i = none

def degree (x : Bits K) (i : K) : Nat :=
  (ps.filter (fun j ↦ ((T j).stamp x i).isSome)).length

theorem degree_cast (x : Bits K) (i : K) :
    (degree T ps x i:Rat) = totalTouch T ps x i := by
  unfold degree totalTouch
  induction ps with
  | nil => rfl
  | cons j ps ih =>
    unfold Test.touch at ih
    cases e : (T j).stamp x i <;>
      simp only [List.filter_cons, e, Option.isSome_some, Option.isSome_none, Bool.false_eq_true,
        ↓reduceIte, List.length_cons, Rat.natCast_add, Mass.count_cons, Test.touch] <;> grind

noncomputable def miss (y : Rat) (x : Bits K) (i : K) :=
  if Unseen T rs x i then y^(degree T ps x i) else 0

theorem miss_nn (hy : 0 ≤ y) (x : Bits K) (i : K) :
    0 ≤ miss T ps rs y x i := by
  unfold miss
  split
  · exact Rat.pow_nonneg hy
  exact Rat.le_refl

theorem miss_next (y : Rat) (x : Bits K) (i : K) (j : I) :
    miss T ps (j::rs) y x i =
      miss T ps rs y x i - (T j).touch x i * miss T ps rs y x i := by
  have eq : Unseen T (j::rs) x i ↔ (T j).stamp x i = none ∧ Unseen T rs x i := by
    simp [Unseen]
  by_cases h : Unseen T rs x i <;> cases e : (T j).stamp x i <;>
    simp [miss,eq,h,Test.touch,e] <;> grind

theorem miss_step (h : 1 ≤ y) (he : y ≤ x) (p : card ps*(x-y)=1)
    (z : Bits K) (i : K) :
    Mass.count ps (fun j ↦ miss T ps (j::rs) x z i) ≤ card ps*miss T ps rs y z i := by
  simp only [miss_next,Mass.sub,constant,Mass.right]
  change card ps*miss T ps rs x z i - totalTouch T ps z i*miss T ps rs x z i ≤ _
  rw [←degree_cast]
  have a := Rat.mul_le_mul_of_nonneg_left (forward_price (degree T ps z i) h he) (card_nn ps)
  have t := congrArg (fun u ↦ u*((degree T ps z i:Rat)*x^(degree T ps z i))) p
  unfold miss
  split <;> grind

theorem miss_best (ne : ps ≠ []) (h : 1 ≤ y) (he : y ≤ x) (p : card ps*(x-y)=1)
    (ls : List (Bits K)) (us : List K) :
    ∃ j ∈ ps, tariff (miss T ps (j::rs) x) ls us ≤ tariff (miss T ps rs y) ls us := by
  let f := fun j ↦ tariff (miss T ps (j::rs) x) ls us
  obtain ⟨j,hj,m⟩ := Witness.Graph.maximize ps ne (fun l ↦ -f l)
  refine ⟨j,hj,?_⟩
  have u := count_le ps (fun _ ↦ f j) f (fun l hl ↦ by have := m l hl; grind)
  rw [constant] at u
  apply Rat.le_of_mul_le_mul_left _ (card_pos ne)
  apply Rat.le_trans u
  unfold f tariff
  rw [Mass.commute_count,←Mass.scale]
  apply count_le
  intro z _
  rw [Mass.commute_count,←Mass.scale]
  exact count_le _ _ _ (fun i _ ↦ miss_step T ps rs h he p z i)

theorem miss_prefix (ne : ps ≠ []) (ls : List (Bits K)) (us : List K) (b : Nat) :
    ∃ rs : List I, rs.length=b ∧ rs ⊆ ps ∧
      tariff (miss T ps rs (1+(b:Rat)*(card ps)⁻¹)) ls us ≤ card us*card ls := by
  induction b with
  | zero =>
    refine ⟨[],rfl,List.nil_subset _,?_⟩
    have l : (1:Rat)+((0:Nat):Rat)*(card ps)⁻¹=1 := by grind
    have u (x : Bits K) (i : K) : miss T ps [] 1 x i = 1 := by simp [miss,Unseen,opower]
    rw [l]
    have v : miss T ps [] 1 = (fun _ _ ↦ 1) := funext (fun x ↦ funext (u x))
    simp only [tariff,v,constant]
    grind
  | succ b ih =>
    obtain ⟨r,e,sub,h⟩ := ih
    have p := card_pos ne
    have a := Rat.inv_pos.mpr p
    have l : 1 ≤ 1+(b:Rat)*(card ps)⁻¹ := by
      have := Rat.mul_nonneg (Rat.natCast_nonneg (a:=b)) (Rat.le_of_lt a)
      grind
    have u : 1+(b:Rat)*(card ps)⁻¹ ≤ 1+((b+1:Nat):Rat)*(card ps)⁻¹ := by
      rw [Rat.natCast_add]
      grind
    have t : card ps*((1+((b+1:Nat):Rat)*(card ps)⁻¹)-(1+(b:Rat)*(card ps)⁻¹)) = 1 := by
      rw [Rat.natCast_add]
      have := Rat.mul_inv_cancel _ (Rat.ne_of_gt p)
      grind
    obtain ⟨j,hj,z⟩ := miss_best T ps r ne l u t ls us
    exact ⟨j::r,by simp [e],List.cons_subset.mpr ⟨hj,sub⟩,Rat.le_trans z h⟩

theorem miss_base (ne : ps ≠ []) (len : ps.length=A*b) (ls : List (Bits K)) (us : List K) :
    ∃ (rs : List I) (y : Rat), rs.length=b ∧ rs ⊆ ps ∧ 1 ≤ y ∧ 2 ≤ y^A ∧
      tariff (miss T ps rs y) ls us ≤ card us*card ls := by
  obtain ⟨r,e,s,h⟩ := miss_prefix T ps ne ls us b
  have p := card_pos ne
  have t : card ps = (A:Rat)*(b:Rat) := by rw [card,len,Rat.natCast_mul]
  have u : 1 ≤ 1+(b:Rat)*(card ps)⁻¹ := by
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a:=b)) (Rat.le_of_lt (Rat.inv_pos.mpr p))
    grind
  refine ⟨r,_,e,s,u,?_,h⟩
  have l := bernoulli A u
  have z := Rat.mul_inv_cancel _ (Rat.ne_of_gt p)
  rw [t] at z l ⊢
  grind

/-- All future disclosures may keep using the prices obtained at the
end of the prefix. In particular the prefix need not be resampled. -/
theorem miss_tail (base : 1 ≤ y) (large : 2 ≤ y^A)
    (z : Bits K) (i : K) (h : Unseen T rs z i)
    (freq : A*s ≤ degree T ps z i) :
    big s ≤ miss T ps rs y z i := by
  rw [miss,ite_eq_left h]
  have a := pow_mon s (show (0:Rat) ≤ 2 by decide) large
  rw [pow_pow] at a
  exact Rat.le_trans a (raise_le base freq)

end Branching.Program.Information
