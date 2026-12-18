import LayerWeights

/-!
# Joint labels

A list of ordered certificates is an ordered certificate. Its actual
support is contained in the union of the supports on the same input.
-/
namespace Branching.Program.Information

open TraceBias TraceBias.Cube Certificate Logarithm Sample Color Branching.Program.Dyadic
open Witness Witness.Graph
open scoped Classical

variable {K I : Type} {ls : List (Bits K)} {k : Nat}

namespace Test

variable (A B : Test K)

def pair : Test K where
  pick x := A.pick x * B.bound + B.pick x
  bound := A.bound * B.bound
  stamp x i := match A.stamp x i with
    | none => B.stamp x i
    | some e => some e

theorem lex_bound {a b c d : Nat} (h : a < c) (s : b < d) :
    a*d+b < c*d := by
  have u := Nat.mul_le_mul_right d (show a+1 ≤ c from h)
  rw [Nat.add_mul,Nat.one_mul] at u
  omega

theorem pair_eq (v : B.Valid ls) {x y : Bits K} (hx : x ∈ ls) (hy : y ∈ ls) :
    (A.pair B).pick x = (A.pair B).pick y ↔
    A.pick x=A.pick y ∧ B.pick x=B.pick y := by
  change A.pick x * B.bound + B.pick x = A.pick y * B.bound + B.pick y ↔ _
  rcases Nat.lt_trichotomy (A.pick x) (A.pick y) with h|h|h
  · have := lex_bound h (v.small x hx)
    omega
  · rw [h]
    omega
  have := lex_bound h (v.small y hy)
  omega

theorem pair_valid (u : A.Valid ls) (v : B.Valid ls) :
    (A.pair B).Valid ls := by
  refine ⟨fun x hx ↦ lex_bound (u.small x hx) (v.small x hx),?_,?_,?_⟩
  · intro x hx i b e
    simp only [pair] at e
    split at e
    · exact v.correct x hx i b e
    · next a h => exact u.correct x hx i b (by rw [h]; exact e)
  · intro x hx y hy eq
    obtain ⟨a,b⟩ := (pair_eq A B v hx hy).mp eq
    simp only [pair,u.same x hx y hy a,v.same x hx y hy b]
  intro x hx y hy sat
  have s : Satisfies (A.stamp y) x := by
    intro i b e
    exact sat i b (by simp [pair,e])
  have t : Satisfies (B.stamp y) x := by
    intro i b e
    cases h : A.stamp y i with
    | none => exact sat i b (by simp [pair,h,e])
    | some a => exact (s i a h).trans ((u.correct y hy i a h).symm.trans (v.correct y hy i b e))
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (u.order x hx y hy s)) (v.order x hx y hy t)

theorem pair_touch (x : Bits K) (i : K) :
    (A.pair B).touch x i ≤ A.touch x i + B.touch x i := by
  cases h : A.stamp x i <;> cases l : B.stamp x i <;> simp [touch,pair,h,l] <;> grind

end Test

variable (T : I → Test K) (rs : List I)

def totalTouch (x : Bits K) (i : K) := Mass.count rs (fun j ↦ (T j).touch x i)

theorem joint (v : ∀ j ∈ rs, (T j).Valid ls) :
    ∃ J : Test K, J.Valid ls ∧
      (∀ x ∈ ls, ∀ y ∈ ls, J.pick x = J.pick y ↔ Agree T rs x y) ∧
      (∀ x i, J.touch x i ≤ totalTouch T rs x i) := by
  induction rs with
  | nil =>
    let J : Test K := ⟨fun _ ↦ 0,1,fun _ ↦ blank⟩
    refine ⟨J,⟨?_,?_,?_,?_⟩,?_,?_⟩ <;>
      simp [J,Agree,Test.touch,blank,Satisfies,totalTouch,Mass.count_nil]
  | cons j rs ih =>
    obtain ⟨J,h,e,t⟩ := ih (fun l hl ↦ v l (List.mem_cons_of_mem j hl))
    refine ⟨(T j).pair J,Test.pair_valid _ _ (v j List.mem_cons_self) h,?_,?_⟩
    · intro x hx y hy
      rw [Test.pair_eq _ _ h hx hy,e x hx y hy]
      simp [Agree]
    intro x i
    exact Rat.le_trans (Test.pair_touch _ _ x i)
      (sum_mono Rat.le_refl (t x i))

def plain (K : Type) : Profile K 1 where
  f _ _ := 7/10
  pos _ _ := by decide +kernel
  le _ _ := by decide +kernel
  upper _ := by decide +kernel
  lower _ := by decide +kernel

theorem plain_strong (K : Type) : Strong (plain K) := by
  intro i e
  simp only [plain,Profile.pin,Profile.p,Profile.allow]
  decide +kernel

theorem plain_rate (hk : 0 < k) (i : K) (x : Bits K) :
    16*crossBits k (plain K) i x ≤ 17+16*prec k ∧ paid k (plain K) i x ≤ 4 := by
  have pos := (plain_strong K i (x i)).1
  have l : tiny 17 ≤ ((plain K).p i (x i))^16 := by
    change tiny 17 ≤ (((7:Rat)/10)^2)^16
    decide +kernel
  have t := lg_mono hk (tiny_pos 17) l
  rw [lg_tiny hk] at t
  have a := (lg_power hk pos 16).2
  have c : (plain K).p i (x i) ≤ 1 := by change ((7:Rat)/10)^2 ≤ 1; decide +kernel
  have d : tiny 2 ≤ (plain K).pin i (x i) := by
    change tiny 2 ≤ 1-((7:Rat)/10)^1
    decide +kernel
  have b := lg_mono hk pos c
  have e := lg_mono hk (tiny_pos 2) d
  rw [lg_one hk] at b
  rw [lg_tiny hk] at e
  unfold crossBits paid clip cost
  constructor
  · grind
  split <;> grind

theorem plain_total (hk : 0 < k) (xs : List K) (ls : List (Bits K)) :
    16*Test.crossTotal k (plain K) ls xs ≤ card xs*card ls*(17+16*prec k) := by
  unfold Test.crossTotal
  rw [←Mass.scale,Rat.mul_assoc (card xs),←constant]
  apply count_le
  intro i _
  rw [←Mass.scale,←constant]
  exact count_le _ _ _ (fun x _ ↦ (plain_rate hk i x).1)

theorem plain_bound (hk : 0 < k) {J : Test K}
    (t : ∀ x i, J.touch x i ≤ totalTouch T rs x i) (xs : List K) (ls : List (Bits K)) :
    J.expense k (plain K) ls xs ≤ 4*tariff (totalTouch T rs) ls xs := by
  unfold Test.expense tariff
  rw [←Mass.scale]
  apply count_le
  intro x _
  rw [←Mass.scale]
  apply count_le
  intro i _
  have := Rat.mul_le_mul_of_nonneg_left (plain_rate hk i x).2 (J.touch_nn x i)
  have := t x i
  grind

theorem joint_cell {J : Test K}
    (eq : ∀ x ∈ ls, ∀ y ∈ ls, J.pick x = J.pick y ↔ Agree T rs x y)
    (xs : List K) (x : Bits K) (hx : x ∈ ls) :
    cell T rs xs ls x = cell (fun _ : Unit ↦ J) [()] xs ls x := by
  unfold cell fiber
  apply filter_eq
  intro y hy
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,record_eq]
  rw [←eq y hy x hx]
  simp [Agree]

end Branching.Program.Information
