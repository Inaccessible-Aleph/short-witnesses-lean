import PaperPower
import Mathlib.Data.Fintype.Pi

/-!
# Ordered certificates over a finite product with real marginal probabilities

The induction splits once on the exposed bit. In the free branch each label
retains its heavier section, and labels requiring the exposed bit are deleted.
The ordering hypothesis continues to hold even if two labels keep opposite
sections. This proves the mass inequality without constructing a random mask.
-/

noncomputable section
namespace Branching.Program.Paper.Ordered
open Real Finset
open scoped Classical
variable {K I : Type} [LinearOrder I] {a : ℝ}

structure Product (K : Type) where
  prob : K → Bool → ℝ
  pos : ∀ k b, 0 < prob k b
  total : ∀ k, prob k false + prob k true = 1

abbrev Cell (K : Type) := Finset (K → Bool)
abbrev Cert (K : Type) := K → Option Bool

structure OrderedOn (s : Finset K) (Y : I → Cell K) (c : I → Cert K) : Prop where
  distinct : ∀ i, ∀ x ∈ Y i, ∀ y ∈ Y i, (∀ k ∈ s, x k = y k) → x = y
  agrees : ∀ i, ∀ x ∈ Y i, ∀ k ∈ s, ∀ b, c i k = some b → x k = b
  later : ∀ i j, i < j → ∀ x ∈ Y i, ∀ y ∈ Y j, ∃ k ∈ s, c i k = some (!(y k))

def atom (q : Product K) (s : Finset K) (x : K → Bool) := ∏ k ∈ s, q.prob k (x k)
def volume (q : Product K) (s : Finset K) (Y : Cell K) := ∑ x ∈ Y, atom q s x
def factor (q : Product K) (a : ℝ) (k : K) (e : Option Bool) :=
  match e with
  | none => (1:ℝ)
  | some b => weight a (q.prob k b)
def charge (q : Product K) (a : ℝ) (s : Finset K) (c : Cert K) :=
  ∏ k ∈ s, factor q a k (c k)
def term (q : Product K) (a : ℝ) (s : Finset K) (Y : Cell K) (c : Cert K) :=
  volume q s Y ^ a * charge q a s c

variable (q : Product K) {s : Finset K} {v : K} {Y : I → Cell K} {c : I → Cert K}

theorem atom_pos (s : Finset K) (x : K → Bool) : 0 < atom q s x :=
  prod_pos fun k _ ↦ q.pos k _

theorem vol_nn (s : Finset K) (Y : Cell K) : 0 ≤ volume q s Y :=
  sum_nonneg fun x _ ↦ (atom_pos q s x).le

theorem factor_pos (ha : 0 < a) (ha' : a < 1) (k : K) (e : Option Bool) :
    0 < factor q a k e := by
  have h := pins ha ha' (q.pos k false) (q.pos k true) (q.total k)
  match e with
  | none => exact one_pos
  | some false => exact div_pos h.1 (rpow_pos_of_pos (q.pos k false) a)
  | some true => exact div_pos h.2.1 (rpow_pos_of_pos (q.pos k true) a)

def side (v : K) (b : Bool) (Y : Cell K) := Y.filter fun x ↦ x v = b

theorem split_volume (hv : v ∉ s) (Y : Cell K) :
    volume q (insert v s) Y =
      q.prob v false * volume q s (side v false Y) +
      q.prob v true * volume q s (side v true Y) := by
  unfold volume side
  rw [sum_filter,sum_filter,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  unfold atom
  rw [prod_insert hv]
  cases x v <;> simp

/-- Each active label can retain a different section when the bit is free. -/
theorem restrict {Z : I → Cell K} (o : OrderedOn (insert v s) Y c)
    (sub : ∀ i, Z i ⊆ Y i)
    (constant : ∀ i, ∀ x ∈ Z i, ∀ y ∈ Z i, x v = y v)
    (cross : ∀ i j, ∀ x ∈ Z i, ∀ y ∈ Z j, c i v = none ∨ x v = y v) :
    OrderedOn s Z c := by
  constructor
  · intro i x hx y hy eq
    apply o.distinct i x (sub i hx) y (sub i hy)
    intro k hk
    rcases mem_insert.mp hk with rfl|h
    · exact constant i x hx y hy
    · exact eq _ h
  · exact fun i x hx k hk ↦ o.agrees i x (sub i hx) k (mem_insert_of_mem hk)
  · intro i j lt x hx y hy
    obtain ⟨k,hk,ck⟩ := o.later i j lt x (sub i hx) y (sub j hy)
    rcases mem_insert.mp hk with rfl|h
    · rcases cross i j x hx y hy with z|z
      · simp [z] at ck
      · have d := o.agrees i x (sub i hx) _ hk _ ck
        rw [z] at d
        simp at d
    · exact ⟨k,h,ck⟩

def heavySide (s : Finset K) (v : K) (Y : Cell K) (c : Cert K) :=
  if c v = none then
    if volume q s (side v true Y) ≤ volume q s (side v false Y)
      then side v false Y else side v true Y
  else ∅

theorem heavy_spec {X : Cell K} {d : Cert K} {x : K → Bool}
    (hx : x ∈ heavySide q s v X d) :
    x ∈ X ∧ d v = none ∧
    x v = decide (volume q s (side v false X) < volume q s (side v true X)) := by
  unfold heavySide at hx
  split at hx
  · rename_i ok
    split at hx
    · rename_i h
      exact ⟨(mem_filter.mp hx).1,ok,by simpa [not_lt.mpr h] using (mem_filter.mp hx).2⟩
    · rename_i h
      exact ⟨(mem_filter.mp hx).1,ok,by simpa [lt_of_not_ge h] using (mem_filter.mp hx).2⟩
  · simp at hx

theorem one_step (ha : 0 < a) (ha' : a < 1) (hv : v ∉ s)
    (o : OrderedOn (insert v s) Y c) (i : I) :
    term q a (insert v s) (Y i) (c i) ≤
      pin a (q.prob v false)*term q a s (side v false (Y i)) (c i) +
      pin a (q.prob v true)*term q a s (side v true (Y i)) (c i) +
      (1-pin a (q.prob v false)-pin a (q.prob v true))*
        term q a s (heavySide q s v (Y i) (c i)) (c i) := by
  let u := volume q s (side v false (Y i))
  let w := volume q s (side v true (Y i))
  have hu : 0 ≤ u := vol_nn q _ _
  have hw : 0 ≤ w := vol_nn q _ _
  have noneLeft (b : Bool) (e : c i v = some b) : side v (!b) (Y i) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    have d := o.agrees i x (mem_filter.mp hx).1 v (mem_insert_self ..) b e
    have g : x v = !b := (mem_filter.mp hx).2
    cases b <;> simp_all only [Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false]
  have cp : 0 ≤ charge q a s (c i) :=
    (prod_pos (s:=s) fun k _ ↦ factor_pos q ha ha' k (c i k)).le
  unfold term
  rw [split_volume q hv,show charge q a (insert v s) (c i) =
    factor q a v (c i v) * charge q a s (c i) by unfold charge; rw [prod_insert hv]]
  cases h : c i v with
  | none =>
    have ht : volume q s (heavySide q s v (Y i) (c i)) = max u w := by
      unfold heavySide
      rw [ite_eq_left h]
      split
      · exact (max_eq_left (by assumption : w ≤ u)).symm
      · exact (max_eq_right (le_of_not_ge (by assumption : ¬ w ≤ u))).symm
    rw [ht]
    have r := mul_le_mul_of_nonneg_right (free_case ha ha' (q.pos v false)
      (q.pos v true) (q.total v) hu hw) cp
    simpa only [u,w,factor,one_mul,add_mul,mul_assoc] using r
  | some b =>
    have zero : volume q s ∅ = 0 := by simp [volume]
    have hh : heavySide q s v (Y i) (c i) = ∅ := by simp [heavySide,h]
    rw [hh]
    cases b
    · have z : side v true (Y i) = ∅ := noneLeft false h
      simp only [z,zero,mul_zero,add_zero,zero_rpow ha.ne',zero_mul,factor,← mul_assoc]
      exact le_of_eq (congrArg (fun z ↦ z * charge q a s (c i)) (fixed_case a (q.pos v false) hu))
    · have z : side v false (Y i) = ∅ := noneLeft true h
      simp only [z,zero,mul_zero,zero_add,add_zero,zero_rpow ha.ne',zero_mul,factor,← mul_assoc]
      exact le_of_eq (congrArg (fun z ↦ z * charge q a s (c i)) (fixed_case a (q.pos v true) hw))

/-- The product-measure certificate mass estimate in Section 8. -/
theorem kraft (ha : 0 < a) (ha' : a < 1) (idx : Finset I)
    (o : OrderedOn s Y c) : ∑ i ∈ idx, term q a s (Y i) (c i) ≤ 1 := by
  induction s using Finset.induction_on generalizing Y with
  | empty =>
    have vanish (i : I) (e : ¬(Y i).Nonempty) : term q a ∅ (Y i) (c i) = 0 := by
      simp [term,volume,not_nonempty_iff_eq_empty.mp e,Real.zero_rpow ha.ne']
    by_cases h : ∃ i ∈ idx, (Y i).Nonempty
    · obtain ⟨i,hi,x,hx⟩ := h
      rw [sum_eq_single_of_mem i hi]
      · have r : Y i = {x} := by
          ext y
          exact ⟨fun hy ↦ mem_singleton.mpr (o.distinct i y hy x hx (by simp)),
            fun hy ↦ by rwa [mem_singleton.mp hy]⟩
        simp [r,term,charge,volume,atom]
      · intro j _ ne
        apply vanish
        rintro ⟨y,hy⟩
        rcases lt_or_gt_of_ne ne with lt | gt
        · obtain ⟨k,hk,_⟩ := o.later j i lt y hy x hx
          simp at hk
        · obtain ⟨k,hk,_⟩ := o.later i j gt x hx y hy
          simp at hk
    · push Not at h
      rw [sum_eq_zero (fun i hi ↦ vanish i (by simpa using h i hi))]
      exact zero_le_one
  | @insert v s hv ih =>
    have fixed (b : Bool) : OrderedOn s (fun i ↦ side v b (Y i)) c := by
      apply restrict o (fun _ _ hx ↦ (mem_filter.mp hx).1)
      · exact fun _ _ hx _ hy ↦ (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
      · exact fun _ _ _ hx _ hy ↦ Or.inr ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    have free : OrderedOn s (fun i ↦ heavySide q s v (Y i) (c i)) c := by
      apply restrict o (fun _ _ hx ↦ (heavy_spec q hx).1)
      · exact fun _ _ hx _ hy ↦ (heavy_spec q hx).2.2.trans (heavy_spec q hy).2.2.symm
      · exact fun _ _ _ hx _ _ ↦ Or.inl (heavy_spec q hx).2.1
    have b := pins ha ha' (q.pos v false) (q.pos v true) (q.total v)
    refine (sum_le_sum (s:=idx) fun i _ ↦ one_step q ha ha' hv o i).trans ?_
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum]
    have z := add_le_add (add_le_add (mul_le_mul_of_nonneg_left (ih (fixed false)) b.1.le)
      (mul_le_mul_of_nonneg_left (ih (fixed true)) b.2.1.le))
      (mul_le_mul_of_nonneg_left (ih free) b.2.2)
    exact z.trans (by linarith)

end Branching.Program.Paper.Ordered
