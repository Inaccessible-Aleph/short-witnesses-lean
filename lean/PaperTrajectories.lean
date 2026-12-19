import PaperScales

/-! Proposition 1, including arbitrary predicates on each local transcript. -/
noncomputable section
namespace Branching.Program.Paper.Transcript
open TraceBias TraceBias.Cube Family Rename Branching.Program.Dyadic
open Branching.Program.Finite Quartic.Thin
open scoped Classical

variable {K J Q : Type} {N l k T S B : ℕ}

/-- Attach every answer, including repeated reads and reads after a failed comparison. -/
def path (R : Tree J Bool) (x : Bits J) :=
  (R.see x).1.map (fun i ↦ (i,x i))

def decorate (f : J → K) (p : List (J × Bool) → Bool) :
    Tree J Bool → List (J × Bool) → Tree K Bool
  | .ret b, w => .ret (b && p w)
  | .ask i a b, w => .ask (f i) (decorate f p a (w ++ [(i,false)]))
      (decorate f p b (w ++ [(i,true)]))

theorem see {f : J → K} (hf : Function.Injective f) (p : List (J × Bool) → Bool)
    (x : Bits J) (R : Tree J Bool) (w : List (J × Bool)) :
    ((decorate f p R w).see (extend f x)) =
      ((R.see x).1.map f, (R.see x).2 && p (w ++ path R x)) := by
  induction R generalizing w with
  | ret b => simp [decorate, Tree.see, path]
  | ask i a b ha hb =>
    cases h : x i <;> simp [decorate,Tree.see,extend_on (f:=f) (fun e ↦ hf e),h,
      ha,hb,path,List.append_assoc]

variable (C : Chart N K)

def accept (R : Tree (Fin N) Bool) (p : List (Fin N × Bool) → Bool)
    (x : Bits (Fin N)) := ((R.see x).1.map C.point, (R.see x).2 && p (path R x))

def redTest (a d : Counts) (v : List K × Bool) :=
  (v.2 && decide (a = summary C.parts v.1)) &&
    decide (threshold C.parts.u.length (d.1+7) ≤ (Parts.free C.parts.u v.1).length)

def blueTest (b d : Counts) (v : List K × Bool) :=
  (v.2 && decide (b = summary C.parts v.1)) &&
    decide (threshold C.parts.y.length (d.2.1+7) ≤ (Parts.free C.parts.y v.1).length ∧
      threshold C.parts.z.length (d.2.2+7) ≤ (Parts.free C.parts.z v.1).length)

def correlation (R H : Tree (Fin N) Bool) (a b : Counts)
    (p q : List (Fin N × Bool) → Bool) :=
  let d := rates (N/5) (addCounts a b)
  law (List.finRange N) fun x ↦
    Leaf.bit (redTest C a d (accept C R p x)) *
      (Leaf.bit (blueTest C b d (accept C H q x)) * Polar.sign (Canonical.quartic N x))

attribute [local instance] Canonical.irr Canonical.charTwo

/-- The two simulations can even be arbitrary adaptive trees. The same public counts
set the low thresholds on the two sides. No condition on consistency is imposed. -/
theorem two_trees (hk : 96 ≤ k) (hr : k ≤ 2*l) (hd : 2^28*l ≤ 2^k)
    (hb : 0 < B) (cost : 2^(2*l)*(S+B) ≤ unitSize (N/5) l)
    (ht : 2*T+3*k*(N/5) ≤ 6*l*(N/5))
    (R H : Tree (Fin N) Bool) (a b : Counts) (ha : allowed T (addCounts a b))
    (p q : List (Fin N × Bool) → Bool) :
    let z := correlation (Canonical.table N) R H a b p q
    let e := tiny (128 * unitSize (N/5) l);
    -e ≤ z ∧ z ≤ e := by
  let n := N/5
  let C := Canonical.table N
  let : Finite (Canonical.K N) :=
    Finite.of_injective (Canonical.ordered N).equivFun (Canonical.ordered N).equivFun.injective
  let := Fintype.ofFinite (Canonical.K N)
  have per (x : Canonical.K N) : x^(2^degree N) = x := by
    rw [←Canonical.order_field N,Nat.card_eq_fintype_card]
    exact FiniteField.pow_card x
  have hn : 2^(10*l) ≤ n := by
    rw [show 10*l=2*l+8*l by omega,Nat.pow_add]
    exact (Nat.le_div_iff_mul_le (p2 _)).mp
      ((Nat.le_mul_of_pos_right _ (by omega : 0 < S+B)).trans cost)
  have hN : 5 ≤ N := by have := lt_of_lt_of_le (p2 _) hn; unfold n at *; omega
  have d : 2^26*l*4 ≤ 2^k := by
    rw [show 2^26*l*4 = 2^28*l by ring]
    exact hd
  have window := make_window (by omega : 32 ≤ l) (by omega : 64 ≤ k) hr
    (show T ≤ 3*l*n by unfold n; grind) hn d
  obtain ⟨L,fit,price⟩ := discounted C.parts C.left_count C.right_count
    (by rw [C.row_count]; omega) window hk ht _ ha
  have w := field_width window.large hn ((Nat.div_le_self N 5).trans (needed N)) (room hN)
  let A := decorate C.point p R []
  let D := decorate C.point q H []
  let rate := rates n (addCounts a b)
  have t := L.trials A D (redTest C a rate) (blueTest C b rate)
    (fun v hv ↦ by rw [fit.1]; exact of_decide_eq_true (Bool.and_eq_true_iff.mp hv).2)
    (fun v hv ↦ by
      rw [Sample.Sizes.enough,fit.2.1,fit.2.2]
      exact of_decide_eq_true (Bool.and_eq_true_iff.mp hv).2) price
  have z := t.bound_term per w.1 w.2 (tiny_nn _)
  rw [show C.parts.all = (List.finRange N).map C.point from rfl,
    law_map (f:=C.point) (fun e ↦ C.inj e)] at z
  simpa only [correlation,A,D,rate,n,Parts.term,Tree.see_logged,
    see C.inj,List.nil_append,accept,Parts.amplitude,Canonical.formula hN,Chart.bit,C] using z

/-- Arbitrary fixed coloring, proposed endpoints, local counts and two full
address/answer predicates. Each tree checks its own endpoints on the whole input cube. -/
theorem one_record (hk : 96 ≤ k) (hr : k ≤ 2*l) (hd : 2^28*l ≤ 2^k)
    (hb : 0 < B) (cost : 2^(2*l)*(S+B) ≤ unitSize (N/5) l)
    (D : Machine (Fin N) Q) (schedule : Plan)
    (ht : 2*duration schedule+3*k*(N/5) ≤ 6*l*(N/5))
    (ends : List Q) (a b : Counts) (ha : allowed (duration schedule) (addCounts a b))
    (p q : List (Fin N × Bool) → Bool) :
    let z := correlation (Canonical.table N) (D.check false schedule D.entry ends)
      (D.check true schedule D.entry ends) a b p q
    let e := tiny (128 * unitSize (N/5) l);
    -e ≤ z ∧ z ≤ e :=
  two_trees hk hr hd hb cost ht _ _ a b ha p q

end Branching.Program.Paper.Transcript
