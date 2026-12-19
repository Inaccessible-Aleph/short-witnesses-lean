import PaperTrajectories
import PaperAccuracy

/-! Two direct tests of the event definitions in §§5.1–5.2. -/
noncomputable section
namespace Events
open Branching
open Branching.Program Branching.Program.Paper Branching.Program.Paper.Transcript
open TraceBias TraceBias.Cube Family Branching.Program.Finite Quartic.Thin
open Branching.Program.Dyadic
open scoped Classical

variable {N S B k l : ℕ} {Q : Type} (D : Machine (Fin N) Q)

/-- All states, including the initial state and terminal padding. -/
def walk (x : Bits (Fin N)) : ℕ → Q → List Q
  | 0, q => [q]
  | r+1, q => q :: walk x r (D.step x q)

/-- The simulations use the recorded boundaries even after a failed comparison. -/
def states (c : Bool) (x : Bits (Fin N)) : Plan → Q → List Q → List (List Q)
  | j::js, q, u::us =>
    if j.1 = c then walk D x j.2 q :: states c x js u us
    else states c x js u us
  | _, _, _ => []

theorem walk_agree (x y : Bits (Fin N)) (r : ℕ) (q : Q)
    (h : ∀ i ∈ ((D.unroll r q).see x).1, y i = x i) :
    walk D y r q = walk D x r q := by
  induction r generalizing q with
  | zero => rfl
  | succ r ih =>
    rw [walk,walk]
    cases e : D.ask q with
    | none =>
      simp only [Machine.step,e]
      congr 1
      apply ih
      cases r <;> simp [Machine.unroll,e,Tree.see]
    | some z =>
      obtain ⟨i,a,b⟩ := z
      have t := h i (by simp [Machine.unroll,e,Tree.see])
      cases w : x i <;> simp only [Machine.step,e,t,w,Bool.false_eq_true,↓reduceIte] <;>
        congr 1 <;> apply ih <;> intro j hj <;> apply h <;>
        simp [Machine.unroll,e,Tree.see,w,hj]

theorem agree (c : Bool) (x y : Bits (Fin N)) (p : Plan) (q : Q) (us : List Q)
    (h : ∀ i ∈ ((D.check c p q us).see x).1, y i = x i) :
    states D c y p q us = states D c x p q us := by
  induction p generalizing q us with
  | nil => rfl
  | cons j p ih =>
    cases us with
    | nil => rfl
    | cons u us =>
      by_cases e : j.1 = c
      · simp only [Machine.check,e,↓reduceIte,Tree.see_next,Tree.see,List.append_nil] at h
        simp only [states,e,↓reduceIte]
        exact congrArg₂ List.cons
          (walk_agree D x y j.2 q fun i a ↦ h i (List.mem_append_left _ a))
          (ih u us fun i a ↦ h i (List.mem_append_right _ a))
      · simp only [Machine.check,e,↓reduceIte] at h
        simp only [states,e,↓reduceIte]
        exact ih u us h

def completion (v : List (Fin N × Bool)) (i : Fin N) := decide ((i,true) ∈ v)

theorem recover (c : Bool) (x : Bits (Fin N)) (p : Plan) (us : List Q) :
    states D c (completion (path (D.check c p D.entry us) x)) p D.entry us =
      states D c x p D.entry us := by
  apply agree
  intro i hi
  simp [completion,path,hi]

abbrev Predicate (N : ℕ) (Q : Type) := List (List Q) → List (Fin N × Bool) → Bool
def test (p : Plan) (us : List Q) (c : Bool) (P : Predicate N Q)
    (x : Bits (Fin N)) :=
  accept (Canonical.table N) (D.check c p D.entry us)
    (P (states D c x p D.entry us)) x

/-- The two predicates may inspect all intermediate states as well as the two
ordered address and answer logs, each on its own side. -/
theorem record (hk : 96 ≤ k) (hr : k ≤ 2*l) (hd : 2^28*l ≤ 2^k)
    (hb : 0 < B) (cost : 2^(2*l)*(S+B) ≤ unitSize (N/5) l)
    (p : Plan) (ht : 2*duration p+3*k*(N/5) ≤ 6*l*(N/5))
    (us : List Q) (a b : Counts) (ha : allowed (duration p) (addCounts a b))
    (P R : Predicate N Q) :
    let C := Canonical.table N
    let d := rates (N/5) (addCounts a b)
    let t := law (List.finRange N) fun x ↦
      Leaf.bit (redTest C a d (test D p us false P x)) *
        (Leaf.bit (blueTest C b d (test D p us true R x)) * Polar.sign (Canonical.quartic N x))
    let e := tiny (128 * unitSize (N/5) l);
    -e ≤ t ∧ t ≤ e := by
  let lift (c : Bool) (F : Predicate N Q) (v : List (Fin N × Bool)) :=
    F (states D c (completion v) p D.entry us) v
  have eq (c : Bool) (F : Predicate N Q) (x : Bits (Fin N)) :
      test D p us c F x =
        accept (Canonical.table N) (D.check c p D.entry us) (lift c F) x := by
    simp only [test,accept,lift,recover]
  simpa only [eq,Transcript.correlation] using one_record hk hr hd hb cost D p ht us a b ha
    (lift false P) (lift true R)

open Read Real Finset
variable {I K : Type} (u v w : Finset I) (ls : List K) (log : K → List I)

def failure (n j : ℕ) (y : K → Bool) :=
  misses u ls log true y < ((u.card/2^(redExp n (charges u ls log)+j):ℕ):ℝ) ∨
  misses v ls log false y < ((v.card/2^(blueExp n (charges v ls log)+j):ℕ):ℝ) ∨
  misses w ls log false y < ((w.card/2^(blueExp n (charges w ls log)+j):ℕ):ℝ)

theorem cut (a e : ℕ) :
    ((a/2^(e+9):ℕ):ℝ) ≤ ((a/2^(e+2):ℕ):ℝ) := by
  exact_mod_cast Nat.div_le_div_left
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : e+2 ≤ e+9)) (by positivity) (a:=a)

/-- Equation (8), with both floors, on the same product space. -/
theorem both {n T : ℕ} (nd : ls.Nodup)
    (uv : Disjoint u v) (uw : Disjoint u w) (vw : Disjoint v w)
    (hu : 3*n ≤ u.card) (hv : v.card = n) (hw : w.card = n)
    (hk : 96 ≤ k) (hr : k ≤ 2*l) (hd : 2^28*l ≤ 2^k) (hn : 2^(10*l) ≤ n)
    (time : 2*T+3*k*n ≤ 6*l*n)
    (total_length : ∑ j ∈ ls.toFinset, (log j).length ≤ T)
    (lengths : ∀ j ∈ ls, (log j).length ≤ T/2^(2*l)+1) :
    let err := 3*exp (-(1/2-exp (-1))*((2:ℝ)^(k-20)/l))
    prob ls (failure u v w ls log n 9) ≤ prob ls (failure u v w ls log n 2) ∧
      prob ls (failure u v w ls log n 2) ≤ err ∧ err < 3/16 := by
  refine ⟨?_,coloring ls log nd u v w uv uw vw hu hv hw hk hr hd hn time total_length lengths,
    (accuracy hk (by omega) hd).2⟩
  apply Read.mono
  intro y
  have sub : failure u v w ls log n 9 y → failure u v w ls log n 2 y :=
    Or.imp (fun h ↦ lt_of_lt_of_le h (cut ..))
      (Or.imp (fun h ↦ lt_of_lt_of_le h (cut ..)) (fun h ↦ lt_of_lt_of_le h (cut ..)))
  split_ifs <;> first | norm_num; tauto | norm_num

end Events

#check Events.recover
#print axioms Events.recover
#check Events.record
#print axioms Events.record
#check Events.both
#print axioms Events.both
