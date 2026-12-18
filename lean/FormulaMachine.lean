import QuarticExpansion

/-! A deterministic state table for any explicit list of quartic terms.
The counter runs backwards. The four bits encode the parity so far, the
partial conjunction, and a two-bit position inside the current monomial. -/
namespace Branching.Program.Family.Formula

open TraceBias Finite
variable {I : Type}

abbrev State (l : List (Term I)) := Fin (l.length+1) × Bool × Bool × Bool × Bool

def start (l : List (Term I)) (k : Nat) (h : k ≤ l.length) (p : Bool) : State l :=
  (⟨k,Nat.lt_succ_of_le h⟩,p,false,false,false)

def action (l : List (Term I)) (k : Fin (l.length+1)) (p d u v : Bool) :
    Option (I × State l × State l) :=
  if h : k.val = 0 then none
  else
    let z := l[k.val-1]'(by omega)
    if u then
      if v then
        some (z.2.2.2.2, start l (k.val-1) (by omega) p,
          start l (k.val-1) (by omega) (p ^^ d))
      else some (z.2.2.2.1,(k,p,false,true,true),(k,p,d,true,true))
    else
      if v then some (z.2.2.1,(k,p,false,true,false),(k,p,d,true,false))
      else some (z.2.1,(k,p,false,false,true),(k,p,z.1,false,true))

def program (l : List (Term I)) : Machine I (State l) where
  entry := start l l.length (Nat.le_refl _) false
  report q := q.2.1
  ask q := action l q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2

theorem step_one (l : List (Term I)) (x : Bits I) (k : Nat)
    (h : k+1 ≤ l.length) (p : Bool) :
    (program l).step x (start l (k+1) h p) =
      (⟨k+1,Nat.lt_succ_of_le h⟩,p,l[k].1 && x l[k].2.1,false,true) := by
  cases e : x l[k].2.1 <;> simp [program,Machine.step,action,start,e]

theorem step_two (l : List (Term I)) (x : Bits I) (k : Nat)
    (h : k+1 ≤ l.length) (p d : Bool) :
    (program l).step x (⟨k+1,Nat.lt_succ_of_le h⟩,p,d,false,true) =
      (⟨k+1,Nat.lt_succ_of_le h⟩,p,d && x l[k].2.2.1,true,false) := by
  cases e : x l[k].2.2.1 <;> simp [program,Machine.step,action,e]

theorem step_three (l : List (Term I)) (x : Bits I) (k : Nat)
    (h : k+1 ≤ l.length) (p d : Bool) :
    (program l).step x (⟨k+1,Nat.lt_succ_of_le h⟩,p,d,true,false) =
      (⟨k+1,Nat.lt_succ_of_le h⟩,p,d && x l[k].2.2.2.1,true,true) := by
  cases e : x l[k].2.2.2.1 <;> simp [program,Machine.step,action,e]

theorem step_four (l : List (Term I)) (x : Bits I) (k : Nat)
    (h : k+1 ≤ l.length) (p d : Bool) :
    (program l).step x (⟨k+1,Nat.lt_succ_of_le h⟩,p,d,true,true) =
      start l k (by omega) (p ^^ (d && x l[k].2.2.2.2)) := by
  cases e : x l[k].2.2.2.2 <;> simp [program,Machine.step,action,e]

theorem term_block (l : List (Term I)) (x : Bits I) (k : Nat)
    (h : k+1 ≤ l.length) (p : Bool) :
    (program l).run x 4 (start l (k+1) h p) =
      start l k (by omega) (p ^^ gate x l[k]) := by
  rw [Machine.run,step_one,Machine.run,step_two,Machine.run,step_three,
    Machine.run,step_four]
  rfl

theorem terms_run (l : List (Term I)) (x : Bits I) (k : Nat)
    (h : k ≤ l.length) (p : Bool) :
    (program l).run x (4*k) (start l k h p) =
      start l 0 (Nat.zero_le _) (p ^^ eval (l.take k) x) := by
  induction k generalizing p with
  | zero =>
    simp [Machine.run,eval,parity]
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm,Machine.run_add,term_block,ih,
      List.take_succ_eq_append_getElem (l:=l) (i:=k) h]
    unfold eval
    rw [parity_append,parity,parity,Bool.xor_false,Bool.xor_assoc,
      Bool.xor_comm (gate x _)]

theorem formula_computes {N : Nat} (l : List (Term (Fin N))) :
    Computes (program l) (eval l) (4*l.length) := by
  intro x
  refine ⟨4*l.length,Nat.le_refl _,?_⟩
  have r : (program l).run x (4*l.length) (program l).entry =
      start l 0 (Nat.zero_le _) (eval l x) := by
    have e := terms_run l x l.length (Nat.le_refl _) false
    rw [List.take_length,Bool.false_xor] at e
    exact e
  rw [r]
  exact ⟨rfl,rfl⟩

def states (l : List (Term I)) : List (State l) :=
  cross (List.finRange (l.length+1)) (cross [false,true]
    (cross [false,true] (cross [false,true] [false,true])))

theorem all_states (l : List (Term I)) : ∀ q : State l, q ∈ states l := by
  rintro ⟨k,p,d,u,v⟩
  simp only [states,mem_cross,List.mem_finRange]
  cases p <;> cases d <;> cases u <;> cases v <;> decide

theorem states_length (l : List (Term I)) :
    (states l).length = (l.length+1)*16 := by
  simp only [states,cross_length,List.length_finRange]
  rfl

end Branching.Program.Family.Formula

namespace Branching.Program.Family.Formula

open Lean.Grind TraceBias

variable {N : Nat} {K : Type} {F : Boolean N}

def Realizes (F : Boolean N) : Prop :=
  ∃ l : List (Term (Fin N)), l.length ≤ N^4 ∧ ∀ x, F x = eval l x

theorem chart_realizes [Field K] [IsCharP K 2] (C : Chart N K)
    (period : ∀ x : K, x^(2^degree N) = x) : Realizes C.bit :=
  ⟨gates C,gate_bound C,bit_formula C period⟩

def Upper (F : Boolean N) : Prop :=
  ∃ (Q : Type) (A : Machine (Fin N) Q) (qs : List Q),
    (∀ q, q ∈ qs) ∧ qs.length ≤ 16*(N^4+1) ∧ Computes A F (4*N^4)

theorem Realizes.upper (h : Realizes F) : Upper F := by
  obtain ⟨l,sz,eq⟩ := h
  refine ⟨State l,program l,states l,all_states l,?_,?_⟩
  · rw [states_length,Nat.mul_comm]
    exact Nat.mul_le_mul_left 16 (Nat.succ_le_succ sz)
  · intro x
    obtain ⟨r,le,stop,out⟩ := formula_computes l x
    exact ⟨r,Nat.le_trans le (Nat.mul_le_mul_left 4 sz),stop,out.trans (eq x).symm⟩

end Branching.Program.Family.Formula
