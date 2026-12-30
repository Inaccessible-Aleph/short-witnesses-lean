import TapeLoops

namespace Branching.Program.TuringSimulation

variable {X : Type} {W : World X} {f g : X → ℕ}

def P.add (p : P W f) (q : P W g) : P W (fun x ↦ f x + g x) := by
  obtain ⟨a,ha⟩ := p.small
  obtain ⟨b,hb⟩ := q.small
  let A (x : X) (i : ℕ) := f x + i
  have bd : Bounded W g A := ⟨a+b,fun x _ h ↦ Nat.add_le_add (ha x) (h.trans (hb x))⟩
  exact cycle q p bd fun m hm ↦ (acc hm bd).succ

def P.sub (p : P W f) (q : P W g) : P W (fun x ↦ f x - g x) := by
  obtain ⟨a,ha⟩ := p.small
  let A (x : X) (i : ℕ) := f x - i
  have bd : Bounded W g A := ⟨a,fun x _ _ ↦ (Nat.sub_le _ _).trans (ha x)⟩
  exact cycle q p bd fun m hm ↦ (acc hm bd).pred.eq fun _ ↦ Nat.sub_sub ..

def P.min (p : P W f) (q : P W g) : P W (fun x ↦ Min.min (f x) (g x)) :=
  ((p.sub q).branch p q).eq fun x ↦ by split <;> omega

def P.lt (p : P W f) (q : P W g) :
    P W (fun x ↦ if f x < g x then 1 else 0) :=
  ((q.sub p).branch (zero W) (constant W 1)).eq fun _ ↦ by split_ifs <;> omega

def P.equal (p : P W f) (q : P W g) :
    P W (fun x ↦ if f x = g x then 1 else 0) :=
  (((q.sub p).add (p.sub q)).branch (constant W 1) (zero W)).eq
    fun _ ↦ by split_ifs <;> omega

def P.parity (p : P W f) : P W (fun x ↦ f x % 2) := by
  let A (_ : X) (i : ℕ) := i % 2
  have bd : Bounded W f A := ⟨1,fun _ i _ ↦ show i%2 ≤ 1 by omega⟩
  refine cycle (A:=A) (c:=f) p (zero W) bd fun m hm ↦ ?_
  exact ((acc hm bd).branch (constant _ 1) (zero _)).eq fun q ↦ by
    unfold A
    split <;> omega

def P.half (p : P W f) : P W (fun x ↦ f x / 2) := by
  obtain ⟨a,ha⟩ := p.small
  let A (_ : X) (i : ℕ) := i / 2
  have bd : Bounded W f A := ⟨a,fun x i h ↦ (Nat.div_le_self i 2).trans (h.trans (ha x))⟩
  refine cycle (A:=A) (c:=f) p (zero W) bd fun m hm ↦ ?_
  have h := acc hm bd
  exact ((index p).parity.branch h h.succ).eq fun q ↦ by unfold A; split <;> omega

def P.shr (p : P W f) (q : P W g) : P W (fun x ↦ f x >>> g x) := by
  obtain ⟨a,ha⟩ := p.small
  let A (x : X) (i : ℕ) := f x >>> i
  have bd : Bounded W g A := ⟨a,fun x i _ ↦ by
    unfold A; rw [Nat.shiftRight_eq_div_pow]; exact (Nat.div_le_self ..).trans (ha x)⟩
  refine cycle (A:=A) (c:=g) q (p.eq fun _ ↦ by simp [A]) bd fun m hm ↦ ?_
  exact (acc hm bd).half.eq fun _ ↦ by
    unfold A
    rw [Nat.shiftRight_add,Nat.shiftRight_eq_div_pow _ 1,pow_one]

def P.bit (p : P W f) (q : P W g) :
    P W (fun x ↦ if (f x).testBit (g x) then 1 else 0) := by
  apply (p.shr q).parity.eq
  intro x
  have e := Nat.testBit_shiftRight (i:=g x) (j:=0) (f x)
  rw [Nat.testBit_zero] at e
  rw [Nat.add_zero] at e
  rw [←e]
  simp only [decide_eq_true_eq]
  split <;> omega

end Branching.Program.TuringSimulation
