import TapeWords
import BoundedLoop

/-! A compiler for the register syntax. The generated code, its polynomial
budget and its correctness proof are separate fields of the result. -/
namespace Branching.Program.TuringSimulation
open Family Family.Uniform

variable {X : Type} {W : World X} {f g : X → ℕ}

def word (W : World X) : P W (fun x ↦ width (W.input x).n) :=
  (length W).pred.log.succ.double.double.eq fun x ↦ by
    unfold width degree
    omega

def ceiling : Budget :=
  let u := 2*(size+1)
  (u*u)*(u*u)

theorem ceiling_ok (n : ℕ) : cap n ≤ ceiling n := by
  refine (cap_upper n).trans ?_
  simp only [ceiling,mul_val,val2,add_val,size_val,val1]
  exact le_of_eq (by ring)

def limit (W : World X) : P W (fun x ↦ cap (W.input x).n) :=
  ((constant W 1).timesPow (word W) ⟨ceiling,fun x ↦ by
    simp only [one_mul]
    exact ceiling_ok _⟩).eq (fun _ ↦ one_mul _)

def P.clipWord (p : P W f) : P W (fun x ↦ clip (W.input x).n (f x)) :=
  p.min (limit W)

def leftShift (p : P W f) (q : P W g) :
    P W (fun x ↦ if g x ≤ width (W.input x).n then f x <<< g x else 0) := by
  obtain ⟨d,hd⟩ := p.small
  have bounded := q.min (word W)
  have scaled := p.timesPow bounded ⟨d*ceiling,fun x ↦
    Nat.mul_le_mul (hd x) ((Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.min_le_right _ _)).trans (ceiling_ok _))⟩
  apply (((word W).lt q).branch scaled (zero W)).eq
  intro x
  by_cases h : g x ≤ width (W.input x).n
  · simp [Nat.not_lt.mpr h,h,Nat.shiftLeft_eq]
  · simp [Nat.lt_of_not_ge h,h]

def primitive (p : P W f) (q : P W g) : (o : Op) →
    P W (fun x ↦ o.doOp (W.input x).n (f x) (g x))
  | .add => p.add q
  | .sub => p.sub q
  | .half => p.half
  | .log => p.log
  | .xor => p.xor q
  | .lt => p.lt q
  | .eq => p.equal q
  | .test => p.bit q
  | .shift => leftShift p q

theorem value_eq (w : Input) (i : ℕ) : value w i = bit w.x i := by
  unfold value Input.cell bit
  split <;> rfl

abbrev Registers (W : World X) (r : X → Env) :=
  ∀ j : ℕ, P W (fun x ↦ clip (W.input x).n (r x j))

abbrev meaning (W : World X) (r : X → Env) (e : Expr) (x : X) :=
  e.eval (W.input x).x (r x)

def registers {c : X → ℕ} {A : X → ℕ → ℕ} {r : X → Env}
    (d : ℕ) (regs : Registers W r) (pc : P W c) (bd : Bounded W c A)
    (m : ℕ) (hm : W.base ≤ m) : Registers (stage W c A m)
      (fun q ↦ Uniform.put (r q.x) d q.i (A q.x q.i)) := by
  intro j
  by_cases a : j = d
  · exact (index pc).clipWord.eq fun _ ↦ by simp [Uniform.put,a]
  by_cases b : j = d+1
  · exact (acc hm bd).clipWord.eq fun _ ↦ by simp [Uniform.put,b]
  · exact ((regs j).lift (stage_ext hm)).eq fun _ ↦ by simp [stage,Uniform.put,a,b]

def compile : (e : Expr) → {Y : Type} → (V : World Y) → (r : Y → Env) →
    Registers V r → P V (meaning V r e)
  | .const k, _, V, _, _ => (constant V k).clipWord
  | .size, _, V, _, _ => length V
  | .reg j, _, _, _, regs => regs j
  | .read i, _, V, r, regs => (compile i V r regs).read.eq fun _ ↦ value_eq _ _
  | .apply op a b, _, V, r, regs =>
    (primitive (compile a V r regs) (compile b V r regs) op).clipWord
  | .branch g a b, _, V, r, regs =>
    (compile g V r regs).branch (compile b V r regs) (compile a V r regs)
  | .loop d c z f, Y, V, r, regs => by
    let count := meaning V r c
    let A (x : Y) := fold (meaning V r z x)
      (fun i a ↦ f.eval (V.input x).x (Uniform.put (r x) d i a))
    have bd : Bounded V count A := by
      refine ⟨ceiling,fun x i _ ↦ ?_⟩
      cases i with
      | zero => exact (eval_le _ z _).trans (ceiling_ok _)
      | succ i => exact (eval_le _ f _).trans (ceiling_ok _)
    have pc := compile c V r regs
    refine cycle (c:=count) (A:=A) pc (compile z V r regs) bd ?_
    intro m hm
    exact compile f (stage V count A m) _ (registers d regs pc bd m hm)
termination_by structural e => e

end Branching.Program.TuringSimulation
