import BinaryWords

/-! A uniform model. A program is one finite syntax tree, independent of N.
Each instruction works on words of logarithmic length. A loop stores its
counter and one accumulator in fixed registers. The sole input operation
reads one Boolean coordinate. -/
namespace Branching.Program.Family.Uniform

abbrev Env := Nat → Nat

def put (r : Env) (d i a : Nat) : Env :=
  fun j ↦ if j = d then i else if j = d+1 then a else r j

def width (N : Nat) := 4*degree N

def cap (N : Nat) := 2^width N

def clip (N a : Nat) := min a (cap N)

def digit (u : Bool) : Nat := if u then 1 else 0

def bit {N : Nat} (x : Fin N → Bool) (j : Nat) : Nat :=
  if h : j < N then digit (x ⟨j,h⟩) else 0

def fold (z : Nat) (f : Nat → Nat → Nat) : Nat → Nat
  | 0 => z
  | i+1 => f i (fold z f i)

inductive Op where
  | add | sub | half | log | xor | lt | eq | test | shift

def Op.doOp (N : Nat) (a b : Nat) : Op → Nat
  | .add => a+b
  | .sub => a-b
  | .half => a/2
  | .log => a.log2
  | .xor => a ^^^ b
  | .lt => if a < b then 1 else 0
  | .eq => if a = b then 1 else 0
  | .test => digit (a.testBit b)
  | .shift => if b ≤ width N then a <<< b else 0

inductive Expr where
  | const (a : Nat)
  | size
  | reg (k : Nat)
  | read (i : Expr)
  | apply (op : Op) (a b : Expr)
  | branch (g u v : Expr)
  | loop (d : Nat) (count init body : Expr)

def Expr.eval {N : Nat} (x : Fin N → Bool) : Expr → Env → Nat
  | .const a, _ => clip N a
  | .size, _ => N
  | .reg k, r => clip N (r k)
  | .read i, r => bit x (i.eval x r)
  | .apply o a b, r => clip N (o.doOp N (a.eval x r) (b.eval x r))
  | .branch g u v, r => if g.eval x r = 0 then v.eval x r else u.eval x r
  | .loop d c z f, r =>
    fold (z.eval x r) (fun i a ↦ f.eval x (put r d i a)) (c.eval x r)

theorem cap_one (N : Nat) : 1 ≤ cap N := Nat.two_pow_pos _

theorem cap_size (N : Nat) : N ≤ cap N :=
  Nat.le_trans (needed N) (Nat.pow_le_pow_right (by decide) (by unfold width; omega))

theorem cap_upper (N : Nat) : cap N ≤ (2*(N+1))^4 := by
  have h : 2^degree N ≤ 2*(N+1) := by
    by_cases a : 2 ≤ N
    · have b := minimal a
      have e : degree N = degree N-1+1 := by unfold degree; omega
      conv => lhs; rw [e,Nat.pow_succ]
      omega
    · have b : N-1 = 0 := by omega
      rw [degree,b]
      change 2 ≤ _
      omega
  rw [cap,width,Nat.mul_comm 4, Nat.pow_mul]
  exact Nat.pow_le_pow_left h _

theorem digit_small (b : Bool) : digit b ≤ 1 := by cases b <;> decide

theorem bit_small {N : Nat} (x : Fin N → Bool) (j : Nat) : bit x j ≤ 1 := by
  unfold bit
  split
  · exact digit_small _
  · exact Nat.zero_le _

theorem eval_le {N : Nat} (x : Fin N → Bool) (e : Expr) (r : Env) :
    e.eval x r ≤ cap N := by
  induction e generalizing r with
  | const | reg | apply => exact Nat.min_le_right _ _
  | size => exact cap_size N
  | read => exact Nat.le_trans (bit_small _ _) (cap_one N)
  | branch g u v _ hu hv =>
    rw [Expr.eval]
    split
    · exact hv _
    · exact hu _
  | loop d c z f _ hz hf =>
    rw [Expr.eval]
    cases c.eval x r with
    | zero => exact hz r
    | succ i => exact hf _

end Branching.Program.Family.Uniform
