import BoundedLoop

/-! Worst-case instruction count in the bounded loop language. A loop
charges its count and initial-value expressions once, then one tick and
the actual body instructions for every iteration. -/
namespace Branching.Program.Family.Uniform

variable {N : Nat}

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => total f i + f i

theorem total_le {f : Nat → Nat} {b : Nat} (h : ∀ i, f i ≤ b) (j : Nat) :
    total f j ≤ j*b := by
  induction j with
  | zero => simp [total]
  | succ j ih =>
    rw [total,Nat.succ_mul]
    exact Nat.add_le_add ih (h j)

def Expr.steps (x : Fin N → Bool) : Expr → Env → Nat
  | .const _, _ | .size, _ | .reg _, _ => 1
  | .read i, r => 1 + i.steps x r
  | .apply _ a b, r => 1 + a.steps x r + b.steps x r
  | .branch g u v, r =>
    1 + g.steps x r + if g.eval x r = 0 then v.steps x r else u.steps x r
  | .loop d c z f, r =>
    let acc := fold (z.eval x r) (fun i a ↦ f.eval x (put r d i a))
    1 + c.steps x r + z.steps x r +
      total (fun i ↦ 1 + f.steps x (put r d i (acc i))) (c.eval x r)

def Expr.depth : Expr → Nat
  | .const _ | .size | .reg _ => 0
  | .read i => i.depth+1
  | .apply _ a b => max a.depth b.depth + 1
  | .branch g u v => max g.depth (max u.depth v.depth) + 1
  | .loop _ c z f => max c.depth (max z.depth f.depth) + 1

def base (N : Nat) := 2*cap N + 4

theorem base_pos (N : Nat) : 0 < base N := by unfold base; omega

theorem work_add {s t k : Nat} (a : s ≤ base N ^ k) (b : t ≤ base N ^ k) :
    1+s+t ≤ base N ^ (k+1) := by
  rw [Nat.pow_succ]
  have p := Nat.pow_pos (n:=k) (base_pos N)
  have h : 3 ≤ base N := by unfold base; omega
  have w := Nat.mul_le_mul_left (base N ^ k) h
  omega

theorem work_loop {s t u k : Nat} (a : s ≤ base N ^ k) (b : t ≤ base N ^ k)
    (c : u ≤ cap N * (1 + base N ^ k)) : 1+s+t+u ≤ base N ^ (k+1) := by
  rw [Nat.pow_succ,Nat.mul_comm _ (base N)]
  have p := Nat.pow_pos (n:=k) (base_pos N)
  have h := Nat.mul_le_mul_left (cap N) (show 1+base N^k ≤ 2*base N^k by omega)
  rw [Nat.mul_left_comm] at h
  change _ ≤ (2*cap N + 4)*base N^k
  rw [Nat.add_mul,Nat.mul_assoc 2]
  omega

theorem up {s i j : Nat} (a : s ≤ base N ^ i) (h : i ≤ j) : s ≤ base N ^ j :=
  Nat.le_trans a (Nat.pow_le_pow_right (base_pos N) h)

theorem steps_le (x : Fin N → Bool) (e : Expr) (r : Env) :
    e.steps x r ≤ base N ^ e.depth := by
  induction e generalizing r with
  | const | size | reg => exact Nat.le_refl 1
  | read i hi =>
    exact work_add (t:=0) (hi r) (Nat.zero_le _)
  | apply o a b ha hb =>
    exact work_add (up (ha r) (Nat.le_max_left _ _)) (up (hb r) (Nat.le_max_right _ _))
  | branch g u v hg hu hv =>
    rw [Expr.depth,Expr.steps]
    apply work_add (up (hg r) (by omega))
    split
    · exact up (hv r) (by omega)
    · exact up (hu r) (by omega)
  | loop d c z f hc hz hf =>
    rw [Expr.depth,Expr.steps]
    apply work_loop (up (hc r) (by omega)) (up (hz r) (by omega))
    refine Nat.le_trans (total_le (b:=1+base N ^ (max c.depth (max z.depth f.depth))) ?_ _)
      (Nat.mul_le_mul_right _ (eval_le x c r))
    intro i
    exact Nat.add_le_add_left (up (hf _) (by omega)) _

theorem polynomial_steps (x : Fin N → Bool) (e : Expr) (r : Env) :
    e.steps x r ≤ (2*(2*(N+1))^4+4)^e.depth := by
  have h := cap_upper N
  exact Nat.le_trans (steps_le x e r) (Nat.pow_le_pow_left (by unfold base; omega) _)

end Branching.Program.Family.Uniform
