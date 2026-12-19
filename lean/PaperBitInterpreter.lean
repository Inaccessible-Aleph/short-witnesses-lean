import PaperWordCost

/-! A fixed interpreter with a read-only Boolean input list and unary registers. -/
noncomputable section
namespace Branching.Program.Paper.Unary
open Family Family.Uniform

def run (xs : List Bool) : Expr → Env → ℕ
  | .const k, _ => min k (limit xs.length)
  | .size, _ => xs.length
  | .reg k, r => min (r k) (limit xs.length)
  | .read i, r => input xs (run xs i r)
  | .apply op a b, r =>
    min (primitive xs.length (run xs a r) (run xs b r) op) (limit xs.length)
  | .branch g a b, r => if run xs g r = 0 then run xs b r else run xs a r
  | .loop d c z f, r =>
    fold (run xs z r) (fun i a ↦ run xs f (put r d i a)) (run xs c r)

variable {n : ℕ} (x : Fin n → Bool)

theorem sound (e : Expr) (r : Env) : run (List.ofFn x) e r = e.eval x r := by
  induction e generalizing r with
  | const | size | reg => simp [run,List.length_ofFn,limit_eq,Expr.eval,clip]
  | read i ih => rw [run,ih,input_eq,Expr.eval]
  | apply op a b ha hb =>
    rw [run,List.length_ofFn,limit_eq,ha,hb,
      primitive_eq _ _ _ _ (eval_le ..) (eval_le ..),Expr.eval,clip]
  | branch g a b hg ha hb => rw [run,hg,ha,hb,Expr.eval]
  | loop d c z f hc hz hf =>
    simp only [run,hc,hz,hf,Expr.eval]

def tick (n : ℕ) := 8*(limit n+1)

/-- Charge a scan for each instruction and each loop update. The arguments of
the cost recurrence are the results of the subcomputations, shared as in run. -/
def cost (xs : List Bool) : Expr → Env → ℕ
  | .const _, _ | .size, _ | .reg _, _ => tick xs.length
  | .read i, r => tick xs.length + cost xs i r
  | .apply op a b, r =>
    (scan xs.length (run xs a r) (run xs b r) op + tick xs.length) +
      cost xs a r + cost xs b r
  | .branch g a b, r => tick xs.length + cost xs g r +
      if run xs g r = 0 then cost xs b r else cost xs a r
  | .loop d c z f, r =>
    let acc := fold (run xs z r) (fun i a ↦ run xs f (put r d i a))
    tick xs.length + cost xs c r + cost xs z r +
      total (fun i ↦ tick xs.length + cost xs f (put r d i (acc i))) (run xs c r)

theorem tick_le : tick n ≤ per n := by
  rw [tick,limit_eq,per]
  nlinarith

theorem series (f g : ℕ → ℕ) (h : ∀ i, f i ≤ per n * g i) (j : ℕ) :
    total f j ≤ per n * total g j := by
  induction j with
  | zero => simp [total]
  | succ j ih =>
    rw [total,total,Nat.mul_add]
    exact Nat.add_le_add ih (h j)

theorem cost_bound (e : Expr) (r : Env) :
    cost (List.ofFn x) e r ≤ per n * e.steps x r := by
  induction e generalizing r with
  | const | size | reg => simpa [cost,Expr.steps] using (tick_le (n:=n))
  | read i hi =>
    rw [cost,List.length_ofFn,Expr.steps,Nat.mul_add,Nat.mul_one]
    exact Nat.add_le_add tick_le (hi r)
  | apply op a b ha hb =>
    rw [cost,List.length_ofFn,Expr.steps,Nat.mul_add,Nat.mul_add,Nat.mul_one,sound,sound]
    exact Nat.add_le_add (Nat.add_le_add (by
      rw [tick,limit_eq]
      exact scan_bound _ _ _ _ (eval_le ..) (eval_le ..)) (ha r)) (hb r)
  | branch g a b hg ha hb =>
    rw [cost,List.length_ofFn,Expr.steps,Nat.mul_add,Nat.mul_add,Nat.mul_one,sound]
    exact Nat.add_le_add (Nat.add_le_add tick_le (hg r)) (by split; apply hb; apply ha)
  | loop d c z f hc hz hf =>
    simp only [cost,List.length_ofFn,Expr.steps,sound,Nat.mul_add,Nat.mul_one]
    refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add tick_le (hc r)) (hz r)) ?_
    apply series
    intro i
    rw [Nat.mul_add,Nat.mul_one]
    exact Nat.add_le_add tick_le (hf _)

end Branching.Program.Paper.Unary
