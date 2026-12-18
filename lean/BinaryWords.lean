import FormulaMachine

/-! Executable operations on binary words. Bit zero is the constant
coefficient. All loops have explicit bounds. The next modules identify
the result with the canonical quotient field and the Boolean formula. -/
namespace Branching.Program.Family.Code

open Formula Finite

def productSteps (a b : Nat) : Nat → Nat
  | 0 => 0
  | i+1 =>
    let z := productSteps a b i
    if b.testBit i then z ^^^ (a <<< i) else z

def product (a b : Nat) := productSteps a b (b.log2+1)

def cancel (b k a : Nat) : Nat :=
  if a.testBit (b.log2+k) then a ^^^ (b <<< k) else a

def reduce (b : Nat) : Nat → Nat → Nat
  | 0, a => a
  | k+1, a => reduce b k (cancel b k a)

def rem (a b : Nat) := reduce b (a.log2+1) a

def candidate (m a : Nat) : Bool :=
  decide (a ≠ 0 ∧ a.log2 = m) &&
  (List.range (2^(m/2+1))).all (fun b ↦ decide (b < 2) || decide (rem a b ≠ 0))

/-- The least accepting code, with the bound as sentinel when none exists. -/
def least (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k+1 =>
    let z := least p k
    if z < k then z else if p k then k else k+1

def modulusCode (m : Nat) := least (candidate m) (2^(m+1))

def times (p a b : Nat) := rem (product a b) p

def squares (p a : Nat) : Nat → Nat
  | 0 => a
  | i+1 =>
    let y := squares p a i
    times p y y

def inverseSteps (p a : Nat) : Nat → Nat
  | 0 => 1
  | i+1 =>
    let y := times p (inverseSteps p a i) a
    times p y y

def inverse (m p a : Nat) :=
  if a = 0 then 0 else inverseSteps p a (m-1)

def traceSteps (p a : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => traceSteps p a i ^^^ squares p a i

def weight (m p i j : Nat) := inverse m p (i ^^^ j)

def coefficient {N : Nat} (m p : Nat) (t : Slot (Fin N)) : Bool :=
  let a := weight m p t.1 t.2.2.1
  let b := weight m p t.1 t.2.2.2
  let j := weight m p t.1 t.2.1
  decide (traceSteps p (times p (times p j (times p a a)) b) m = 1)

def generate (N : Nat) : List (Term (Fin N)) :=
  let m := degree N
  let p := modulusCode m
  (cross (left N) (cross (right N) (cross (rows N) (rows N)))).map
    (fun t ↦ (coefficient m p t,t))

def evaluate (N : Nat) : Boolean N := eval (generate N)

theorem least_le (p : Nat → Bool) (n : Nat) : least p n ≤ n := by
  cases n with
  | zero => exact Nat.le_refl _
  | succ n =>
    rw [least]
    split
    · omega
    · split <;> omega

theorem least_spec (p : Nat → Bool) (n : Nat) (h : least p n < n) :
    p (least p n) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [least] at h ⊢
    split
    · exact ih (by assumption)
    · split
      · assumption
      · split at h
        · contradiction
        · omega

theorem least_min (p : Nat → Bool) (n a : Nat) (ha : a < n) (h : p a = true) :
    least p n ≤ a := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [least]
    by_cases h' : a = n
    · subst a
      rw [h]
      split
      · omega
      · simp
    · have f := ih (by omega)
      split <;> omega

end Branching.Program.Family.Code
