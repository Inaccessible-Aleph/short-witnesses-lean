import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Unary words are strings of successor cells terminated by zero. All recursion
below uses zero, successor, predecessor and Boolean control. -/
noncomputable section
namespace Branching.Program.Paper.Unary

def split : ℕ → ℕ × Bool
  | 0 => (0,false)
  | 1 => (0,true)
  | a+2 => ((split a).1+1,(split a).2)

theorem split_spec (a : ℕ) : split a = (a/2, a.testBit 0) := by
  rw [Nat.testBit_zero]
  induction a using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n ih _ =>
    rw [split,ih,Prod.mk.injEq]
    simp only [decide_eq_decide]
    omega

def copyTwice : ℕ → ℕ
  | 0 => 0
  | a+1 => (copyTwice a).succ.succ

theorem copies (a : ℕ) : copyTwice a = 2*a := by
  induction a with
  | zero => rfl
  | succ a ih => rw [copyTwice,ih]; omega

def bitAt (a : ℕ) : ℕ → Bool
  | 0 => (split a).2
  | i+1 => bitAt (split a).1 i

theorem bitAt_spec (i a : ℕ) : bitAt a i = a.testBit i := by
  induction i generalizing a with
  | zero => simp [bitAt,split_spec]
  | succ i ih => simp [bitAt,split_spec,ih,Nat.testBit_succ]

def logScan : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _+1, 0 | _+1, 1 => 0
  | f+1, a+2 => (logScan f (split (a+2)).1).succ

theorem logScan_spec (a f : ℕ) (h : a ≤ f) : logScan f a = a.log2 := by
  induction f generalizing a with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero h; rfl
  | succ f ih =>
    match a with
    | 0 | 1 => rfl
    | a+2 =>
      rw [logScan,split_spec,Nat.log2_def,ite_eq_left (by omega)]
      exact congrArg Nat.succ (ih _ (by simp; omega))

def shift (a : ℕ) : ℕ → ℕ
  | 0 => a
  | b+1 => copyTwice (shift a b)

theorem shift_spec (a b : ℕ) : shift a b = a * 2^b := by
  induction b with
  | zero => simp [shift]
  | succ b ih => rw [shift,copies,ih,pow_succ]; ring

def merge : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | f+1, a, b =>
    let v := copyTwice (merge f (split a).1 (split b).1)
    if (split a).2 ^^ (split b).2 then v.succ else v

theorem merge_spec (f a b : ℕ) (ha : a ≤ f) (hb : b ≤ f) :
    merge f a b = a ^^^ b := by
  induction f generalizing a b with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero ha
    obtain rfl := Nat.eq_zero_of_le_zero hb
    rfl
  | succ f ih =>
    simp only [merge,split_spec,copies]
    rw [ih _ _ (by omega) (by omega),← Nat.xor_div_two,← Nat.testBit_xor,Nat.testBit_zero]
    split <;> simp_all only [decide_eq_true_eq] <;> omega

theorem merge_bound (f a b : ℕ) (ha : a ≤ f) (hb : b ≤ f) :
    merge f a b ≤ a+b := by
  rw [merge_spec f a b ha hb]
  induction f generalizing a b with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero ha
    obtain rfl := Nat.eq_zero_of_le_zero hb
    decide
  | succ f ih =>
    have c := ih (a/2) (b/2) (by omega) (by omega)
    rw [← Nat.xor_div_two] at c
    have h := Nat.testBit_xor a b 0
    simp only [Nat.testBit_zero] at h
    by_cases e : a%2 = 1
    · omega
    by_cases g : b%2 = 1
    · omega
    have z : (a ^^^ b) % 2 ≠ 1 := by
      intro j
      rw [decide_eq_false e,decide_eq_false g,decide_eq_true j] at h
      contradiction
    omega

/-- Number of cells inspected or emitted by the primitive word scans, allowing
one unit of control work at each call. -/
def mergeWork : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | f+1, a, b =>
    let u := (split a).1
    let v := (split b).1
    8 + a + b + 3*merge f u v + mergeWork f u v

theorem merge_work (f a b : ℕ) (ha : a ≤ f) (hb : b ≤ f) :
    mergeWork f a b ≤ (f+1)*(8+4*(a+b)) := by
  induction f generalizing a b with
  | zero => simp [mergeWork]; omega
  | succ f ih =>
    simp only [mergeWork,split_spec]
    have z := ih (a/2) (b/2) (by omega) (by omega)
    have u := merge_bound f (a/2) (b/2) (by omega) (by omega)
    have m := Nat.mul_le_mul_left (f+1) (show 8+4*(a/2+b/2) ≤ 8+4*(a+b) by omega)
    rw [Nat.add_mul (f+1) 1,one_mul]
    omega

end Branching.Program.Paper.Unary
