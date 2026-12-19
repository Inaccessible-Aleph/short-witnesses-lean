import PaperUnary

noncomputable section
namespace Branching.Program.Paper.Unary

def shiftWork (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => shiftWork a i + 3*shift a i + 3

theorem shift_work (a i : ℕ) :
    shiftWork a i ≤ 1 + 3*i + 3*a*2^i := by
  induction i with
  | zero => simp [shiftWork]
  | succ i ih =>
    rw [shiftWork,shift_spec,pow_succ]
    nlinarith

def logWork : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _+1, 0 | _+1, 1 => 2
  | f+1, a+2 => a+7+logWork f (split (a+2)).1

theorem log_work (f a : ℕ) : logWork f a ≤ (f+1)*(a+7) := by
  induction f generalizing a with
  | zero => simp [logWork]
  | succ f ih =>
    rw [Nat.add_mul (f+1) 1,one_mul]
    match a with
    | 0 | 1 => rw [logWork]; omega
    | a+2 =>
      simp only [logWork,split_spec]
      have z := ih ((a+2)/2)
      have w := Nat.mul_le_mul_left (f+1) (show (a+2)/2+7 ≤ a+2+7 by omega)
      omega

def testWork (a : ℕ) : ℕ → ℕ
  | 0 => a+3
  | b+1 => a+4+testWork (split a).1 b

theorem test_work (a b : ℕ) : testWork a b ≤ (b+1)*(a+4) := by
  induction b generalizing a with
  | zero => simp [testWork]
  | succ b ih =>
    simp only [testWork,split_spec]
    rw [Nat.add_mul (b+1) 1,one_mul]
    have z := ih (a/2)
    have h := Nat.mul_le_mul_left (b+1) (show a/2+4 ≤ a+4 by omega)
    omega

end Branching.Program.Paper.Unary
