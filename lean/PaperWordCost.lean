import PaperScanTime
import UniformWork

/-! Uniform realization of all nine word operations on unary strings. -/
noncomputable section
namespace Branching.Program.Paper.Unary
open Family Family.Uniform

def bits (n : ℕ) := 4*(logScan n (n-1)+1)
def limit (n : ℕ) := shift 1 (bits n)

theorem bits_eq (n : ℕ) : bits n = width n := by
  rw [bits,logScan_spec _ _ (by omega)]
  rfl

theorem limit_eq (n : ℕ) : limit n = cap n := by
  rw [limit,shift_spec,one_mul,bits_eq,cap]

def primitive (n a b : ℕ) : Op → ℕ
  | .add => a+b
  | .sub => a-b
  | .half => (split a).1
  | .log => logScan a a
  | .xor => merge (limit n) a b
  | .lt => if a < b then 1 else 0
  | .eq => if a = b then 1 else 0
  | .test => digit (bitAt a b)
  | .shift => if b ≤ bits n then shift a b else 0

theorem primitive_eq (n a b : ℕ) (op : Op) (ha : a ≤ cap n) (hb : b ≤ cap n) :
    primitive n a b op = op.doOp n a b := by
  cases op <;> simp only [primitive,Op.doOp,split_spec,logScan_spec a a le_rfl,limit_eq,
    merge_spec _ _ _ ha hb,bitAt_spec,bits_eq,shift_spec,Nat.shiftLeft_eq]

def input (xs : List Bool) (j : ℕ) := digit (xs.getD j false)

theorem input_eq {n : ℕ} (x : Fin n → Bool) (j : ℕ) :
    input (List.ofFn x) j = bit x j := by
  simp only [input,List.getD_eq_getElem?_getD,List.getElem?_ofFn,bit]
  split <;> rfl

/-- Costs count unary-cell scans, copies and control. The number of registers
used at one time depends only on the fixed expression. -/
def scan (n a b : ℕ) : Op → ℕ
  | .log => logWork a a
  | .xor => mergeWork (limit n) a b
  | .test => testWork a b
  | .shift => if b ≤ bits n then shiftWork a b else 1
  | _ => 4*(a+b+1)

def per (n : ℕ) := 64*(cap n+1)^2

theorem scan_bound (n a b : ℕ) (op : Op) (ha : a ≤ cap n) (hb : b ≤ cap n) :
    scan n a b op + 8*(cap n+1) ≤ per n := by
  have m := merge_work (cap n) a b ha hb
  have t := test_work a b
  have l := log_work a a
  have u := Nat.mul_le_mul ha hb
  have p := Nat.mul_le_mul ha ha
  have v := Nat.mul_le_mul_left (cap n) ha
  have w := Nat.mul_le_mul_left (cap n) hb
  unfold per
  cases op <;> simp only [scan,limit_eq] <;> try nlinarith
  split
  · rename_i h
    rw [bits_eq] at h
    have zz : 2^b ≤ cap n := Nat.pow_le_pow_right (by decide) h
    nlinarith [shift_work a b,Nat.mul_le_mul ha zz]
  · nlinarith

theorem setup (n : ℕ) :
    logWork n (n-1) + shiftWork 1 (bits n) + 8*(n+1) ≤ per n := by
  have m := log_work n (n-1)
  have t := shift_work 1 (bits n)
  have a : 2^bits n = cap n := by rw [bits_eq,cap]
  have u : bits n ≤ cap n := a ▸ (Nat.lt_two_pow_self (n:=bits n)).le
  have h := cap_size n
  rw [a] at t
  unfold per
  nlinarith [Nat.mul_le_mul (show n+1 ≤ cap n+1 by omega) (show n-1+7 ≤ cap n+7 by omega)]

end Branching.Program.Paper.Unary
