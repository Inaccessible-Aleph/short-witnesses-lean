import SparseTableBudget

/-!
# Only a polynomial in the working logarithm multiplies precision
-/
open Lean.Grind
namespace Branching.Program.Quartic.SparseTable
open TraceBias TraceBias.Cube Finite Color Sample Three.Probe Branching.Program.Dyadic
open Branching.Program.Quartic.Probe
open scoped Classical

variable {Q : Type} {n l S B T : Nat}

def surcharge (l : Nat) := 4+(2*l+4)*(18*l+16)

theorem available (h : 2^(10*l)*(S+surcharge l*B) ≤ n) :
    S*2^(2*l) + (3*(2^(2*l)*B)+(2*l+4)*limit (2*l) l B) + B ≤ unitSize n l := by
  have u := p_state h
  have w : B ≤ 2^(2*l)*B := Nat.le_mul_of_pos_left B (p2 _)
  unfold surcharge at u
  unfold limit
  grind

theorem cost_record (hn : 2^(10*l) ≤ n) (hl : 32 ≤ l) (ht : T ≤ 3*l*n)
    (h : 2^(10*l)*(S+surcharge l*B) ≤ n)
    (qs : List Q) (size : qs.length ≤ 2^S) :
    Mass.size (pool qs (3*(2^(2*l)*B)) (2*l) (limit (2*l) l B) T) *
        (2*tiny (128*unitSize n l)) + 2*(4*tiny B) ≤ 10*tiny B := by
  let a := unitSize n l
  let d := S*2^(2*l)+(3*(2^(2*l)*B)+(2*l+4)*limit (2*l) l B)
  let ys := pool qs (3*(2^(2*l)*B)) (2*l) (limit (2*l) l B) T
  have p : ys.length ≤ 2^d*((T+1)^3*(T+1)^3) :=
    (pool_size qs _ T _ (by omega : 2 ≤ 2*l) size).2
  have t := Nat.pow_le_pow_left (time_log hn ht) 3
  have q := Nat.le_trans p (Nat.mul_le_mul_left _ (Nat.mul_le_mul t t))
  rw [← Nat.pow_mul,← Nat.pow_add,← Nat.pow_add] at q
  have y : Mass.size ys ≤ big (d+(10*a*3+10*a*3)) := by
    rw [size_cast,big_cast]
    exact Rat.natCast_le_natCast.mpr q
  have r := Rat.mul_le_mul_of_nonneg_right y (tiny_nn (128*a))
  have u : d+B ≤ a := available h
  have g := Rat.le_trans r (shift_small
    (show d+(10*a*3+10*a*3)+B ≤ 128*a by omega))
  change Mass.size ys * (2*tiny (128*a)) + 2*(4*tiny B) ≤ 10*tiny B
  grind

end Branching.Program.Quartic.SparseTable
