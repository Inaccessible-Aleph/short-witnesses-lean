import SparseTableRegain
import SparseTablePrice

/-!
# The three-fiftieths bound with precision added to space
-/
open Lean.Grind
namespace Branching.Program.Quartic.SparseTable
open TraceBias TraceBias.Cube Finite Color Sample Three.Probe Branching.Program.Dyadic
open Branching.Program.Quartic.Probe
open scoped Classical

variable {K Q : Type} {P : Parts K} {n l k S B T m : Nat}

theorem base (hb : 0 < B) (cost : 2^(10*l)*(S+surcharge l*B) ≤ n) :
    2^(10*l) ≤ n := by
  have z : 0 < surcharge l := by unfold surcharge; omega
  have h := Nat.mul_pos z hb
  exact Nat.le_trans (Nat.le_mul_of_pos_right _ (show 0 < S+surcharge l*B by omega)) cost

variable [Field K] [IsCharP K 2]

theorem trade (hu : 3*n ≤ P.u.length) (hy : P.y.length = n) (hz : P.z.length = n)
    (period : ∀ x : K, x^(2^m) = x) (lo : n ≤ 2^m) (hi : 2^m ≤ 16*n)
    (hk : 96 ≤ k) (hr : k ≤ 2*l) (hd : 2^28*l ≤ 2^k)
    (hb : 0 < B) (cost : 2^(10*l)*(S+surcharge l*B) ≤ n)
    (D : Machine K Q) (qs : List Q) (hq : ∀ q, q ∈ qs) (size : qs.length ≤ 2^S)
    (ht : 2*T + 3*k*n ≤ 6*l*n) :
    -(10*tiny B) ≤ bias D P m T ∧ bias D P m T ≤ 10*tiny B := by
  have hn := base hb cost
  have hl : 32 ≤ l := by omega
  have tm : T ≤ 3*l*n := by grind
  have H := make_window hl (by omega : 64 ≤ k) hr tm hn (by omega : 2^26*l*4 ≤ 2^k)
  obtain ⟨ns,np,nt,nc⟩ := schedule T _ (p2 (2*l))
  have u := recover D ns hy hz hu H hk (by rw [nt]; exact ht) np nc period lo hi qs hq B
  rw [nt] at u
  have z := cost_record hn hl tm cost qs size
  exact ⟨Rat.le_trans (by grind) u.1,Rat.le_trans u.2 z⟩

end Branching.Program.Quartic.SparseTable
