import QuarticProbeTrade
import ProbeReadout

/-!
# Precision for one bit, a bounded observation, or correct early halts
-/
open Lean.Grind
namespace Branching.Program.Quartic
open TraceBias TraceBias.Cube Family Branching.Program.Dyadic Readout Rename
variable {N S T k B : Nat} {K Q : Type} {f : Boolean N}

def Precision (f : Boolean N) : Prop :=
  ∀ {Q : Type} {k S B T : Nat}, 0 < B → 2^(42*k+386)*(S+B) ≤ N/5 →
    ∀ (A : Machine (Fin N) Q) (qs : List Q), (∀ q, q ∈ qs) → qs.length ≤ 2^S →
    T ≤ 3*k*(N/5) →
    -(8*tiny B) ≤ 2*successRate A f T-1 ∧ 2*successRate A f T-1 ≤ 8*tiny B

variable [Field K] [IsCharP K 2]

theorem chart_precision (C : Chart N K) (per : ∀ x : K, x^(2^degree N) = x) :
    Precision C.bit := by
  intro Q k S B T hb h D qs hq states ht
  have hn : 5 ≤ N := by
    have s := Nat.lt_of_lt_of_le (Nat.mul_pos (p2 _) (show 0 < S+B by omega)) h
    omega
  have u : 3*(N/5) ≤ C.parts.u.length := by rw [C.row_count]; omega
  have a := Probe.trade u (Nat.le_of_eq C.left_count.symm) (Nat.le_of_eq C.right_count.symm)
    per (Nat.le_trans (Nat.div_le_self N 5) (needed N)) (room hn) hb h
    (machine C.point D) qs hq states ht
  rw [bias_success,machine_success (f:=C.point) (fun h ↦ C.inj h) C.parts (List.finRange N) rfl] at a
  exact a

end Branching.Program.Quartic
