import QProbeTrade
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

theorem Precision.random {I : Type} (tr : Precision f) (hb : 0 < B)
    (h : 2^(42*k+386)*(S+B) ≤ N/5)
    (A : I → Machine (Fin N) Q) (μ : Mass I) (av : IsAverage μ)
    (qs : List Q) (all : ∀ q, q ∈ qs) (size : qs.length ≤ 2^S)
    (time : T ≤ 3*k*(N/5)) :
    -(8*tiny B) ≤ 2*(μ fun i ↦ successRate (A i) f T)-1 ∧
    2*(μ fun i ↦ successRate (A i) f T)-1 ≤ 8*tiny B := by
  have up := av.bound (f:=fun i ↦ 2*successRate (A i) f T-1)
    (fun i ↦ (tr hb h (A i) qs all size time).2)
  have lo := μ.mono (fun _ ↦ -(8*tiny B)) (fun i ↦ 2*successRate (A i) f T-1)
    (fun i ↦ (tr hb h (A i) qs all size time).1)
  rw [av.const] at lo
  rw [Mass.sub,Mass.scale,av.one] at up lo
  exact ⟨lo,up⟩

theorem Precision.observe (tr : Precision f) (hb : 0 < B)
    (h : 2^(42*k+386)*(S+B) ≤ N/5)
    (A : Machine (Fin N) Q) (qs : List Q) (all : ∀ q, q ∈ qs) (size : qs.length ≤ 2^S)
    (time : T ≤ 3*k*(N/5)) :
    stateBias A f T qs ≤ 8*tiny B := by
  rw [optimal A f T qs all]
  exact (tr hb h _ qs all size time).2

theorem Precision.fast (tr : Precision f) (hb : 0 < B)
    (h : 2^(42*k+386)*(S+B) ≤ N/5)
    (A : Machine (Fin N) Q) (qs : List Q) (all : ∀ q, q ∈ qs) (size : qs.length ≤ 2^S)
    (time : T ≤ 3*k*(N/5))
    (truth : ∀ x, A.ask (A.run x T A.entry) = none → A.report (A.run x T A.entry) = f x) :
    Readout.fast A T ≤ 8*tiny B := by
  have h₁ := fast_le A f T qs all truth
  have h₂ := tr.observe hb h A qs all size time
  grind


theorem Precision.bounded (tr : Precision f) (hb : 0 < B)
    (h : 2^(42*k+386)*(S+B) ≤ N/5)
    (A : Machine (Fin N) Q) (qs : List Q) (all : ∀ q, q ∈ qs) (size : qs.length ≤ 2^S)
    (time : T ≤ 3*k*(N/5)) (g : Q → Rat) (unit : ∀ q, -1 ≤ g q ∧ g q ≤ 1) :
    -(8*tiny B) ≤ watch A f T g ∧ watch A f T g ≤ 8*tiny B := by
  have a := Readout.bounded A f T qs all g unit
  have b := tr.observe hb h A qs all size time
  grind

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
