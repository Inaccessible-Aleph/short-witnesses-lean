import QThinTrade
import ProbeReadout

/-!
# Sparse-profile precision for the actual Boolean input
-/
open Lean.Grind
namespace Branching.Program.Quartic
open TraceBias TraceBias.Cube Family Branching.Program.Dyadic Readout Rename
variable {N S T k B : Nat} {K Q : Type} {f : Boolean N}

def Sharp (f : Boolean N) : Prop :=
  ∀ {Q : Type} {l k S B T : Nat}, 96 ≤ k → k ≤ 2*l → 2^28*l ≤ 2^k → 0 < B →
    2^(10*l)*(S+Thin.surcharge l*B) ≤ N/5 →
    ∀ (A : Machine (Fin N) Q) (qs : List Q), (∀ q, q ∈ qs) → qs.length ≤ 2^S →
    2*T + 3*k*(N/5) ≤ 6*l*(N/5) →
    -(10*tiny B) ≤ 2*successRate A f T-1 ∧ 2*successRate A f T-1 ≤ 10*tiny B

theorem Sharp.random {I : Type} (tr : Sharp f)
    (hk : 96 ≤ k) (hr : k ≤ 2*l) (hd : 2^28*l ≤ 2^k) (hb : 0 < B)
    (h : 2^(10*l)*(S+Thin.surcharge l*B) ≤ N/5)
    (A : I → Machine (Fin N) Q) (μ : Mass I) (av : IsAverage μ)
    (qs : List Q) (all : ∀ q, q ∈ qs) (size : qs.length ≤ 2^S)
    (time : 2*T + 3*k*(N/5) ≤ 6*l*(N/5)) :
    -(10*tiny B) ≤ 2*(μ fun i ↦ successRate (A i) f T)-1 ∧
    2*(μ fun i ↦ successRate (A i) f T)-1 ≤ 10*tiny B := by
  have up := av.bound (f:=fun i ↦ 2*successRate (A i) f T-1)
    (fun i ↦ (tr hk hr hd hb h (A i) qs all size time).2)
  have lo := μ.mono (fun _ ↦ -(10*tiny B)) (fun i ↦ 2*successRate (A i) f T-1)
    (fun i ↦ (tr hk hr hd hb h (A i) qs all size time).1)
  rw [av.const] at lo
  rw [Mass.sub,Mass.scale,av.one] at up lo
  exact ⟨lo,up⟩

theorem Sharp.observe (tr : Sharp f)
    (hk : 96 ≤ k) (hr : k ≤ 2*l) (hd : 2^28*l ≤ 2^k) (hb : 0 < B)
    (h : 2^(10*l)*(S+Thin.surcharge l*B) ≤ N/5)
    (A : Machine (Fin N) Q) (qs : List Q) (all : ∀ q, q ∈ qs) (size : qs.length ≤ 2^S)
    (time : 2*T + 3*k*(N/5) ≤ 6*l*(N/5)) :
    stateBias A f T qs ≤ 10*tiny B := by
  rw [optimal A f T qs all]
  exact (tr hk hr hd hb h _ qs all size time).2

theorem Sharp.fast (tr : Sharp f)
    (hk : 96 ≤ k) (hr : k ≤ 2*l) (hd : 2^28*l ≤ 2^k) (hb : 0 < B)
    (h : 2^(10*l)*(S+Thin.surcharge l*B) ≤ N/5)
    (A : Machine (Fin N) Q) (qs : List Q) (all : ∀ q, q ∈ qs) (size : qs.length ≤ 2^S)
    (time : 2*T + 3*k*(N/5) ≤ 6*l*(N/5))
    (truth : ∀ x, A.ask (A.run x T A.entry) = none → A.report (A.run x T A.entry) = f x) :
    Readout.fast A T ≤ 10*tiny B := by
  have h₁ := fast_le A f T qs all truth
  have h₂ := tr.observe hk hr hd hb h A qs all size time
  grind


theorem Sharp.bounded (tr : Sharp f)
    (hk : 96 ≤ k) (hr : k ≤ 2*l) (hd : 2^28*l ≤ 2^k) (hb : 0 < B)
    (h : 2^(10*l)*(S+Thin.surcharge l*B) ≤ N/5)
    (A : Machine (Fin N) Q) (qs : List Q) (all : ∀ q, q ∈ qs) (size : qs.length ≤ 2^S)
    (time : 2*T + 3*k*(N/5) ≤ 6*l*(N/5)) (g : Q → Rat) (unit : ∀ q, -1 ≤ g q ∧ g q ≤ 1) :
    -(10*tiny B) ≤ watch A f T g ∧ watch A f T g ≤ 10*tiny B := by
  have a := Readout.bounded A f T qs all g unit
  have b := tr.observe hk hr hd hb h A qs all size time
  grind

variable [Field K] [IsCharP K 2]

theorem chart_sharp (C : Chart N K) (per : ∀ x : K, x^(2^degree N) = x) :
    Sharp C.bit := by
  intro Q l k S B T hk hr hd hb h D qs hq states ht
  have hn : 5 ≤ N := by
    have s := Nat.lt_of_lt_of_le (p2 _) (Thin.base hb h)
    omega
  have u : 3*(N/5) ≤ C.parts.u.length := by rw [C.row_count]; omega
  have a := Thin.trade u C.left_count C.right_count
    per (Nat.le_trans (Nat.div_le_self N 5) (needed N)) (room hn) hk hr hd hb h
    (machine C.point D) qs hq states ht
  rw [bias_success,machine_success (f:=C.point) (fun h ↦ C.inj h) C.parts (List.finRange N) rfl] at a
  exact a

end Branching.Program.Quartic
