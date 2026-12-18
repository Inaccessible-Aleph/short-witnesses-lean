import TripleLong
import TripleRate

/-!
# A finite tradeoff using the full number of row-sum bits

No summation over state transcripts is needed in the statement.
The machine need not halt before the time at which its answer is inspected.
-/
open Lean.Grind
namespace Branching.Program.Three
open TraceBias TraceBias.Cube Family Branching.Program.Dyadic

variable {N k S B T : Nat} {Q F : Type} {f : Boolean N}

/-- Correlation with a time-capped computation. -/
def Trade (f : Boolean N) : Prop :=
  ∀ {Q : Type} {k S B T : Nat}, 4 ≤ N.log2 → 0 < B →
    2^(194*k+390)*(k+1)*(S+1)*B ≤ side N*width N →
    ∀ (A : Machine (Fin N) Q) (qs : List Q), (∀ q, q ∈ qs) → qs.length ≤ 2^S →
    T ≤ k * (side N * side N) →
    -(4*tiny B) ≤ 2*successRate A f T-1 ∧ 2*successRate A f T-1 ≤ 4*tiny B

theorem Trade.exact (tr : Trade f) (hn : 4 ≤ N.log2)
    (A : Machine (Fin N) Q) (qs : List Q) (all : ∀ q, q ∈ qs) (size : qs.length ≤ 2^S)
    (sol : Computes A f T) (time : T ≤ k*(side N * side N)) :
    side N*width N < 2^(194*k+390)*(k+1)*(S+1)*3 := by
  apply Nat.lt_of_not_le
  intro h
  have a := (tr hn (show 0 < 3 by decide) h A qs all size time).2
  rw [at_time A sol] at a
  exact (by decide +kernel : ¬ (2:Rat)*1-1 ≤ 4*tiny 3) a

theorem Trade.random {I : Type} (tr : Trade f) (hn : 4 ≤ N.log2) (hb : 0 < B)
    (h : 2^(194*k+390)*(k+1)*(S+1)*B ≤ side N*width N)
    (A : I → Machine (Fin N) Q) (μ : Mass I) (av : IsAverage μ)
    (qs : List Q) (all : ∀ q, q ∈ qs) (size : qs.length ≤ 2^S)
    (time : T ≤ k*(side N * side N)) :
    2*(μ fun i ↦ successRate (A i) f T)-1 ≤ 4*tiny B := by
  have r := av.bound (f:=fun i ↦ 2*successRate (A i) f T-1)
    (fun i ↦ (tr hn hb h (A i) qs all size time).2)
  rw [Mass.sub,Mass.scale,av.one] at r
  exact r

variable [Field F] [IsCharP F 2] (D : Deck F) (L : Layout (Fin N) F)

theorem trade_output (length : D.items.length = side N)
    (period : ∀ x : F, x^(2^width N) = x) : Trade (D.out L (width N)) := by
  intro Q k S B T _ hb h A qs all size time
  have r := long_correlation D L (List.finRange N) A List.mem_finRange qs all size
    period (odd_width N) length hb (by rw [length]; exact h)
      (by rw [D.grid_size,length]; exact time)
  rw [signed_eq] at r
  exact r

end Branching.Program.Three
