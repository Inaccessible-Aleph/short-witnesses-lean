import SparseTableTime

/-! Bounds with no auxiliary parameters for any observation. -/
open Lean.Grind
namespace Branching.Program.Quartic
open TraceBias TraceBias.Cube Family Branching.Program.Dyadic Readout Rename
variable {N S T B : Nat} {Q : Type} {f : Boolean N}

def Direct (f : Boolean N) : Prop :=
  ∀ {Q : Type} {S B T : Nat}, 0 < N → 0 < B → SparseTable.early N S B T →
    ∀ (A : Machine (Fin N) Q) (qs : List Q), (∀ q, q ∈ qs) → qs.length ≤ 2^S →
    -(10*tiny B) ≤ 2*successRate A f T-1 ∧ 2*successRate A f T-1 ≤ 10*tiny B

theorem Sharp.direct (t : Sharp f) : Direct f := by
  intro Q S B T hn hb h D qs hq states
  obtain ⟨l,k,hk,hr,hd,hc,ht⟩ := SparseTable.choose_time hn hb h
  exact t hk hr hd hb hc D qs hq states ht

theorem Direct.observe (tr : Direct f)
    (hn : 0 < N) (hb : 0 < B)
    (h : SparseTable.early N S B T)
    (A : Machine (Fin N) Q) (qs : List Q) (all : ∀ q, q ∈ qs) (size : qs.length ≤ 2^S) :
    stateBias A f T qs ≤ 10*tiny B := by
  rw [optimal A f T qs all]
  exact (tr hn hb h _ qs all size).2

theorem Direct.fast (tr : Direct f)
    (hn : 0 < N) (hb : 0 < B)
    (h : SparseTable.early N S B T)
    (A : Machine (Fin N) Q) (qs : List Q) (all : ∀ q, q ∈ qs) (size : qs.length ≤ 2^S)
    (truth : ∀ x, A.ask (A.run x T A.entry) = none → A.report (A.run x T A.entry) = f x) :
    Readout.fast A T ≤ 10*tiny B := by
  have h₁ := fast_le A f T qs all truth
  have h₂ := tr.observe hn hb h A qs all size
  grind

theorem Direct.lower (tr : Direct f) (hn : 0 < N) (hb : 0 < B)
    (A : Machine (Fin N) Q) (qs : List Q) (all : ∀ q, q ∈ qs) (size : qs.length ≤ 2^S)
    (adv : 10*tiny B < stateBias A f T qs) :
    let L := logRatio N (S+B)
    3*N*L < 50*T + 3*N*(512+7*L.log2) := by
  apply Nat.lt_of_not_ge
  intro e
  exact Rat.not_le.mpr adv (tr.observe hn hb e A qs all size)

end Branching.Program.Quartic
