import RareErrors
import MainResults

/-!
## Finite interfaces used in the manuscript

These applications check explicit target types at elaboration time. They unpack
the short-walk quantifier, the two consistent-path restrictions, the error event,
and the precision inequality. The source definitions of the models remain shared.
-/
namespace Branching.Program.BooleanLowerBounds

open Witness Information Family.Canonical
open scoped Classical

variable {N t S B T h p d : ℕ} {Q : Type} [Fintype Q] {b : Bool}

theorem oneWitness (G : Graph (Fin N) Q) (hn : 5 ≤ N)
    (large : 4 * shortConstant t * (8 * shortConstant t + 4) ≤ N)
    (exactOn : ∀ x, G.Accepts x ↔ quartic N x = b)
    (short : ∀ x, quartic N x = b →
      ∃ w, G.Walk G.source w G.sink ∧ Fits x w ∧ w.length ≤ t * N) :
    2 ^ (N / (4 * shortConstant t)) ≤ Fintype.card Q :=
  MainTheorems.one_short hn large G exactOn short

theorem compatibleReadOnce (G : Graph (Fin N) Q) (hn : 5 ≤ N)
    (large : 4 * shortConstant 1 * (8 * shortConstant 1 + 4) ≤ N)
    (exactOn : ∀ x, G.Accepts x ↔ quartic N x = b)
    (once : ∀ x w, G.Walk G.source w G.sink → Fits x w → (w.map Prod.fst).Nodup) :
    2 ^ (N / (4 * shortConstant 1)) ≤ Fintype.card Q :=
  MainTheorems.weak_once hn large G exactOn once

theorem compatibleLength (G : Graph (Fin N) Q) (hn : 5 ≤ N)
    (large : 4 * shortConstant 1 * (8 * shortConstant 1 + 4) ≤ N)
    (exactOn : ∀ x, G.Accepts x ↔ quartic N x = b)
    (length : ∀ x w, G.Walk G.source w G.sink → Fits x w → w.length ≤ N) :
    2 ^ (N / (4 * shortConstant 1)) ≤ Fintype.card Q :=
  MainTheorems.consistent_length hn large G exactOn length

theorem rareFalsePositives (G : Graph (Fin N) Q) (hn : 5 ≤ N) (space : Fintype.card Q ≤ 2 ^ S)
    (ratioBound : ratio t ≤ h) (slots : p = slotCount h)
    (large : reserve p * reserve p ≤ N / 5)
    (mass : ((2 : Rat) ^ d)⁻¹ ≤ MainTheorems.probability (N := N) (fun x ↦
      ∃ w, G.Walk G.source w G.sink ∧ Fits x w ∧ w.length ≤ t * N))
    (errorMass : MainTheorems.probability (fun x ↦ G.Accepts x ∧ quartic N x ≠ b) ≤
      ((2 : Rat) ^ (N / h))⁻¹) :
    N < 80 * (p + 1) * reserve p * (d + S + 2) :=
  MainTheorems.exponential_error hn G b space ratioBound slots large mass errorMass

theorem predictionTime (M : Machine (Fin N) Q) (hn : 0 < N) (hb : 0 < B) (space : Fintype.card Q ≤ 2 ^ S)
    (adv : 10 * ((2 : Rat) ^ B)⁻¹ <
      Readout.stateBias M (quartic N) T Finset.univ.toList) :
    let L := (N / (S + B)).log2
    3 * N * L < 50 * T + 3 * N * (512 + 7 * L.log2) :=
  MainTheorems.finite_bias hn hb M space adv

end Branching.Program.BooleanLowerBounds
