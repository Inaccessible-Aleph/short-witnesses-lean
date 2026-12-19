import MainResults
import QThinMain
import VertexGrowth
import RareErrors
import PublicClaims

#check Branching.Program.Family.Canonical.edge_bound
#print axioms Branching.Program.Family.Canonical.edge_bound
#check Branching.Program.Family.Canonical.target_B
#print axioms Branching.Program.Family.Canonical.target_B
#check Branching.Program.Family.Canonical.target_B_short
#print axioms Branching.Program.Family.Canonical.target_B_short
#check Branching.Program.Family.Canonical.existential_read
#print axioms Branching.Program.Family.Canonical.existential_read
#check Branching.Program.Family.Canonical.formula
#print axioms Branching.Program.Family.Canonical.formula
#check Branching.Program.Family.Canonical.query_bound
#print axioms Branching.Program.Family.Canonical.query_bound
#check Branching.Program.Family.Uniform.full_scale
#print axioms Branching.Program.Family.Uniform.full_scale
#check Branching.Program.Family.Uniform.direct_precision
#print axioms Branching.Program.Family.Uniform.direct_precision
#check Branching.Program.Family.Uniform.output_eq
#print axioms Branching.Program.Family.Uniform.output_eq
#check Branching.Program.Quartic.Direct.observe
#print axioms Branching.Program.Quartic.Direct.observe
#check Branching.Program.Quartic.Direct.fast
#print axioms Branching.Program.Quartic.Direct.fast
#check Branching.Program.Quartic.Direct.random
#print axioms Branching.Program.Quartic.Direct.random
#check Branching.Program.Quartic.Direct.bounded
#print axioms Branching.Program.Quartic.Direct.bounded
#check Branching.Program.Quartic.Direct.lower
#print axioms Branching.Program.Quartic.Direct.lower
#check Branching.Program.Review.vertex_growth
#print axioms Branching.Program.Review.vertex_growth
#check Branching.Program.Review.one_short
#print axioms Branching.Program.Review.one_short
#check Branching.Program.Review.consistent_length
#print axioms Branching.Program.Review.consistent_length
#check Branching.Program.Review.weak_once
#print axioms Branching.Program.Review.weak_once
#check Branching.Program.Review.finite_bias
#print axioms Branching.Program.Review.finite_bias
#check Branching.Program.Review.few_errors
#print axioms Branching.Program.Review.few_errors
#check Branching.Program.Review.exponential_error
#print axioms Branching.Program.Review.exponential_error

/-!
## Finite interfaces used in the manuscript

These applications check explicit target types at elaboration time. They unpack
the short-walk quantifier, the two consistent-path restrictions, the error event,
and the precision inequality. The source definitions of the models remain shared.
-/
namespace Branching.Program.PaperChecks

open Witness Information Family.Canonical
open scoped Classical

variable {N t S B T h p d : ℕ} {Q : Type} [Fintype Q] {b : Bool}

theorem oneWitness (G : Graph (Fin N) Q) (hn : 5 ≤ N)
    (large : 4 * shortConstant t * (8 * shortConstant t + 4) ≤ N)
    (exactOn : ∀ x, G.Accepts x ↔ quartic N x = b)
    (short : ∀ x, quartic N x = b →
      ∃ w, G.Walk G.source w G.sink ∧ Fits x w ∧ w.length ≤ t * N) :
    2 ^ (N / (4 * shortConstant t)) ≤ Fintype.card Q :=
  Review.one_short hn large G exactOn short

theorem compatibleReadOnce (G : Graph (Fin N) Q) (hn : 5 ≤ N)
    (large : 4 * shortConstant 1 * (8 * shortConstant 1 + 4) ≤ N)
    (exactOn : ∀ x, G.Accepts x ↔ quartic N x = b)
    (once : ∀ x w, G.Walk G.source w G.sink → Fits x w → (w.map Prod.fst).Nodup) :
    2 ^ (N / (4 * shortConstant 1)) ≤ Fintype.card Q :=
  Review.weak_once hn large G exactOn once

theorem compatibleLength (G : Graph (Fin N) Q) (hn : 5 ≤ N)
    (large : 4 * shortConstant 1 * (8 * shortConstant 1 + 4) ≤ N)
    (exactOn : ∀ x, G.Accepts x ↔ quartic N x = b)
    (length : ∀ x w, G.Walk G.source w G.sink → Fits x w → w.length ≤ N) :
    2 ^ (N / (4 * shortConstant 1)) ≤ Fintype.card Q :=
  Review.consistent_length hn large G exactOn length

theorem rareFalsePositives (G : Graph (Fin N) Q) (hn : 5 ≤ N) (space : Fintype.card Q ≤ 2 ^ S)
    (ratioBound : ratio t ≤ h) (slots : p = slotCount h)
    (large : reserve p * reserve p ≤ N / 5)
    (mass : ((2 : Rat) ^ d)⁻¹ ≤ Review.probability (N := N) (fun x ↦
      ∃ w, G.Walk G.source w G.sink ∧ Fits x w ∧ w.length ≤ t * N))
    (errorMass : Review.probability (fun x ↦ G.Accepts x ∧ quartic N x ≠ b) ≤
      ((2 : Rat) ^ (N / h))⁻¹) :
    N < 80 * (p + 1) * reserve p * (d + S + 2) :=
  Review.exponential_error hn G b space ratioBound slots large mass errorMass

theorem predictionTime (M : Machine (Fin N) Q) (hn : 0 < N) (hb : 0 < B) (space : Fintype.card Q ≤ 2 ^ S)
    (adv : 10 * ((2 : Rat) ^ B)⁻¹ <
      Readout.stateBias M (quartic N) T Finset.univ.toList) :
    let L := (N / (S + B)).log2
    3 * N * L < 50 * T + 3 * N * (512 + 7 * L.log2) :=
  Review.finite_bias hn hb M space adv

#check oneWitness
#print axioms oneWitness
#check compatibleReadOnce
#print axioms compatibleReadOnce
#check compatibleLength
#print axioms compatibleLength
#check rareFalsePositives
#print axioms rareFalsePositives
#check predictionTime
#print axioms predictionTime

end Branching.Program.PaperChecks
