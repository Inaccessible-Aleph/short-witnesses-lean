import QThinMain
import MainResults
import VertexGrowth

/- Independent corollaries for the two public questions and the uniform-state bound.
   No asymptotic notation or bound on the number of arcs occurs in the conclusions. -/
namespace Branching.Program.Review
open TraceBias Witness Information Family Family.Canonical
open scoped Classical

variable {N t S B T : ℕ} {Q : Type} [Fintype Q] {b : Bool}

/-- The finite graph can use every distinct possible labelled or silent edge. -/
theorem one_short (hN : 5 ≤ N)
    (large : (4*shortConstant t)*(8*shortConstant t+4) ≤ N)
    (G : Graph (Fin N) Q) (exact_on : ∀ x, G.Accepts x ↔ quartic N x = b)
    (one : ∀ x, quartic N x = b →
      ∃ v, G.Walk G.source v G.sink ∧ Fits x v ∧ v.length ≤ t*N) :
    2^(N/(4*shortConstant t)) ≤ Fintype.card Q := by
  let es := (Finset.univ : Finset (Edge (Fin N) Q)).toList
  have cover : Covers G es := by
    intro q l r _
    simp [es]
  have e := edge_bound (b:=b) (t:=t) hN G exact_on one es cover
  apply vertex_growth (shortConstant_pos t) large
  simpa [es, Edge, Fintype.card_prod, Fintype.card_option] using e

/-- Jukna 17.5. Count literal tests, ignoring silent edges, on compatible walks. -/
theorem consistent_length (hN : 5 ≤ N)
    (large : (4*shortConstant 1)*(8*shortConstant 1+4) ≤ N)
    (G : Graph (Fin N) Q) (exact_on : ∀ x, G.Accepts x ↔ quartic N x = b)
    (limit : ∀ x v, G.Walk G.source v G.sink → Fits x v → v.length ≤ N) :
    2^(N/(4*shortConstant 1)) ≤ Fintype.card Q := by
  apply one_short (t:=1) hN large G exact_on
  intro x hx
  obtain ⟨v, w, f⟩ := (exact_on x).mpr hx
  exact ⟨v, w, f, by simpa only [Nat.one_mul] using limit x v w f⟩

/-- Jukna 16.12. There is no condition whatsoever on incompatible walks. -/
theorem weak_once (hN : 5 ≤ N)
    (large : (4*shortConstant 1)*(8*shortConstant 1+4) ≤ N)
    (G : Graph (Fin N) Q) (exact_on : ∀ x, G.Accepts x ↔ quartic N x = b)
    (once : ∀ x v, G.Walk G.source v G.sink → Fits x v → (v.map Prod.fst).Nodup) :
    2^(N/(4*shortConstant 1)) ≤ Fintype.card Q := by
  apply consistent_length hN large G exact_on
  intro x v w f
  have le := (v.map Prod.fst).toFinset.card_le_univ
  simpa only [List.toFinset_card_of_nodup (once x v w f), List.length_map, Fintype.card_fin] using le

/-- Eliminate the abstract precision predicate, state cover, and 'tiny' notation. -/
theorem finite_bias (hn : 0 < N) (hb : 0 < B)
    (A : Machine (Fin N) Q) (size : Fintype.card Q ≤ 2^S)
    (adv : 10*((2 : Rat)^B)⁻¹ < Readout.stateBias A (quartic N) T Finset.univ.toList) :
    let L := (N/(S+B)).log2
    3*N*L < 50*T + 3*N*(512+7*L.log2) := by
  refine Quartic.Direct.lower (S:=S) (B:=B) (T:=T) (f:=quartic N) ?_ hn hb A
    Finset.univ.toList (by simp) (by simpa using size) adv
  rw [←Family.Uniform.output_eq]
  exact Family.Uniform.direct_precision N

#print axioms one_short
#print axioms consistent_length
#print axioms weak_once
#print axioms finite_bias
end Branching.Program.Review
