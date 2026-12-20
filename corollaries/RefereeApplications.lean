import ShortFilter
import GrowingWitness
import PaperPrediction

/- Two consequences checked by the reviewer. No edits to the submission. -/
namespace AnonymousAudit
open Branching.Program Branching.Program.Witness Branching.Program.Information
open Branching.Program.Family.Canonical Branching.Program.Review
open Branching.Program.Paper Branching.Program.Readout MeasureTheory
open scoped Classical

/-- Allow arbitrary false positives via long paths. Count only inputs that have
a short false-positive path. The vertex count includes the remaining clock. -/
theorem short_errors {N t S d h m : Nat} {Q : Type} [Fintype Q] (hn : 5 ≤ N)
    (G : Graph (Fin N) Q) (b : Bool) (size : Fintype.card Q * (m+1) ≤ 2^S)
    (quota : ratio t ≤ h) (time : m ≤ t*N)
    (good : ((2:Rat)^d)⁻¹ ≤ probability (G.Short m))
    (err : probability (fun x ↦ G.Short m x ∧ quartic N x ≠ b) ≤
      ((2:Rat)^(N/h))⁻¹) :
    N < tower (1024*h*h) * (d+S+2) := by
  have sz : Fintype.card (Q × Fin (m+1)) ≤ 2^S := by
    rw [Fintype.card_prod,Fintype.card_fin]
    exact size
  have event : (trim G m).Short (t*N) = G.Short m := by
    funext x
    apply propext
    constructor
    · rintro ⟨w,p,f,_⟩
      exact (filter_iff G m x).mp ⟨w,p,f⟩
    · intro hx
      obtain ⟨w,p,f,bud⟩ := (filter_short G m x).mpr hx
      exact ⟨w,p,f,le_trans bud time⟩
  apply growing hn (trim G m) b sz quota
  · rw [event]
    exact good
  · simpa only [filter_iff] using err

/-- Direct finite state-to-seed implication, including equality at the time
cutoff. The state space and the real readout may both depend on the seed. -/
theorem before_cutoff {N S T B : Nat} {I : Type} [MeasurableSpace I]
    {μ : Measure I} [IsProbabilityMeasure μ] {Q : I → Type} [∀ i, Fintype (Q i)]
    (hn : 0 < N) (hb : 0 < B) (A : ∀ i, Machine (Fin N) (Q i))
    (size : ∀ i, Fintype.card (Q i) ≤ 2^S)
    (g : ∀ i, Q i → ℝ) (unit : ∀ i q, |g i q| ≤ 1)
    (cut : 50*T+3*N*(512+7*(N/(S+B)).log2.log2) ≤ 3*N*(N/(S+B)).log2) :
    |∫ i, score (A i) (quartic N) T (g i) ∂μ| ≤ 10*((2:ℝ)^B)⁻¹ := by
  refine mix_bound A (quartic N) g unit (fun i ↦ ?_)
  have bd : stateBias (A i) (quartic N) T Finset.univ.toList ≤ 10*((2:Rat)^B)⁻¹ :=
    le_of_not_gt (fun high ↦ not_lt_of_ge cut (finite_bias hn hb (A i) (size i) high))
  have realBound := (Rat.cast_le (K:=ℝ)).mpr bd
  push_cast at realBound
  exact realBound

#print axioms short_errors
#print axioms before_cutoff
end AnonymousAudit
