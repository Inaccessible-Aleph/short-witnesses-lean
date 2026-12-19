import ProbeReadout
import PaperLimits
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# State observers and independent real mixtures

Each seed may have its own state type and real-valued observer. The outer integral
is taken after the uniform input average, so the seed is independent of the input.
-/

noncomputable section
namespace Branching.Program.Paper
open TraceBias TraceBias.Cube Branching.Program.Finite Family Readout
open MeasureTheory Filter
open scoped Classical

variable {N T S B : ℕ} {Q : Type} [Fintype Q]

/-- Real correlation, grouped by final state. An advantage is already weighted by
the probability of reaching that state under the uniform input law. -/
def score (D : Machine (Fin N) Q) (f : Boolean N) (T : ℕ) (g : Q → ℝ) :=
  ((uniqueList (Finset.univ : Finset Q).toList).map fun q ↦
    g q * (advantage D f T q : ℝ)).sum

omit [Fintype Q] in
private theorem sum_bound (a : Q → Rat) (g : Q → ℝ) (unit : ∀ q, |g q| ≤ 1)
    (l : List Q) :
    |(l.map fun q ↦ g q * (a q : ℝ)).sum| ≤
      (Mass.count l (fun q ↦ magnitude (a q)) : ℝ) := by
  induction l with
  | nil => simp [Mass.count_nil]
  | cons q l ih =>
    rw [List.map_cons,List.sum_cons,Mass.count_cons,Rat.cast_add]
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    rw [abs_mul]
    have eq : ((magnitude (a q) : Rat) : ℝ) = |(a q : ℝ)| := by
      unfold magnitude
      split
      · rename_i h
        rw [Rat.cast_neg,abs_of_neg (by exact_mod_cast h : (a q : ℝ) < 0)]
      · rename_i h
        rw [abs_of_nonneg (by exact_mod_cast le_of_not_gt h : (0:ℝ) ≤ a q)]
    rw [eq]
    exact mul_le_of_le_one_left (abs_nonneg _) (unit _)

theorem real_observer (D : Machine (Fin N) Q) (f : Boolean N) (T : ℕ)
    (g : Q → ℝ) (unit : ∀ q, |g q| ≤ 1) :
    |score D f T g| ≤ (stateBias D f T Finset.univ.toList : ℝ) :=
  sum_bound (advantage D f T) g unit _

/-- A real extension of the existing rational observable, with identical normalization. -/
theorem rational_score (D : Machine (Fin N) Q) (f : Boolean N) (T : ℕ)
    (g : Q → Rat) : score D f T (fun q ↦ (g q : ℝ)) = (watch D f T g : ℝ) := by
  rw [by_state D f T Finset.univ.toList (by simp)]
  unfold score
  generalize uniqueList (Finset.univ : Finset Q).toList = l
  induction l with
  | nil => simp [Mass.count_nil]
  | cons q l ih => simp only [List.map_cons,List.sum_cons,Mass.count_cons,
      Rat.cast_add,Rat.cast_mul,ih]

variable {I : Type*} [MeasurableSpace I] {μ : Measure I} [IsProbabilityMeasure μ]
    {Qₛ : I → Type} [∀ i, Fintype (Qₛ i)]

/-- The bound survives an arbitrary probability distribution on seeds. -/
theorem mix_bound (A : ∀ i, Machine (Fin N) (Qₛ i)) (f : Boolean N)
    (g : ∀ i, Qₛ i → ℝ) (unit : ∀ i q, |g i q| ≤ 1) {c : ℝ}
    (h : ∀ i, (stateBias (A i) f T Finset.univ.toList : ℝ) ≤ c) :
    |∫ i, score (A i) f T (g i) ∂μ| ≤ c := by
  have w := norm_integral_le_of_norm_le_const (μ:=μ)
    (f:=fun i ↦ score (A i) f T (g i)) (C:=c)
    (Eventually.of_forall fun i ↦ by
      rw [Real.norm_eq_abs]
      exact (real_observer (A i) f T (g i) (unit i)).trans (h i))
  simpa [Real.norm_eq_abs,Measure.real] using w

/-- At positive advantage some seed exceeds the dyadic threshold. -/
theorem find_seed (A : ∀ i, Machine (Fin N) (Qₛ i)) (f : Boolean N)
    (g : ∀ i, Qₛ i → ℝ) (unit : ∀ i q, |g i q| ≤ 1)
    {δ : ℝ} (pos : 0 < δ) (small : δ ≤ 1)
    (adv : δ ≤ |∫ i, score (A i) f T (g i) ∂μ|) :
    ∃ i, 10*((2:Rat)^precision δ)⁻¹ < stateBias (A i) f T Finset.univ.toList := by
  by_contra! h
  have w := mix_bound (μ:=μ) (T:=T) A f g unit (c:=δ/2) fun i ↦ by
    have z := (Rat.cast_le (K:=ℝ)).mpr (h i)
    push_cast at z
    exact z.trans (precision_bounds pos small).2.1
  linarith

end Branching.Program.Paper
