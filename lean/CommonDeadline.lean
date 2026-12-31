import ShortWitnesses
import EarlyCoverage

/-! Early coverage with the two input-count denominators expanded. -/
noncomputable section
namespace Branching.Program.WitnessTimeBounds
open Family.Canonical Family.Formula TraceBias Witness Real Filter WitnessEvents
open scoped Classical

theorem earlyTail {a : ℝ → ℝ} (ha : Tendsto a atTop atTop) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ {T : ℕ} {Q : Type} [Fintype Q] (G : Graph (Fin n) Q)
      (b : Bool) (S : ℝ), (T:ℝ) < (n:ℝ) * (√(√(a n)) / log (a n)) / (2:ℝ)^88 →
      (Fintype.card Q:ℝ) ≤ (2:ℝ)^S →
      count (fun x ↦ within G T x ∧ quartic n x ≠ b) ≤ (2:ℝ)^((1-η)*n) →
      (∃ x, quartic n x = b) ∧
      count (fun x ↦ quartic n x = b ∧ within G T x) / (2:ℝ)^n <
        (2:ℝ)^(S + 2 - (n:ℝ)/exp (a n)) ∧
      count (fun x ↦ quartic n x = b ∧ within G T x) / count (fun x ↦ quartic n x = b) <
        (2:ℝ)^(S + 6 - (n:ℝ)/exp (a n)) := by
  filter_upwards [SuperlinearTime.Early.rate_bound ha η hη] with n h
  intro T Q fq G b S t size bad
  obtain ⟨⟨x,hx⟩,v⟩ := h G b S t size bad
  exact ⟨⟨x,in_fiber.mp hx⟩,v⟩

end Branching.Program.WitnessTimeBounds
end

noncomputable section
namespace Branching.Program.SuperlinearTime.Early
open Branching.Program Branching.Program.Witness Branching.Program.Family.Canonical
open Branching.Program.Time Real Filter CutoffEstimates TraceBias
open scoped Classical

/-- Except for the stated fraction, every accepting path meets the real cutoff. -/
theorem everyPath (C α : ℝ) (lo : 0 < α) (hi : α < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ (Q : Type) [Fintype Q] (G : Graph (Fin n) Q) (b : Bool),
      (Fintype.card Q:ℝ) ≤ (n:ℝ)^C → (∀ x, G.Accepts x ↔ quartic n x = b) →
      (fiber n b).Nonempty ∧
      ∀ u : ℝ, u ≤ atRate (exponent ((1+α)/2)) n →
        ((exceptions G b u).card:ℝ) / (fiber n b).card < (2:ℝ)^(-((n:ℝ)^α)) := by
  have grow : Tendsto (exponent ((1+α)/2)) atTop atTop :=
    tendsto_log_atTop.const_mul_atTop (by linarith : 0 < 1-(1+α)/2)
  filter_upwards [eventually_ge_atTop 1,power_fraction 1 C α (by norm_num) lo hi,
    (grow.comp tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop 1)]
    with n hn frac pos
  intro Q fq G b poly exactOn
  change 1 < exponent ((1+α)/2) n at pos
  have t := log_pos pos
  have x : 0 < exponent ((1+α)/2) n := by linarith
  have p : 0 < atRate (exponent ((1+α)/2)) n := by unfold atRate; positivity
  let T := ⌈atRate (exponent ((1+α)/2)) n⌉₊-1
  obtain ⟨below,cut⟩ := strict_integer p
  have err : ((events (fun x ↦ G.Short T x ∧ quartic n x ≠ b)).card:ℝ) ≤
      (2:ℝ)^((1-(1:ℝ))*n) := by
    have empty : events (fun x ↦ G.Short T x ∧ quartic n x ≠ b) = ∅ := by
      ext x
      simp only [events,Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,
        iff_false]
      rintro ⟨⟨w,path,ok,_⟩,bad⟩
      exact bad ((exactOn x).mp ⟨w,path,ok⟩)
    rw [empty,Finset.card_empty,Nat.cast_zero]
    positivity
  obtain ⟨ne,bd⟩ := frac G b below poly err
  refine ⟨ne,?_⟩
  intro u le
  have sub : exceptions G b u ⊆ quick G b T := by
    intro x h
    simp only [exceptions,quick,events,Finset.mem_filter,Finset.mem_univ,true_and] at h ⊢
    refine ⟨h.1,?_⟩
    by_contra bad
    apply h.2
    refine ⟨(exactOn x).mpr h.1,?_⟩
    intro w path ok
    exact le.trans (le_of_not_gt (fun lt ↦ bad ⟨w,path,ok,(cut _).mp lt⟩))
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Finset.card_le_card sub)) (Nat.cast_nonneg _)) bd

end Branching.Program.SuperlinearTime.Early
end
