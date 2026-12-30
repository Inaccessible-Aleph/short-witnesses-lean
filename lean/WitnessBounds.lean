import FiniteInterval
import PowerLowerBound
import UnitVectorThreshold
import EqualMarginal
import CertificateSeparation

/- Cutoff, witness and prediction bounds with expanded hypotheses. -/
noncomputable section
namespace Branching.Program.WitnessBounds
open Branching.Program ShortWitness
open Family.Canonical Family.Formula TraceBias Witness Real Filter Finset
open scoped Classical

variable {I V : Type}

def short (G : Graph I V) (T : ℕ) (z : I → Bool) :=
  ∃ l : List (I × Bool), G.Walk G.source l G.sink ∧
    (∀ d ∈ l, z d.1 = d.2) ∧ l.length ≤ T
def mass {n : ℕ} (P : (Fin n → Bool) → Prop) : ℝ := (univ.filter P).card
def ratio {n : ℕ} (S : ℝ) (L : Finset (Fin n → Bool)) :=
  n / (S + ((n:ℝ)-logb 2 L.card) + 2)

theorem atCutoff (η : ℝ) (hp : 0 < η) :
    ∃ R : ℝ, ∀ {n T : ℕ} {Q : Type} [Fintype Q] (G : Graph (Fin n) Q) (b : Bool) (S : ℝ),
      (Fintype.card Q : ℝ) ≤ (2:ℝ)^S →
      mass (fun x ↦ short G T x ∧ quartic n x ≠ b) ≤ (2:ℝ)^((1-η)*n) →
      ∀ L : Finset (Fin n → Bool), L.Nonempty →
      (∀ x ∈ L, quartic n x = b ∧ short G T x) → R ≤ ratio S L →
      (n:ℝ) * (√(log (log (ratio S L))) / log (log (log (ratio S L)))) / (2:ℝ)^45 ≤ T :=
  WitnessTimeBounds.time_lower_bound η hp

theorem bothTails {a : ℝ → ℝ} (ha : Tendsto a atTop atTop) (η : ℝ) (hp : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ {T : ℕ} {Q : Type} [Fintype Q] (G : Graph (Fin n) Q)
      (b : Bool) (S : ℝ), (T:ℝ) < (n:ℝ) * (√(a n) / log (a n)) / (2:ℝ)^47 →
      (Fintype.card Q:ℝ) ≤ (2:ℝ)^S →
      mass (fun x ↦ short G T x ∧ quartic n x ≠ b) ≤ (2:ℝ)^((1-η)*n) →
      (∃ x, quartic n x = b) ∧
      mass (fun x ↦ quartic n x = b ∧ short G T x) / (2:ℝ)^n <
        (2:ℝ)^(S + 2 - (n:ℝ)/exp (exp (a n / 4))) ∧
      mass (fun x ↦ quartic n x = b ∧ short G T x) / mass (fun x ↦ quartic n x = b) <
        (2:ℝ)^(S + 6 - (n:ℝ)/exp (exp (a n / 4))) :=
  WitnessTimeBounds.joint_tail_bounds ha η hp

theorem state {n B S T : ℕ} [Fintype V] (hn : 0 < n) (hb : 0 < B)
    (A : Machine (Fin n) V) (size : Fintype.card V ≤ 2^S)
    (adv : 10*((2 : Rat)^B)⁻¹ < Readout.stateBias A (quartic n) T univ.toList) :
    let L := (n/(S+B)).log2
    3*n*L < 50*T + 3*n*(512+7*L.log2) :=
  MainTheorems.finite_bias hn hb A size adv

section Grid
open ClockEntropy ClockEntropy.EqualMarginal
variable {n p H : ℕ} (M : Model n p)

def extremes (u : 0 < M.U.card) : Law M where
  weight D := (if D = ∅ then 1/2 else 0) + (if D = M.U then 1/2 else 0)
  nn _ _ := by split_ifs <;> norm_num
  mass := by rw [sum_add_distrib]; simp; norm_num
  t := 1/2
  tp := by norm_num
  un := u
  common k hk := by
    calc
      _ = ∑ D ∈ M.U.powerset, if D = M.U then (1:ℝ)/2 else 0 := by
        apply sum_congr rfl
        intro D _
        by_cases he : k ∈ D
        · have ne : D ≠ ∅ := by intro e; rw [e] at he; simp at he
          simp [he,ne]
        · have ne : D ≠ M.U := fun h ↦ he (by rw [h]; exact hk)
          simp [he,ne]
      _ = _ := by simp

theorem mesh (μ : Law M) (big : 2^360 ≤ H) (z : ℝ) (pos : 0 < z) (sm : z ≤ 1/2)
    (slack : 66*z ≤ exp (-(8*(distance H : ℝ)^2))/128)
    (cost : ∀ x ∈ M.X,
      ((∑ i, (univ.filter fun v ↦ (M.c i (M.f i x) v).isSome).card : ℕ) : ℝ) ≤
        (H:ℝ)*M.U.card)
    (lo : 8*M.delta ≤ μ.t*M.U.card)
    (g : ∀ j ∈ range ((distance H)^3+1), μ.G (instant H j) ≤ z^2) :
    (∀ j ≤ (distance H)^3, exp (-((speed j)^2)) ≤ μ.F (instant H j)) ∧
    exp (-(8*(distance H : ℝ)^2)) ≤ μ.F (instant H ((distance H)^3)) :=
  μ.entropy_grid (Strong.variable_plan (m:=distance H) big rfl) pos sm slack cost lo g

theorem correlated (u : 0 < M.U.card) (f : Fin n → ℝ) :
    (extremes M u).avg (fun D ↦ ∑ k ∈ D, f k) = 1/2 * ∑ k ∈ M.U, f k :=
  (extremes M u).retain f
end Grid

end Branching.Program.WitnessBounds
end
