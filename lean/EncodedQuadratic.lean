import SymbolSuccessors
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/- SamplingBounds of the native-symbol decomposition. All counts are on field inputs. -/
noncomputable section
namespace Branching.Program.Encoded
open Finset
open scoped Classical
variable {I K : Type} [Fintype I] [Field K]

def bil (A : I → I → K) (x y : I → K) := ∑ i, ∑ j, x i * A i j * y j
def quad (A : I → I → K) (x : I → K) := bil A x x
def spike (i : I) (u : K) := fun k ↦ if k = i then u else 0

variable (A : I → I → K)
theorem left_add (x y z : I → K) : bil A (x+y) z = bil A x z + bil A y z := by
  simp [bil,add_mul,Finset.sum_add_distrib]

theorem right_add (x y z : I → K) : bil A x (y+z) = bil A x y + bil A x z := by
  simp [bil,mul_add,Finset.sum_add_distrib]

theorem row (i : I) (u : K) (x : I → K) :
    bil A (spike i u) x = u * ∑ j, A i j * x j := by
  unfold bil
  rw [Finset.sum_eq_single i]
  · simp [spike,Finset.mul_sum,mul_assoc]
  · intro j _ ne
    simp [spike,ne]
  · simp

theorem col (j : I) (u : K) (x : I → K) :
    bil A x (spike j u) = (∑ i, x i * A i j) * u := by
  simp [bil,spike,mul_ite,Finset.sum_mul]

theorem crossTerm (i j : I) (u v : K) :
    bil A (spike i u) (spike j v) = u*A i j*v := by
  rw [row]
  simp [spike,mul_ite,mul_assoc]

theorem difference (x : I → K) (i j : I) (u v : K) :
    quad A (x+spike i u+spike j v) - quad A (x+spike i u) -
      quad A (x+spike j v) + quad A x = u*v*(A i j + A j i) := by
  simp only [quad,left_add,right_add,crossTerm]
  ring

theorem affine (x : I → K) (j : I) (zero : A j j = 0) (v : K) :
    quad A (x+spike j v) = quad A x + v*(quad A (x+spike j 1)-quad A x) := by
  simp only [quad,left_add,right_add,crossTerm,zero]
  simp only [row,col]
  ring

theorem solve (x : I → K) (j : I) (zero : A j j = 0)
    (ne : quad A (x+spike j 1)-quad A x ≠ 0) : ∃ v, quad A (x+spike j v) = 0 := by
  refine ⟨-quad A x / (quad A (x+spike j 1)-quad A x),?_⟩
  rw [affine A x j zero,div_mul_cancel₀ _ ne, add_neg_cancel]

theorem extend (x : I → K) (i j : I) (zero : A j j = 0)
    (ij : A i j + A j i ≠ 0) : ∃ y, quad A y = 0 ∧ ∀ k, k ≠ i → k ≠ j → y k = x k := by
  by_cases h : quad A (x+spike j 1)-quad A x = 0
  · have ne : quad A (x+spike i 1+spike j 1)-quad A (x+spike i 1) ≠ 0 := by
      have d := difference A x i j 1 1
      rw [one_mul,one_mul] at d
      intro eq
      exact ij (by linear_combination -d + eq - h)
    obtain ⟨v,e⟩ := solve A _ j zero ne
    exact ⟨_,e,fun k a b ↦ by simp [spike,a,b]⟩
  · obtain ⟨v,e⟩ := solve A _ j zero h
    exact ⟨_,e,fun k _ b ↦ by simp [spike,b]⟩

omit [Fintype I] in
theorem symmetric {i j : I} (sym : A i j = A j i) (nz : A i j ≠ 0)
    (odd : (2:K) ≠ 0) : A i j + A j i ≠ 0 := by
  rw [← sym,← two_mul]
  exact mul_ne_zero odd nz

variable [Fintype K]

def pos := univ.filter (fun x ↦ quad A x = 0)

theorem dense (i j : I) (zero : A j j = 0) (ij : A i j + A j i ≠ 0) :
    Fintype.card K ^ Fintype.card I ≤ (pos A).card * (Fintype.card K)^2 := by
  choose f ok keep using fun x ↦ extend A x i j zero ij
  let encode : (I → K) → ↥(pos A) × K × K :=
    fun x ↦ (⟨f x,mem_filter.mpr ⟨mem_univ _,ok x⟩⟩,x i,x j)
  have inj : Function.Injective encode := by
    intro x y h
    funext k
    by_cases a : k = i
    · subst k; exact congrArg (fun t ↦ t.2.1) h
    by_cases b : k = j
    · subst k; exact congrArg (fun t ↦ t.2.2) h
    rw [← keep x k a b,← keep y k a b]
    exact congrArg (fun t ↦ t.1.val k) h
  simpa [Fintype.card_fun,pow_two] using Fintype.card_le_of_injective encode inj

end Branching.Program.Encoded
end
