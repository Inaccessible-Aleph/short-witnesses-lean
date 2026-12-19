import PaperLimits
import Mathlib.Analysis.MeanInequalities

/-! # The real four-corner inequality from Section 3 -/

namespace Branching.Program.Paper
open Finset Real

variable {I J : Type}

private theorem weighted_cs (s : Finset I) (p f g : I → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i) :
    (∑ i ∈ s, p i * f i * g i)^2 ≤
      (∑ i ∈ s, p i * (f i)^2)*(∑ i ∈ s, p i * (g i)^2) := by
  have k := sum_mul_sq_le_sq_mul_sq s (fun i ↦ √(p i)*f i) (fun i ↦ √(p i)*g i)
  have e : ∀ i ∈ s, √(p i)*f i*(√(p i)*g i) = p i*f i*g i := by
    intro i hi
    rw [show √(p i)*f i*(√(p i)*g i) = (√(p i))^2*f i*g i by ring, sq_sqrt (hp i hi)]
  have v (r : I → ℝ) : (∑ i ∈ s, (√(p i)*r i)^2) = ∑ i ∈ s, p i*(r i)^2 := by
    exact sum_congr rfl fun i hi ↦ by rw [mul_pow,sq_sqrt (hp i hi)]
  rwa [sum_congr rfl e,v f,v g] at k

/-- The innermost square denotes the two independent row draws. The weights
need only be nonnegative, so the result also applies to subprobability laws. -/
theorem four_corners (s : Finset I) (t : Finset J) (p : I → ℝ) (q : J → ℝ)
    (φ : I → ℝ) (ψ : J → ℝ) (M : I → J → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ j ∈ t, 0 ≤ q j) :
    (∑ i ∈ s, p i*φ i*(∑ j ∈ t, q j*ψ j*M i j))^4 ≤
      (∑ i ∈ s, p i*(φ i)^2)^2 * (∑ j ∈ t, q j*(ψ j)^2)^2 *
        ∑ j ∈ t, ∑ k ∈ t, q j*q k*(∑ i ∈ s, p i*M i j*M i k)^2 := by
  let r := fun i ↦ ∑ j ∈ t, q j*ψ j*M i j
  let w := fun x : J × J ↦ q x.1*q x.2
  let b := fun x : J × J ↦ ψ x.1*ψ x.2
  let K := fun x : J × J ↦ ∑ i ∈ s, p i*M i x.1*M i x.2
  have expn : ∑ i ∈ s, p i*(r i)^2 = ∑ x ∈ t ×ˢ t, w x*b x*K x := by
    unfold K
    simp_rw [mul_sum]
    rw [sum_comm (s:=t ×ˢ t) (t:=s)]
    refine sum_congr rfl fun i _ ↦ ?_
    unfold r
    rw [sq, sum_mul_sum, sum_product]
    simp_rw [mul_sum]
    exact sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ by dsimp [w,b]; ring
  have norm : ∑ x ∈ t ×ˢ t, w x*b x^2 = (∑ j ∈ t, q j*(ψ j)^2)^2 := by
    rw [sq,sum_mul_sum,sum_product]
    exact sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ by dsimp [w,b]; ring
  have z := weighted_cs (t ×ˢ t) w b K fun x hx ↦
    mul_nonneg (hq _ (mem_product.mp hx).1) (hq _ (mem_product.mp hx).2)
  rw [← expn,norm,sum_product] at z
  have a := pow_le_pow_left₀ (sq_nonneg _) (weighted_cs s p φ r hp) 2
  rw [← pow_mul, mul_pow] at a
  refine a.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left z (sq_nonneg _)

end Branching.Program.Paper
