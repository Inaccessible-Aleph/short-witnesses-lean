import PaperProductLaw

noncomputable section
namespace Branching.Program.Paper.Read
open Finset Real
open scoped Classical
variable {A I K : Type} [Fintype A] (p : K → Law A)

theorem affine (l : List K) (x : K → A) (a b : ℝ) (f : (K → A) → ℝ) :
    E p l x (fun y ↦ a + b*f y) = a + b*E p l x f := by
  induction l generalizing f with
  | nil => rfl
  | cons k l ih =>
    have h (u : A → ℝ) : (p k).avg (fun z ↦ a+b*u z) = a+b*(p k).avg u := by
      simp only [Law.avg,mul_add,sum_add_distrib,← sum_mul,(p k).norm,one_mul]
      congr 1
      rw [mul_sum]
      exact sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
    simp only [E,h,ih]

theorem scale (l : List K) (x : K → A) (b : ℝ) (f : (K → A) → ℝ) :
    E p l x (fun y ↦ b*f y) = b*E p l x f := by simpa using affine p l x 0 b f

def total (s : Finset I) (f : I → (K → A) → ℝ) (y : K → A) := ∑ i ∈ s, f i y

def mean (s : Finset I) (l : List K) (x : K → A) (f : I → (K → A) → ℝ) :=
  ∑ i ∈ s, E p l x (f i)

theorem expectation (s : Finset I) (l : List K) (x : K → A) (f : I → (K → A) → ℝ) :
    E p l x (total s f) = mean p s l x f := by
  induction l generalizing f with
  | nil => rfl
  | cons k l ih =>
    let g : I → (K → A) → ℝ := fun i y ↦
      (p k).avg fun a ↦ f i (Function.update y k a)
    refine Eq.trans ?_ (ih g)
    rw [E]
    congr 1
    funext y
    simp only [Law.avg,total,g,mul_sum]
    exact sum_comm

theorem product_bound {s : Finset I} {f g : I → ℝ} (nn : ∀ i ∈ s, 0 ≤ f i)
    (le : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    have h (j) (hj : j ∈ s) := nn j (mem_insert_of_mem hj)
    exact mul_le_mul (le _ (mem_insert_self ..))
      (ih h (fun j hj ↦ le j (mem_insert_of_mem hj))) (prod_nonneg h)
      ((nn _ (mem_insert_self ..)).trans (le _ (mem_insert_self ..)))

/-- Exponential lower tail for arbitrary read-bounded survival indicators. -/
theorem lower_tail {M : ℕ} (hm : 0 < M) (s : Finset I) (l : List K) (x : K → A)
    (d : K → Finset I) (cap : ∀ k ∈ l, (d k).card ≤ M) (f : I → (K → A) → ℝ)
    (binary : ∀ i ∈ s, ∀ y, f i y = 0 ∨ f i y = 1) (read : Reads s l d f) :
    let μ := E p l x (total s f)
    E p l x (fun y ↦ if total s f y < μ/2 then 1 else 0) ≤
      exp (-(1/2-exp (-1))*μ/M) := by
  rw [expectation]
  intro μ
  have hp : (0:ℝ) < M := by exact_mod_cast hm
  let g := fun i (y : K → A) ↦ exp (-f i y / M)
  have r : Reads s l d g := by
    intro k hk i hi off y a
    simp only [g,read k hk i hi off]
  have t := holder p hm s l x d cap g (fun _ _ _ ↦ (exp_pos _).le) r
  have bound (i) (hi : i ∈ s) :
      (E p l x (fun y ↦ g i y ^ M)) ^ (1/(M:ℝ)) ≤
        exp ((exp (-1)-1)*E p l x (f i) / M) := by
    have v : (fun y ↦ g i y ^ M) = fun y ↦ 1 + (exp (-1)-1)*f i y := by
      funext y
      unfold g
      rw [← exp_nat_mul, mul_div_cancel₀ _ hp.ne']
      rcases binary i hi y with h|h <;> rw [h] <;> simp
    have nonneg : 0 ≤ E p l x (fun y ↦ g i y ^ M) := by
      rw [← constant p l x 0]
      exact mono p l x fun _ ↦ pow_nonneg (exp_pos _).le _
    rw [v,affine] at nonneg ⊢
    rw [show (exp (-1)-1)*E p l x (f i)/M =
      ((exp (-1)-1)*E p l x (f i))*(1/M) by ring,exp_mul]
    exact rpow_le_rpow nonneg (by linarith [add_one_le_exp ((exp (-1)-1)*E p l x (f i))])
      (by positivity)
  have upper := t.trans (product_bound (fun i _ ↦ Real.rpow_nonneg
    (show 0 ≤ E p l x (fun y ↦ g i y ^ M) by
      rw [← constant p l x 0]
      exact mono p l x fun _ ↦ pow_nonneg (exp_pos _).le _) _) bound)
  rw [← Real.exp_sum, ← sum_div, ← mul_sum] at upper
  have markov (y : K → A) :
      (if total s f y < μ/2 then (1:ℝ) else 0) ≤ exp (μ/(2*M)) * ∏ i ∈ s, g i y := by
    unfold g
    rw [← Real.exp_sum,← sum_div,sum_neg_distrib,← exp_add]
    split
    · rename_i h
      apply Real.one_le_exp_iff.mpr
      unfold total at h
      field_simp
      linarith
    exact (exp_pos _).le
  refine (mono p l x markov).trans ?_
  rw [scale]
  refine (mul_le_mul_of_nonneg_left upper (exp_pos _).le).trans ?_
  rw [← exp_add]
  unfold μ mean
  exact le_of_eq (congrArg exp (by ring))

end Branching.Program.Paper.Read
