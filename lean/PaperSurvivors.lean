import PaperReadTail

/-! Survival under the actual product coloring of a fixed list of segments. -/
noncomputable section
namespace Branching.Program.Paper.Read
open Finset Real
open scoped Classical
variable {A I K : Type} [Fintype A] (p : Law A) (b : A) (d : K → Finset I)

def survives (l : List K) (i : I) (y : K → A) : ℝ :=
  if ∀ k ∈ l, i ∈ d k → y k = b then 1 else 0

def visits (l : List K) (i : I) := (l.toFinset.filter fun k ↦ i ∈ d k).card

theorem survive_mean (l : List K) (nd : l.Nodup) (x : K → A) (i : I) :
    E (fun _ ↦ p) l x (survives b d l i) = p.w b ^ visits d l i := by
  induction l with
  | nil => simp [E,survives,visits]
  | cons k l ih =>
    obtain ⟨off,hl⟩ := List.nodup_cons.mp nd
    have e (y : K → A) (a : A) :
        survives b d (k::l) i (Function.update y k a) =
        if i ∈ d k then (if a = b then survives b d l i y else 0) else survives b d l i y := by
      have h (v : A) (j) (hj : j ∈ l) : Function.update y k v j = y j :=
        Function.update_of_ne (show j ≠ k from fun z ↦ off (z ▸ hj)) _ _
      by_cases z : i ∈ d k <;> by_cases t : a = b <;>
        simp +contextual [survives,z,t,h]
    have q : k ∉ l.toFinset.filter (fun j ↦ i ∈ d j) := by simp [off]
    rw [E]
    by_cases z : i ∈ d k
    · have eq (y : K → A) : p.avg (fun a ↦
          survives b d (k::l) i (Function.update y k a)) = p.w b * survives b d l i y := by
        simp [e,z,Law.avg]
      simp_rw [eq]
      rw [scale,ih hl]
      simp [visits,filter_insert,z,q,pow_succ,mul_comm]
    · have eq (y : K → A) : p.avg (fun a ↦
          survives b d (k::l) i (Function.update y k a)) = survives b d l i y := by
        simp only [e,z,ite_false,Law.const]
      simp_rw [eq]
      rw [ih hl]
      simp [visits,filter_insert,z]

theorem count_visits (s : Finset I) (l : List K) :
    ∑ i ∈ s, visits d l i ≤ ∑ k ∈ l.toFinset, (d k).card := by
  unfold visits
  simp_rw [card_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro k _
  rw [← card_filter]
  exact card_le_card fun i hi ↦ (mem_filter.mp hi).2

/-- Tangent-line form of Jensen with integer upper bound m on the average visits. -/
theorem mean_lower (s : Finset I) (l : List K) (nd : l.Nodup) (x : K → A)
    (pos : 0 < p.w b) (m : ℕ) (reads : ∑ k ∈ l.toFinset, (d k).card ≤ s.card*m) :
    s.card * p.w b ^ m ≤ E (fun _ ↦ p) l x (total s (survives b d l)) := by
  have le : p.w b ≤ 1 := by
    rw [← p.norm]
    exact single_le_sum (fun a _ ↦ p.nn a) (mem_univ _)
  have z : log (p.w b) ≤ 0 := (log_nonpos pos.le le)
  rw [expectation,mean]
  simp_rw [survive_mean p b d l nd]
  let q := p.w b
  have u (i : I) : q^m * (1+((visits d l i:ℝ)-m)*log q) ≤ q^(visits d l i) := by
    have y : 0 < q := pos
    rw [← Real.exp_log y,← Real.exp_nat_mul,← Real.exp_nat_mul,Real.log_exp]
    refine (mul_le_mul_of_nonneg_left (show 1+((visits d l i:ℝ)-m)*log q ≤
      exp (((visits d l i:ℝ)-m)*log q) by
      rw [add_comm]; exact Real.add_one_le_exp _) (exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact le_of_eq (congrArg exp (by ring))
  refine le_trans ?_ (sum_le_sum fun i _ ↦ u i)
  rw [← mul_sum,sum_add_distrib,← sum_mul,sum_sub_distrib,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_comm (s.card:ℝ)]
  have a : (∑ i ∈ s, (visits d l i:ℝ)) ≤ s.card * (m:ℝ) := by
    exact_mod_cast (count_visits d s l).trans reads
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg pos.le _)
  exact le_add_of_nonneg_right (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr a) z)

theorem color_tail {M : ℕ} (hm : 0 < M) (s : Finset I) (l : List K)
    (cap : ∀ k ∈ l, (d k).card ≤ M) (x : K → A) :
    let H := total s (survives b d l)
    let μ := E (fun _ ↦ p) l x H
    E (fun _ ↦ p) l x (fun y ↦ if H y < μ/2 then 1 else 0) ≤
      exp (-(1/2-exp (-1))*μ/M) := by
  apply lower_tail _ hm s l x d cap
  · intro i _ y; unfold survives; split <;> simp
  intro k _ i _ off y a
  have u (j) (hj : i ∈ d j) : Function.update y k a j = y j :=
    Function.update_of_ne (show j ≠ k from fun z ↦ off (z ▸ hj)) _ _
  simp +contextual [survives,u]

end Branching.Program.Paper.Read
