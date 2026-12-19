import PaperPower

/-!
# Independent retention and the common scale in the entropy argument

A list consists of the retained coordinates. The loss from revealing a retained
coordinate is the difference of the values before and after deleting it.
-/

noncomputable section
namespace Branching.Program.Paper.Clock
open Set Real
variable {K : Type}

/-- Average of a statistic over independent masks in their original order. -/
def mean (f : List K → ℝ) (t : ℝ) : List K → ℝ
  | [] => f []
  | i::xs => (1-t)*mean f t xs + t*mean (fun ys ↦ f (i::ys)) t xs

/-- Sum of the one-coordinate drops, with all other retained coordinates fixed. -/
def drops (f : List K → ℝ) : List K → ℝ
  | [] => 0
  | i::xs => f (i::xs) - f xs + drops (fun ys ↦ f (i::ys)) xs

private theorem linear (f g h : List K → ℝ) (t : ℝ) (xs : List K) :
    mean (fun ys ↦ f ys - g ys + h ys) t xs = mean f t xs - mean g t xs + mean h t xs := by
  induction xs generalizing f g h with
  | nil => simp [mean]
  | cons i xs ih =>
    simp only [mean]
    rw [ih f g h,
      ih (fun ys ↦ f (i::ys)) (fun ys ↦ g (i::ys)) (fun ys ↦ h (i::ys))]
    ring

theorem retention_derivative (f : List K → ℝ) (xs : List K) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun z ↦ mean f z xs) (mean (drops f) t xs / t) t := by
  induction xs generalizing f with
  | nil => simpa [mean,drops] using (hasDerivAt_const t (f []))
  | cons i xs ih =>
    let g := fun ys ↦ f (i::ys)
    have u := ((hasDerivAt_id' t).const_sub 1).mul (ih f)
    have v := (hasDerivAt_id' t).mul (ih g)
    have h := u.add v
    have id : (fun z ↦ mean f z (i::xs)) =
        (fun z ↦ 1-z)*(fun z ↦ mean f z xs) + (fun z ↦ z)*(fun z ↦ mean g z xs) := by
      ext z
      simp [mean,g]
    rw [id]
    convert h using 1
    rw [mean]
    have m : mean (fun ys ↦ drops f (i::ys)) t xs =
        mean g t xs - mean f t xs + mean (drops g) t xs := by
      simpa only [drops,g] using linear g f (drops g) t xs
    rw [m]
    field_simp
    ring

/-- Differentiating the normalized mask average with respect to natural log retention. -/
theorem log_retention (f : List K → ℝ) (xs : List K) {u : ℝ} (hu : 0 < u) (r : ℝ) :
    HasDerivAt (fun z ↦ mean f (exp z) xs / (u*exp z))
      ((mean (drops f) (exp r) xs - mean f (exp r) xs) / (u*exp r)) r := by
  have a := (retention_derivative f xs (exp_pos r)).comp r (hasDerivAt_exp r)
  have b := (hasDerivAt_exp r).const_mul u
  have nz : u * exp r ≠ 0 := (mul_pos hu (exp_pos _)).ne'
  have j := a.div b nz
  convert j using 1
  · rfl
  · simp only [Function.comp_apply]
    have := exp_pos r
    field_simp

/-- A common point for an entire finite grid, without interchanging two limits. -/
theorem common_scale {J : Type} (s : Finset J) (f g : J → ℝ → ℝ)
    {a b : ℝ} (hab : a < b)
    (der : ∀ i ∈ s, ∀ r ∈ Icc a b, HasDerivAt (f i) (g i r) r)
    (lo : ∀ i ∈ s, 0 ≤ f i a) (hi : ∀ i ∈ s, f i b ≤ 1)
    (pos : ∀ i ∈ s, ∀ r ∈ Ioo a b, 0 ≤ g i r) :
    ∃ r ∈ Ioo a b, ∀ i ∈ s, g i r ≤ (s.card:ℝ)/(b-a) := by
  let F := fun r ↦ ∑ i ∈ s, f i r
  let G := fun r ↦ ∑ i ∈ s, g i r
  have d (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt F (G x) x := by
    exact HasDerivAt.fun_sum fun i hi ↦ der i hi x hx
  obtain ⟨r,hr,eq⟩ := exists_hasDerivAt_eq_slope F G hab
    (fun x hx ↦ (d x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ d x (Ioo_subset_Icc_self hx))
  have left : 0 ≤ F a := Finset.sum_nonneg lo
  have right : F b ≤ s.card := by
    simpa using Finset.sum_le_sum hi
  refine ⟨r,hr,fun i hi' ↦ ?_⟩
  have step : g i r ≤ G r :=
    Finset.single_le_sum (f:=fun j ↦ g j r) (fun j hj ↦ pos j hj r hr) hi'
  rw [eq] at step
  exact step.trans (div_le_div_of_nonneg_right (by linarith) (by linarith))

end Branching.Program.Paper.Clock
