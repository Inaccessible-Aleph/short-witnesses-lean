import DisclosureHistory
import EntropyDisclosure
import DisclosureGrid
import UniformEntropy

noncomputable section
namespace Branching.Program.ClockEntropy
open Finset Real Ordered History
open scoped Classical

/-! SamplingBounds retention and survival experiments. -/
variable {A B : Type} {p q : ℝ}

def E (p : ℝ) (xs : List A) (f : List A → ℝ) := Clock.mean f p xs

theorem e0 (p : ℝ) (f : List A → ℝ) : E p [] f = f [] := rfl

theorem ec (p : ℝ) (x : A) (xs : List A) (f : List A → ℝ) :
    E p (x::xs) f = (1-p)*E p xs f + p*E p xs (fun b ↦ f (x::b)) := rfl

theorem con (p : ℝ) (xs : List A) (c : ℝ) : E p xs (fun _ ↦ c) = c := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [ec,ih]; ring

theorem plus (p : ℝ) (xs : List A) (f g : List A → ℝ) :
    E p xs (fun b ↦ f b + g b) = E p xs f + E p xs g := by
  induction xs generalizing f g with
  | nil => rfl
  | cons x xs ih =>
    simp only [ec,ih]
    ring

theorem minus (p : ℝ) (xs : List A) (f g : List A → ℝ) :
    E p xs (fun b ↦ f b - g b) = E p xs f - E p xs g := by
  induction xs generalizing f g with
  | nil => rfl
  | cons x xs ih =>
    simp only [ec,ih]
    ring

theorem times (p : ℝ) (xs : List A) (c : ℝ) (f : List A → ℝ) :
    E p xs (fun b ↦ c * f b) = c * E p xs f := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    simp only [ec,ih]
    ring

theorem scale (p : ℝ) (xs : List A) (c : ℝ) (f : List A → ℝ) :
    E p xs (fun b ↦ f b * c) = E p xs f * c := by simp_rw [mul_comm _ c,times]

theorem ratio (p : ℝ) (xs : List A) (c : ℝ) (f : List A → ℝ) :
    E p xs (fun b ↦ f b / c) = E p xs f / c := by simp_rw [div_eq_mul_inv,scale]

theorem liftSum (p : ℝ) (xs : List A) (s : Finset B) (f : List A → B → ℝ) :
    E p xs (fun b ↦ ∑ i ∈ s, f b i) = ∑ i ∈ s, E p xs (fun b ↦ f b i) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    simp only [ec,ih,mul_sum,sum_add_distrib]

theorem swap (p q : ℝ) (xs : List A) (ys : List B) (f : List A → List B → ℝ) :
    E p xs (fun a ↦ E q ys (f a)) = E q ys (fun b ↦ E p xs (fun a ↦ f a b)) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    rw [ec,ih,ih (fun a ↦ f (x::a))]
    simp only [ec,plus,times]

theorem monoE (h : 0 ≤ p) (u : p ≤ 1) (xs : List A) {f g : List A → ℝ}
    (le : ∀ b, b.Sublist xs → f b ≤ g b) : E p xs f ≤ E p xs g := by
  induction xs generalizing f g with
  | nil => exact le _ (.refl _)
  | cons x xs ih =>
    rw [ec,ec]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (ih fun b hb ↦ le b (hb.cons _)) (by linarith))
      (mul_le_mul_of_nonneg_left (ih fun b hb ↦ le _ (hb.cons_cons _)) h)

theorem eqE (p : ℝ) (xs : List A) {f g : List A → ℝ}
    (eq : ∀ b, b.Sublist xs → f b = g b) : E p xs f = E p xs g := by
  induction xs generalizing f g with
  | nil => exact eq _ (.refl _)
  | cons x xs ih =>
    rw [ec,ec,ih (f:=f) (g:=g) (fun b hb ↦ eq b (hb.cons _)),
      ih (f:=fun b ↦ f (x::b)) (g:=fun b ↦ g (x::b)) (fun b hb ↦ eq _ (hb.cons_cons _))]

theorem lengthE (p : ℝ) (xs : List A) :
    E p xs (fun b ↦ (b.length : ℝ)) = xs.length*p := by
  induction xs with
  | nil => simp [e0]
  | cons x xs ih =>
    rw [ec]
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,plus,con,ih]
    ring

theorem asThin (p : ℝ) (xs : List A) (f : List A → ℝ) :
    E p xs f = Disclosure.thin p f xs := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => simp only [ec,Disclosure.thin,ih]

variable [DecidableEq A]
def meet (b i : List A) := b.filter fun k ↦ decide (k ∈ i)
theorem in_meet {b i : List A} {k : A} : k ∈ meet b i ↔ k ∈ b ∧ k ∈ i := by
  simp [meet]

/-- Refreshing all exponential survival indicators, including those already
discarded, gives exactly the law at the later time. -/
theorem compose (p q : ℝ) (xs : List A) (nd : xs.Nodup) (f : List A → ℝ) :
    E p xs (fun b ↦ E q xs (fun i ↦ f (meet b i))) = E (p*q) xs f := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp nd
    have drop (b i : List A) (hb : b.Sublist xs) : meet b (x::i) = meet b i := by
      apply List.filter_congr
      intro k hk
      have : k ≠ x := by rintro rfl; exact hx (hb.subset hk)
      simp [this]
    have a : E p xs (fun b ↦ E q xs (fun i ↦ f (meet b (x::i)))) = E (p*q) xs f := by
      rw [← ih hn f]
      exact eqE _ _ fun b hb ↦ eqE _ _ fun i _ ↦ by rw [drop b i hb]
    have c : E p xs (fun b ↦ E q xs (fun i ↦ f (meet (x::b) i))) = E (p*q) xs f := by
      rw [← ih hn f]
      exact eqE _ _ fun b _ ↦ eqE _ _ fun i hi ↦ by
        have v : x ∉ i := fun e ↦ hx (hi.subset e)
        simp [meet,v]
    have d : E p xs (fun b ↦ E q xs (fun i ↦ f (meet (x::b) (x::i)))) =
        E (p*q) xs (fun b ↦ f (x::b)) := by
      rw [← ih hn]
      exact eqE _ _ fun b hb ↦ eqE _ _ fun i _ ↦ by
        rw [show meet (x::b) (x::i) = x::meet b (x::i) by simp [meet],drop b i hb]
    simp only [ec,plus,times,a,c,d,ih hn]
    ring

theorem inclusion (p : ℝ) (xs : List A) (nd : xs.Nodup) (T : Finset A)
    (sub : ∀ x ∈ T, x ∈ xs) :
    E p xs (fun b ↦ if ∀ x ∈ T, x ∈ b then 1 else 0) = p^T.card := by
  induction xs generalizing T with
  | nil =>
    have h : T = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx ↦ by simpa using sub x hx
    simp [h,e0]
  | cons x xs ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp nd
    have hs : ∀ i ∈ T.erase x, i ∈ xs := by
      intro i hi
      obtain ⟨n,m⟩ := mem_erase.mp hi
      exact (List.mem_cons.mp (sub _ m)).resolve_left n
    have e (b : List A) : (∀ i ∈ T, i ∈ x::b) ↔ ∀ i ∈ T.erase x, i ∈ b := by
      simp only [mem_erase,List.mem_cons]
      grind
    rw [ec]
    simp_rw [e]
    rw [ih hn _ hs]
    by_cases h : x ∈ T
    · have z : E p xs (fun b ↦ if ∀ i ∈ T, i ∈ b then 1 else 0) = 0 := by
        rw [← con p xs 0]
        apply eqE
        intro b hb
        simp [con,show ¬ (∀ i ∈ T, i ∈ b) from fun v ↦ hx (hb.subset (v _ h))]
      rw [z,mul_zero,zero_add,← pow_succ',card_erase_add_one h]
    · rw [erase_eq_of_notMem h] at hs ⊢
      rw [ih hn _ hs]
      ring

theorem restrictSum (p : ℝ) (xs : List A) (nd : xs.Nodup) (w : A → ℝ) :
    E p xs (fun b ↦ ∑ i ∈ b.toFinset, w i) = p * ∑ i ∈ xs.toFinset, w i := by
  induction xs with
  | nil => simp [e0]
  | cons x xs ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp nd
    rw [ec,ih hn,List.toFinset_cons,sum_insert (by simpa using hx)]
    have eq : E p xs (fun b ↦ ∑ i ∈ (x::b).toFinset, w i) =
        E p xs (fun b ↦ w x + ∑ i ∈ b.toFinset, w i) := by
      apply eqE
      intro b hb
      rw [List.toFinset_cons,sum_insert (by simpa using show x ∉ b from fun e ↦ hx (hb.subset e))]
    rw [eq,plus,con,ih hn]
    ring

end Branching.Program.ClockEntropy
