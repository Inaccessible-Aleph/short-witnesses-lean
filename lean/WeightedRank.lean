import Std

/-!
# An elementary rank bound for weighted reciprocal trace matrices

The coefficient field has characteristic two. A bound on rank is expressed
using a sum of separated products. This file uses the field laws supplied by
Lean's standard library. Divided differences recover coefficients from a list
of distinct evaluation points. No polynomial or matrix library is needed.
-/

open Lean.Grind

namespace Branching.Weighted

variable {K X Y : Type}

/-- Sum over 0, 1, …, n-1. -/
def tot [Field K] : Nat → (Nat → K) → K
  | 0, _ => 0
  | n + 1, f => tot n f + f n

section Sums

variable [Field K]

theorem tot_zero (f : Nat → K) : tot 0 f = 0 := rfl

theorem tot_step (n : Nat) (f : Nat → K) : tot (n + 1) f = tot n f + f n := rfl

theorem tot_congr {n : Nat} {f g : Nat → K} (h : ∀ i, i < n → f i = g i) :
    tot n f = tot n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tot_step, tot_step, ih (fun i hi ↦ h i (by omega)), h n (by omega)]

theorem tot_empty (n : Nat) : tot n (fun _ ↦ (0 : K)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tot_step, ih, Semiring.add_zero]

theorem tot_add (n : Nat) (f g : Nat → K) :
    tot n (fun i ↦ f i + g i) = tot n f + tot n g := by
  induction n with
  | zero => simp only [tot_zero, Semiring.add_zero]
  | succ n ih => rw [tot_step, ih, tot_step, tot_step n g]; grind

theorem tot_scale (n : Nat) (a : K) (f : Nat → K) :
    tot n (fun i ↦ a * f i) = a * tot n f := by
  induction n with
  | zero => simp only [tot_zero, Semiring.mul_zero]
  | succ n ih => rw [tot_step, ih, tot_step, Semiring.left_distrib]

theorem tot_first (n : Nat) (f : Nat → K) :
    tot (n + 1) f = f 0 + tot n (fun i ↦ f (i + 1)) := by
  induction n with
  | zero => simp only [tot_step, tot_zero]; grind
  | succ n ih => rw [tot_step, ih, tot_step]; grind

theorem tot_split (n m : Nat) (f : Nat → K) :
    tot (n + m) f = tot n f + tot m (fun i ↦ f (n + i)) := by
  induction m with
  | zero => rw [Nat.add_zero, tot_zero, Semiring.add_zero]
  | succ m ih => rw [← Nat.add_assoc, tot_step, ih, tot_step m]; grind

theorem tot_single (n j : Nat) (a : K) (hj : j < n) :
    tot n (fun i ↦ if i = j then a else 0) = a := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [tot_step]
    by_cases h : n = j
    · have e : tot n (fun i ↦ if i = j then a else 0) = 0 := by
        refine Eq.trans ?_ (tot_empty n)
        apply tot_congr
        intro i hi
        rw [ite_eq_right (by omega : i ≠ j)]
      rw [e, ite_eq_left h]
      grind
    · rw [ite_eq_right h, ih (by omega), Semiring.add_zero]

end Sums

/-- A matrix on two arbitrary index sets given by r separated products. -/
def Factors [Field K] (r : Nat) (M : X → Y → K) : Prop :=
  ∃ (u : Nat → X → K) (v : Nat → Y → K),
    ∀ x y, M x y = tot r fun i ↦ u i x * v i y

section Factor

variable [Field K] {r s : Nat} {M N : X → Y → K}

theorem Factors.scale (h : Factors r M) (a : X → K) (b : Y → K) :
    Factors r (fun x y ↦ a x * M x y * b y) := by
  obtain ⟨u, v, t⟩ := h
  refine ⟨fun i x ↦ a x * u i x, fun i y ↦ b y * v i y, ?_⟩
  intro x y
  dsimp only
  rw [t, ← tot_scale, CommSemiring.mul_comm, ← tot_scale]
  apply tot_congr
  intros
  grind

theorem Factors.add (h : Factors r M) (k : Factors s N) :
    Factors (r + s) (fun x y ↦ M x y + N x y) := by
  obtain ⟨u, v, t⟩ := h
  obtain ⟨u', v', t'⟩ := k
  refine ⟨fun i ↦ if i < r then u i else u' (i - r),
    fun i ↦ if i < r then v i else v' (i - r), ?_⟩
  intro x y
  dsimp only
  rw [t, t', tot_split]
  congr 1
  · apply tot_congr
    intro i hi
    simp only [ite_eq_left hi]
  · apply tot_congr
    intro i _
    simp only [ite_eq_right (by omega : ¬r + i < r), Nat.add_sub_cancel_left]

theorem Factors.eq (h : Factors r M) (e : ∀ x y, M x y = N x y) :
    Factors r N := by
  have : M = N := funext fun x ↦ funext (e x)
  exact this ▸ h

end Factor

section Identity

variable [Field K] [IsCharP K 2]

/-- Delete one pivot index without any choice of a permutation. -/
def skip (p i : Nat) := if i < p then i else i+1

theorem skip_bound (p i n : Nat) (h : i < n) : skip p i < n + 1 := by
  unfold skip
  split <;> omega

theorem skip_ne (p i : Nat) : skip p i ≠ p := by
  unfold skip
  split <;> omega

theorem skip_inj (p i j : Nat) : skip p i = skip p j ↔ i = j := by
  unfold skip
  split <;> split <;> omega

/-- A sum which subtracts a multiple of one of the two rows. -/
theorem eliminate (r : Nat) (u v z : Nat → K) (a : K) :
    tot r (fun i ↦ (u i + a * v i) * z i) =
      tot r (fun i ↦ u i * z i) + a * tot r (fun i ↦ v i * z i) := by
  rw [← tot_scale, ← tot_add]
  apply tot_congr
  intro i _
  grind

/-- A separated representation of the n by n identity has length at least n. -/
theorem identity_rank (n r : Nat) (u v : Nat → Nat → K)
    (h : ∀ i, i < n → ∀ j, j < n →
      (tot r fun l ↦ u l i * v l j) = if i = j then 1 else 0) : n ≤ r := by
  induction r generalizing n u v with
  | zero =>
    by_cases k : n = 0
    · exact Nat.le_of_eq k
    have e := h 0 (by omega) 0 (by omega)
    simp only [tot_zero] at e
    exact False.elim (Field.zero_ne_one e)
  | succ r ih =>
    by_cases ep : ∃ p, p < n ∧ u r p ≠ 0
    · obtain ⟨p, hp, hu⟩ := ep
      let a (i : Nat) := u r (skip p i) / u r p
      let u' (l i : Nat) := u l (skip p i) + a i * u l p
      let v' (l j : Nat) := v l (skip p j)
      have cut (i : Nat) (hi : i < n - 1) (j : Nat) (hj : j < n - 1) :
          (tot r fun l ↦ u' l i * v' l j) = if i = j then 1 else 0 := by
        have hi' := skip_bound p i (n-1) hi
        have hj' := skip_bound p j (n-1) hj
        have e := h (skip p i) (by omega) (skip p j) (by omega)
        have f := h p hp (skip p j) (by omega)
        have hz : u' r i = 0 := by unfold u' a; grind
        have g := eliminate (r+1) (fun l ↦ u l (skip p i)) (fun l ↦ u l p)
          (fun l ↦ v l (skip p j)) (a i)
        change tot (r+1) (fun l ↦ u' l i * v' l j) = _ at g
        rw [e, f, tot_step, hz, Semiring.zero_mul, Semiring.add_zero] at g
        simpa only [skip_inj, ite_eq_right (Ne.symm (skip_ne p j)),
          Semiring.mul_zero, Semiring.add_zero] using g
      have bound := ih (n-1) u' v' cut
      omega
    · have cut (i : Nat) (hi : i < n) (j : Nat) (hj : j < n) :
          (tot r fun l ↦ u l i * v l j) = if i = j then 1 else 0 := by
        have a : u r i = 0 := Classical.byContradiction fun k ↦ ep ⟨i, hi, k⟩
        have e := h i hi j hj
        rwa [tot_step, a, Semiring.zero_mul, Semiring.add_zero] at e
      exact Nat.le.step (ih n u v cut)

end Identity

section Coefficient

variable [Field K]

/-- First divided difference. Its value at the base point will never be used. -/
def diff (r : K) (f : K → K) (x : K) : K := (f x + f r) / (x + r)

/-- Coefficients of the interpolant computed by removing the first point. -/
def coeff : List K → (K → K) → Nat → K
  | [], _, _ => 0
  | r :: xs, f, i =>
    (if i = 0 then f r else coeff xs (diff r f) (i-1)) + r * coeff xs (diff r f) i

theorem coeff_cons (r : K) (xs : List K) (f : K → K) (i : Nat) :
    coeff (r :: xs) f i =
      (if i = 0 then f r else coeff xs (diff r f) (i-1)) + r * coeff xs (diff r f) i := rfl

theorem coeff_congr (xs : List K) (f g : K → K) (i : Nat)
    (h : ∀ x ∈ xs, f x = g x) : coeff xs f i = coeff xs g i := by
  induction xs generalizing f g i with
  | nil => rfl
  | cons r xs ih =>
    have a := h r (by simp)
    have b (x : K) (hx : x ∈ xs) : diff r f x = diff r g x := by
      unfold diff
      rw [a, h x (by simp [hx])]
    rw [coeff_cons, coeff_cons, a, ih _ _ _ b, ih _ _ _ b]

theorem coeff_zero (xs : List K) (i : Nat) : coeff xs (fun _ ↦ 0) i = 0 := by
  induction xs generalizing i with
  | nil => rfl
  | cons r xs ih =>
    have e : diff r (fun _ ↦ 0) = (fun _ ↦ 0) := by
      funext x
      unfold diff
      rw [Field.div_eq_mul_inv]
      grind
    rw [coeff_cons, e, ih, ih]
    grind

theorem coeff_add (xs : List K) (f g : K → K) (i : Nat) :
    coeff xs (fun x ↦ f x + g x) i = coeff xs f i + coeff xs g i := by
  induction xs generalizing f g i with
  | nil => simp only [coeff, Semiring.add_zero]
  | cons r xs ih =>
    have e : diff r (fun x ↦ f x + g x) = (fun x ↦ diff r f x + diff r g x) := by
      funext x
      simp only [diff, Field.div_eq_mul_inv]
      grind
    rw [coeff_cons, coeff_cons, coeff_cons, e, ih, ih]
    split <;> grind

theorem coeff_scale (xs : List K) (a : K) (f : K → K) (i : Nat) :
    coeff xs (fun x ↦ a * f x) i = a * coeff xs f i := by
  induction xs generalizing f i with
  | nil => simp only [coeff, Semiring.mul_zero]
  | cons r xs ih =>
    have e : diff r (fun x ↦ a * f x) = (fun x ↦ a * diff r f x) := by
      funext x
      simp only [diff, Field.div_eq_mul_inv]
      grind
    rw [coeff_cons, coeff_cons, e, ih, ih]
    split <;> grind

theorem coeff_right (xs : List K) (a : K) (f : K → K) (i : Nat) :
    coeff xs (fun x ↦ f x * a) i = coeff xs f i * a := by
  rw [CommSemiring.mul_comm (coeff xs f i), ← coeff_scale]
  exact coeff_congr _ _ _ _ fun _ _ ↦ CommSemiring.mul_comm _ _

theorem coeff_tot (xs : List K) (n : Nat) (f : Nat → K → K) (i : Nat) :
    coeff xs (fun x ↦ tot n fun j ↦ f j x) i = tot n (fun j ↦ coeff xs (f j) i) := by
  induction n with
  | zero => simp only [tot_zero, coeff_zero]
  | succ n ih => rw [tot_step n (fun j ↦ coeff xs (f j) i), ← ih, ← coeff_add]; rfl

/-- The divided difference of X^n at a base point r. -/
def geom (n : Nat) (r x : K) : K := tot n fun i ↦ r^(n-1-i) * x^i

theorem geom_step (n : Nat) (r x : K) : geom (n+1) r x = r^n + x * geom n r x := by
  unfold geom
  rw [tot_first, ← tot_scale, Nat.add_sub_cancel, Nat.sub_zero, Semiring.pow_zero,
    Semiring.mul_one]
  congr 1
  apply tot_congr
  intro i _
  rw [show n - (i+1) = n-1-i by omega, Semiring.pow_succ]
  grind

variable [IsCharP K 2]

theorem geom_mul (n : Nat) (r x : K) : geom n r x * (x + r) = x^n + r^n := by
  induction n with
  | zero => simp only [geom, tot_zero, Semiring.pow_zero]; grind
  | succ n ih =>
    rw [geom_step, Semiring.pow_succ, Semiring.pow_succ]
    grind

theorem diff_mono (n : Nat) (r x : K) (h : x ≠ r) :
    diff r (fun z ↦ z^n) x = geom n r x := by
  have t : x + r ≠ 0 := by grind
  unfold diff
  rw [← geom_mul n r x]
  grind

end Coefficient

section Interpolation

variable [Field K] [IsCharP K 2]

omit [IsCharP K 2] in
theorem extract (n : Nat) (a : Nat → K) (i : Nat) :
    tot n (fun j ↦ a j * (if i = j then 1 else 0)) =
      if i < n then a i else 0 := by
  by_cases h : i < n
  · rw [ite_eq_left h, ← tot_single n i (a i) h]
    apply tot_congr
    intro j _
    by_cases e : i = j
    · subst j
      simp only [ite_true, Semiring.mul_one]
    · simp only [ite_eq_right e, ite_eq_right (Ne.symm e), Semiring.mul_zero]
  · rw [ite_eq_right h]
    refine Eq.trans ?_ (tot_empty n)
    apply tot_congr
    intro j hj
    rw [ite_eq_right (by omega : i ≠ j), Semiring.mul_zero]

/-- Recover a monomial on every list of strictly more than n distinct points. -/
theorem coeff_mono (xs : List K) (hx : xs.Nodup) (n i : Nat) (hn : n < xs.length) :
    coeff xs (fun x ↦ x^n) i = if i = n then 1 else 0 := by
  induction xs generalizing n i with
  | nil => simp at hn
  | cons r xs ih =>
    obtain ⟨hr, hxs⟩ := List.nodup_cons.mp hx
    rw [List.length_cons] at hn
    have div (l : Nat) : coeff xs (diff r (fun z ↦ z^n)) l =
        if l < n then r^(n-1-l) else 0 := by
      have d (x : K) (a : x ∈ xs) : diff r (fun z ↦ z^n) x = geom n r x :=
        diff_mono n r x (by intro e; exact hr (e ▸ a))
      rw [coeff_congr xs _ _ l d]
      unfold geom
      rw [coeff_tot xs n (fun j x ↦ r^(n-1-j) * x^j)]
      refine Eq.trans ?_ (extract n (fun j ↦ r^(n-1-j)) l)
      apply tot_congr
      intro j hj
      rw [coeff_scale, ih hxs j l (by omega)]
    rw [coeff_cons, div, div]
    by_cases a : i = 0
    · subst i
      cases n with
      | zero => simp [Semiring.pow_zero, Semiring.mul_zero, Semiring.add_zero]
      | succ n =>
        simp only [ite_true, Nat.zero_lt_succ, Nat.add_sub_cancel, Nat.sub_zero,
          ite_eq_right (Nat.zero_ne_add_one n), Semiring.pow_succ]
        grind
    rw [ite_eq_right a]
    by_cases b : i < n
    · rw [ite_eq_left (by omega : i-1 < n), ite_eq_left b,
        ite_eq_right (by omega : i ≠ n), show n-1-(i-1) = n-1-i+1 by omega,
        Semiring.pow_succ]
      grind
    rw [ite_eq_right b, Semiring.mul_zero, Semiring.add_zero]
    by_cases e : i = n
    · rw [ite_eq_left (by omega : i-1 < n), ite_eq_left e,
        show n-1-(i-1) = 0 by omega, Semiring.pow_zero]
    · rw [ite_eq_right (by omega : ¬i-1 < n), ite_eq_right e]

theorem coeff_geom (xs : List K) (hx : xs.Nodup) (n i : Nat) (hn : n ≤ xs.length)
    (r : K) :
    coeff xs (geom n r) i = if i < n then r^(n-1-i) else 0 := by
  unfold geom
  rw [coeff_tot xs n (fun j x ↦ r^(n-1-j) * x^j)]
  refine Eq.trans ?_ (extract n (fun j ↦ r^(n-1-j)) i)
  apply tot_congr
  intro j hj
  rw [coeff_scale, coeff_mono xs hx j i (by omega)]

end Interpolation

section Expansion

variable [Field K]

/-- Value representation by n monomials 1, X, …, X^(n-1). -/
def Poly (n : Nat) (f : K → K) : Prop :=
  ∃ a : Nat → K, ∀ x, f x = tot n (fun i ↦ a i * x^i)

theorem Poly.zero (n : Nat) : Poly n (fun _ : K ↦ 0) := by
  refine ⟨fun _ ↦ 0, ?_⟩
  intro x
  simp only [Semiring.zero_mul, tot_empty]

theorem Poly.add {n : Nat} {f g : K → K} (hf : Poly n f) (hg : Poly n g) :
    Poly n (fun x ↦ f x + g x) := by
  obtain ⟨a, e⟩ := hf
  obtain ⟨b, l⟩ := hg
  refine ⟨fun i ↦ a i + b i, ?_⟩
  intro x
  simp only [e, l, Semiring.right_distrib, tot_add]

theorem Poly.scale {n : Nat} {f : K → K} (hf : Poly n f) (b : K) :
    Poly n (fun x ↦ b * f x) := by
  obtain ⟨a, e⟩ := hf
  refine ⟨fun i ↦ b * a i, ?_⟩
  intro x
  simp only [e, Semiring.mul_assoc, tot_scale]

theorem Poly.more {n : Nat} {f : K → K} (hf : Poly n f) : Poly (n+1) f := by
  obtain ⟨a, e⟩ := hf
  refine ⟨fun i ↦ if i < n then a i else 0, ?_⟩
  intro x
  dsimp only
  rw [tot_step, ite_eq_right (by omega : ¬n < n), Semiring.zero_mul, Semiring.add_zero, e]
  apply tot_congr
  intro i hi
  rw [ite_eq_left hi]

theorem Poly.weaken {n m : Nat} {f : K → K} (hf : Poly n f) (h : n ≤ m) : Poly m f := by
  induction h with
  | refl => exact hf
  | step _ ih => exact ih.more

theorem Poly.shift {n : Nat} {f : K → K} (hf : Poly n f) :
    Poly (n+1) (fun x ↦ x * f x) := by
  obtain ⟨a, e⟩ := hf
  refine ⟨fun i ↦ if i = 0 then 0 else a (i-1), ?_⟩
  intro x
  dsimp only
  rw [tot_first, ite_eq_left rfl, Semiring.zero_mul, e, ← tot_scale]
  rw [Semiring.add_comm, Semiring.add_zero]
  apply tot_congr
  intro i _
  rw [ite_eq_right (Nat.succ_ne_zero i), Nat.add_sub_cancel, Semiring.pow_succ]
  grind

theorem Poly.translated (a : K) (n : Nat) : Poly (n+1) (fun x ↦ (a+x)^n) := by
  induction n with
  | zero =>
    refine ⟨fun _ ↦ 1, ?_⟩
    intro x
    simp only [tot, Semiring.pow_zero, Semiring.one_mul]
    grind
  | succ n ih =>
    have t := (ih.more.scale a).add ih.shift
    have e : (fun x ↦ a * (a+x)^n + x * (a+x)^n) = (fun x ↦ (a+x)^(n+1)) := by
      funext x
      rw [Semiring.pow_succ]
      grind
    exact e ▸ t

theorem Poly.sum (n m : Nat) (f : Nat → K → K) (a : ∀ i, i < m → Poly n (f i)) :
    Poly n (fun x ↦ tot m fun i ↦ f i x) := by
  induction m with
  | zero => exact Poly.zero n
  | succ m ih =>
    exact (ih (fun i hi ↦ a i (by omega))).add (a m (by omega))

theorem poly_factors (n : Nat) (f : X → K → K) (z : Y → K)
    (h : ∀ x, Poly n (f x)) : Factors n (fun x y ↦ f x (z y)) := by
  let a (x : X) := Classical.choose (h x)
  exact ⟨fun i x ↦ a x i, fun i y ↦ (z y)^i, fun x y ↦ Classical.choose_spec (h x) (z y)⟩

end Expansion

section CharTwo

variable [Field K]

theorem pow_times (x : K) (s t : Nat) : x^(s*t) = (x^s)^t := by
  induction t with
  | zero => simp only [Nat.mul_zero, Semiring.pow_zero]
  | succ t ih =>
    rw [Nat.mul_succ, Semiring.pow_add, ih, Semiring.pow_succ]

variable [IsCharP K 2]

theorem frobenius (x y : K) (k : Nat) : (x+y)^(2^k) = x^(2^k) + y^(2^k) := by
  induction k with
  | zero => simp only [Nat.pow_zero]; grind
  | succ k ih =>
    rw [Nat.pow_succ, pow_times, pow_times x, pow_times y, ih]
    grind

theorem pow_geom (x y : K) (k : Nat) (h : x ≠ y) :
    (x+y)^(2^k-1) = geom (2^k) x y := by
  have hn := Nat.two_pow_pos k
  have e : (x+y)^(2^k-1) * (y+x) = geom (2^k) x y * (y+x) := by
    rw [geom_mul]
    have t := frobenius x y k
    have m := Semiring.pow_succ (x+y) (2^k-1)
    rw [Nat.sub_add_cancel hn] at m
    grind
  have ne : y+x ≠ 0 := by grind
  grind

/-- Coefficients of exponent 2 or 3 modulo 4 vanish after multiplying an
arbitrary polynomial in X^4 by a linear factor. -/
theorem coeff_four (xs : List K) (hx : xs.Nodup) (a : K) (k i : Nat)
    (hk : 4*k+1 < xs.length) (hi : 2 ≤ i % 4) :
    coeff xs (fun x ↦ (a+x)^(4*k+1)) i = 0 := by
  obtain ⟨u, e⟩ := Poly.translated (a^4) k
  dsimp only at e
  let f (j : Nat) (x : K) := u j * (a * x^(4*j) + x^(4*j+1))
  have t (x : K) : (a+x)^(4*k+1) = tot (k+1) (fun j ↦ f j x) := by
    rw [Semiring.pow_succ, pow_times, show (a+x)^4 = a^4 + x^4 by grind, e,
      CommSemiring.mul_comm, ← tot_scale]
    apply tot_congr
    intro j _
    unfold f
    rw [Semiring.pow_succ x (4*j), pow_times x 4 j]
    grind
  have s : (fun x ↦ (a+x)^(4*k+1)) = (fun x ↦ tot (k+1) fun j ↦ f j x) := funext t
  rw [s, coeff_tot xs (k+1) f]
  refine Eq.trans ?_ (tot_empty (k+1))
  apply tot_congr
  intro j hj
  unfold f
  rw [coeff_scale, coeff_add, coeff_scale,
    coeff_mono xs hx (4*j) i (by omega), coeff_mono xs hx (4*j+1) i (by omega),
    ite_eq_right (by omega : i ≠ 4*j), ite_eq_right (by omega : i ≠ 4*j+1)]
  grind

theorem four_divides (k : Nat) (hk : 2 ≤ k) : 4 ∣ 2^k := Nat.pow_dvd_pow 2 hk

end CharTwo

section Trace

variable [Field K]

/-- Conventional trace sum of length m. -/
def trace (m : Nat) (x : K) : K := tot m fun j ↦ x^(2^j)

/-- Two halves of the trace after entrywise scaling by (a+b)^(2^l+1). -/
def low (l : Nat) (c a b : K) : K :=
  tot l fun j ↦ c^(2^j) * (a+b)^(2^l+1-2^j)

def high (l k : Nat) (c a y : K) : K :=
  tot k fun t ↦ c^(2^l*2^t) * (a^(2^l)+y)^(2^k+1-2^t)

theorem high_poly (l k : Nat) (c a : K) : Poly (2^k+1) (high l k c a) := by
  unfold high
  apply Poly.sum
  intro i _
  exact ((Poly.translated (a^(2^l)) _).scale _).weaken (by
    have ha := Nat.two_pow_pos i
    have hb := Nat.two_pow_pos k
    omega)

theorem high_rank (l k : Nat) (c : K → K) :
    Factors (2^k+1) (fun a b ↦ high l k (c a) a (b^(2^l))) :=
  poly_factors _ (fun a ↦ high l k (c a) a) (fun b ↦ b^(2^l)) (fun _ ↦ high_poly _ _ _ _)

theorem low_power (l j : Nat) (x r c : K) (h : x*r = c) (hj : j < l) :
    x^(2^l+1) * r^(2^j) = c^(2^j) * x^(2^l+1-2^j) := by
  have e := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt hj)
  rw [← h, CommSemiring.mul_pow, Semiring.mul_assoc, CommSemiring.mul_comm (r^(2^j)),
    ← Semiring.mul_assoc, ← Semiring.pow_add, Nat.add_sub_of_le (by omega)]

theorem high_power (l k t : Nat) (x r c : K) (h : x*r = c) (ht : t < k)
    (period : x^(2^(l+k)) = x) :
    x^(2^l+1) * r^(2^(l+t)) =
      c^(2^l*2^t) * (x^(2^l))^(2^k+1-2^t) := by
  have e := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt ht)
  have a : 2^l*2^t + 2^l*(2^k+1-2^t) = 2^(l+k) + 2^l := by
    rw [← Nat.mul_add, Nat.add_sub_of_le (by omega), Nat.mul_add, Nat.mul_one, Nat.pow_add]
  rw [Nat.pow_add, ← h, CommSemiring.mul_pow, Semiring.mul_assoc,
    CommSemiring.mul_comm (r^(2^l*2^t)), ← Semiring.mul_assoc, ← pow_times x (2^l),
    ← Semiring.pow_add x, a, Semiring.pow_add x (2^(l+k)), period, Semiring.pow_succ]
  grind

variable [IsCharP K 2]

theorem trace_split (l k : Nat) (a b r c : K) (h : (a+b)*r = c)
    (period : ∀ x : K, x^(2^(l+k)) = x) :
    (a+b)^(2^l+1) * trace (l+k) r = low l c a b + high l k c a (b^(2^l)) := by
  unfold trace low high
  rw [tot_split, Semiring.left_distrib, ← tot_scale, ← tot_scale]
  congr 1
  · apply tot_congr
    exact fun i hi ↦ low_power l i (a+b) r c h hi
  · apply tot_congr
    intro i hi
    rw [← frobenius a b l]
    exact high_power l k i (a+b) r c h hi (period _)

theorem trace_bool (m : Nat) (period : ∀ x : K, x^(2^m) = x) (x : K) :
    trace m x = 0 ∨ trace m x = 1 := by
  have t (n : Nat) : (trace n x)^2 + x = trace n x + x^(2^n) := by
    unfold trace
    induction n with
    | zero => simp only [tot_zero, Nat.pow_zero]; grind
    | succ n ih =>
      rw [tot_step, Nat.pow_succ, pow_times]
      grind
  have h := t m
  rw [period] at h
  grind

theorem trace_linear (m : Nat) (x y : K) : trace m (x+y) = trace m x + trace m y := by
  simp only [trace, frobenius, tot_add]

end Trace

section Separate

variable [Field K] [IsCharP K 2]

/-- Scaling by (a+b)^(2^l+1) multiplies separated length by at most four. -/
theorem scale_length {r : Nat} {M : K → K → K} (h : Factors r M) (l : Nat) :
    Factors (4*r) (fun a b ↦ (a+b)^(2^l+1) * M a b) := by
  have a := h.scale (fun x ↦ x^(2^l+1)) (fun _ ↦ 1)
  have b := h.scale (fun x ↦ x^(2^l)) (fun y ↦ y)
  have c := h.scale (fun x ↦ x) (fun y ↦ y^(2^l))
  have d := h.scale (fun _ ↦ 1) (fun y ↦ y^(2^l+1))
  rw [show 4*r = (r+r)+(r+r) by omega]
  apply ((a.add b).add (c.add d)).eq
  intro x y
  rw [Semiring.pow_succ (x+y), frobenius, Semiring.pow_succ x (2^l),
    Semiring.pow_succ y (2^l)]
  grind

/-- Only one low trace summand can contribute to the indicated coefficients. -/
theorem low_term (ys : List K) (hy : ys.Nodup) (a c : K) (ha : a ∉ ys)
    (l : Nat) (hl : 2 ≤ l) (hw : 2^l < ys.length) (i : Nat)
    (hi : i < 2^l) (hm : 2 ≤ i % 4) (j : Nat) (hj : j < l) :
    coeff ys (fun y ↦ c^(2^j) * (a+y)^(2^l+1-2^j)) i =
      if j = 1 then c^2 * a^(2^l-1-i) else 0 := by
  rw [coeff_scale]
  by_cases hz : j = 0
  · subst j
    have e : (fun y ↦ (a+y)^(2^l+1-2^0)) = (fun y ↦ a^(2^l) + y^(2^l)) := by
      funext y
      rw [Nat.pow_zero, Nat.add_sub_cancel, frobenius]
    have u : coeff ys (fun _ ↦ a^(2^l)) i = 0 := by
      have v : (fun _ ↦ a^(2^l)) = (fun x : K ↦ a^(2^l) * x^0) := by
        funext x
        rw [Semiring.pow_zero, Semiring.mul_one]
      rw [v, coeff_scale, coeff_mono ys hy 0 i (by omega),
        ite_eq_right (by omega : i ≠ 0), Semiring.mul_zero]
    rw [e, coeff_add, u, coeff_mono ys hy _ i hw, ite_eq_right (by omega : i ≠ 2^l)]
    simp only [ite_eq_right (by decide : (0 : Nat) ≠ 1), Semiring.add_zero, Semiring.mul_zero]
  by_cases ho : j = 1
  · subst j
    have aeq (y : K) (h : y ∈ ys) : (a+y)^(2^l+1-2^1) = geom (2^l) a y := by
      rw [show 2^l+1-2^1 = 2^l-1 by omega]
      exact pow_geom _ _ _ (by intro he; exact ha (he.symm ▸ h))
    rw [coeff_congr ys _ _ _ aeq, coeff_geom ys hy _ i (by omega), ite_eq_left hi]
    simp
  have hd := four_divides l hl
  have hc := four_divides j (by omega)
  have le := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt hj)
  have pos := Nat.two_pow_pos j
  let v := (2^l-2^j)/4
  have e : 2^l+1-2^j = 4*v+1 := by unfold v; omega
  rw [ite_eq_right ho, e, coeff_four ys hy a v i (by omega) hm, Semiring.mul_zero]

theorem low_coeff (ys : List K) (hy : ys.Nodup) (a c : K) (ha : a ∉ ys)
    (l : Nat) (hl : 2 ≤ l) (hw : 2^l < ys.length) (i : Nat)
    (hi : i < 2^l) (hm : 2 ≤ i % 4) :
    coeff ys (low l c a) i = c^2 * a^(2^l-1-i) := by
  unfold low
  rw [coeff_tot ys l (fun j y ↦ c^(2^j) * (a+y)^(2^l+1-2^j))]
  refine Eq.trans ?_ (tot_single l 1 _ (by omega))
  apply tot_congr
  exact low_term ys hy a c ha l hl hw i hi hm

end Separate

/-- Enumerate the residues 0 and 1 modulo 4. -/
def pick (i : Nat) : Nat := 4 * (i/2) + i%2

theorem pick_inj (i j : Nat) : pick i = pick j ↔ i = j := by
  unfold pick
  omega

theorem pick_lt {i d : Nat} (hi : i < d/2) : pick i < d := by
  unfold pick
  omega

theorem residue {i l : Nat} (hi : i < 2^l/2) (hl : 2 ≤ l) :
    2 ≤ (2^l-1-pick i)%4 := by
  have t := pick_lt hi
  have a := four_divides l hl
  unfold pick at *
  omega

section Lower

variable [Field K] [IsCharP K 2]

/-- Recover a scaled monomial on the rows, then use row interpolation.
This turns the chosen block of coefficients into an identity matrix. -/
theorem double_coeff (l : Nat) (hl : 2 ≤ l) (xs ys : List K)
    (hx : xs.Nodup) (hy : ys.Nodup) (hw : 2^l < xs.length) (hv : 2^l < ys.length)
    (sep : ∀ a ∈ xs, a ∉ ys) (c : K → K) (hc : ∀ a ∈ xs, c a ≠ 0)
    (M : K → K → K) (agree : ∀ a ∈ xs, ∀ b ∈ ys, M a b = low l (c a) a b)
    (i j : Nat) (hj : j < 2^l/2) :
    coeff xs (fun a ↦ ((c a)^2)⁻¹ * coeff ys (M a) (2^l-1-pick j)) (pick i) =
      if i = j then 1 else 0 := by
  have t := pick_lt hj
  have pos := Nat.two_pow_pos l
  have ha (a : K) (ax : a ∈ xs) :
      ((c a)^2)⁻¹ * coeff ys (M a) (2^l-1-pick j) = a^(pick j) := by
    rw [coeff_congr ys _ _ _ (agree a ax),
      low_coeff ys hy a (c a) (sep a ax) l hl hv _ (by omega) (residue hj hl),
      show 2^l-1-(2^l-1-pick j) = pick j by omega]
    have nz : (c a)^2 ≠ 0 := by have := hc a ax; grind
    have inv := Field.mul_inv_cancel nz
    grind
  rw [coeff_congr xs _ (fun a ↦ a^(pick j)) _ ha, coeff_mono xs hx _ _ (by omega)]
  simp only [pick_inj]

omit [IsCharP K 2] in
theorem coeff_products (r i j : Nat) (xs ys : List K) (c : K → K)
    (u v : Nat → K → K) :
    coeff xs (fun a ↦ c a *
      coeff ys (fun b ↦ tot r (fun l ↦ u l a * v l b)) j) i =
      tot r (fun l ↦ coeff xs (fun a ↦ c a * u l a) i * coeff ys (v l) j) := by
  let f (l : Nat) (a : K) := c a * u l a * coeff ys (v l) j
  have e (a : K) : c a * coeff ys (fun b ↦ tot r (fun l ↦ u l a * v l b)) j =
      tot r (fun l ↦ f l a) := by
    rw [coeff_tot ys r (fun l b ↦ u l a * v l b), ← tot_scale]
    apply tot_congr
    intro l _
    unfold f
    rw [coeff_scale, Semiring.mul_assoc]
  rw [coeff_congr xs _ _ i (fun a _ ↦ e a), coeff_tot xs r f]
  apply tot_congr
  intro l _
  unfold f
  rw [coeff_right]

theorem low_length (l : Nat) (hl : 2 ≤ l) (xs ys : List K)
    (hx : xs.Nodup) (hy : ys.Nodup) (hw : 2^l < xs.length) (hv : 2^l < ys.length)
    (sep : ∀ a ∈ xs, a ∉ ys) (c : K → K) (hc : ∀ a ∈ xs, c a ≠ 0)
    (M : K → K → K) (agree : ∀ a ∈ xs, ∀ b ∈ ys, M a b = low l (c a) a b)
    {r : Nat} (fac : Factors r M) : 2^l/2 ≤ r := by
  obtain ⟨u, v, e⟩ := fac
  apply identity_rank _ _ (fun z i ↦ coeff xs (fun a ↦ ((c a)^2)⁻¹ * u z a) (pick i))
    (fun z j ↦ coeff ys (v z) (2^l-1-pick j))
  intro i _ j hj
  have t := double_coeff l hl xs ys hx hy hw hv sep c hc M agree i j hj
  have me : M = (fun a b ↦ tot r fun z ↦ u z a * v z b) := funext fun a ↦ funext (e a)
  rw [me, coeff_products] at t
  exact t

end Lower

/-- Choose the largest power of two strictly below the order of the block. -/
theorem choose_scales (w m : Nat) (hs : w ≤ 2^m) (hw : 64 * 2^m ≤ w*w) :
    ∃ l k, 2 ≤ l ∧ m = l+k ∧ 2^l < w ∧ w ≤ 2 * 2^l ∧
      16 * 2^k ≤ 2^l ∧ 64 ≤ w := by
  have pos := Nat.two_pow_pos m
  have wn : w ≠ 0 := by intro a; rw [a, Nat.mul_zero] at hw; omega
  have big := Nat.le_of_mul_le_mul_right (Nat.le_trans (Nat.mul_le_mul_left 64 hs) hw)
    (by omega : 0 < w)
  let l := (w-1).log2
  have nz : w-1 ≠ 0 := by omega
  have h₁ : 2^l < w := by have := Nat.log2_self_le nz; unfold l; omega
  have h₂ : w ≤ 2 * 2^l := by
    have e := Nat.lt_log2_self (n := w-1)
    rw [Nat.pow_succ] at e
    unfold l
    omega
  have h₃ : 2 ≤ l := (Nat.le_log2 nz).mpr (by omega)
  have h₄ : l < m := (Nat.log2_lt nz).mpr (by omega)
  refine ⟨l, m-l, h₃, by omega, h₁, h₂, ?_, big⟩
  have sq := Nat.le_trans hw (Nat.mul_le_mul h₂ h₂)
  have e : 2^m = 2^l * 2^(m-l) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
  rw [e] at sq
  have r : (4 * 2^l) * (16 * 2^(m-l)) ≤ (4 * 2^l) * 2^l := by
    calc
      _ = 64 * (2^l * 2^(m-l)) := by grind
      _ ≤ _ := sq
      _ = _ := by grind
  exact Nat.le_of_mul_le_mul_left r (Nat.mul_pos (by decide) (Nat.two_pow_pos l))

section Result

variable [Field K] [IsCharP K 2]

/-- The stronger intermediate inequality, before rounding the ranks. -/
theorem reciprocal_length (l k : Nat) (hl : 2 ≤ l) (xs ys : List K)
    (hx : xs.Nodup) (hy : ys.Nodup) (hw : 2^l < xs.length) (hv : 2^l < ys.length)
    (sep : ∀ a ∈ xs, a ∉ ys) (c : K → K) (hc : ∀ a ∈ xs, c a ≠ 0)
    (period : ∀ x : K, x^(2^(l+k)) = x)
    (M : K → K → K)
    (entry : ∀ a ∈ xs, ∀ b ∈ ys, M a b = trace (l+k) (c a / (a+b)))
    {r : Nat} (fac : Factors r M) : 2^l/2 ≤ 4*r + (2^k+1) := by
  have h := (scale_length fac l).add (high_rank l k c)
  refine low_length l hl xs ys hx hy hw hv sep c hc _ ?_ h
  intro a ha b hb
  have t : a+b ≠ 0 := by
    have : a ≠ b := by intro e; exact sep a ha (e.symm ▸ hb)
    grind
  have e : (a+b) * (c a / (a+b)) = c a := by grind
  rw [entry a ha b hb, trace_split l k a b _ _ e period]
  grind

/-- Elementary weighted trace rank bound, A4 (4) and A5 §2.1.

For any field of characteristic two satisfying x^(2^m)=x, choose w distinct
row and w distinct column labels with disjoint sets of values and nonzero
row weights. If w² ≥ 64·2^m and w ≤ 2^m, every separated representation
of the weighted trace matrix on the block has length at least w/32.
Both factors may have entries in the larger field. Their values away from
the given lists need not agree with the reciprocal trace formula. -/
theorem weighted_rank (m w : Nat) (xs ys : List K)
    (hx : xs.Nodup) (hy : ys.Nodup) (nx : xs.length = w) (ny : ys.length = w)
    (sep : ∀ a ∈ xs, a ∉ ys) (c : K → K) (hc : ∀ a ∈ xs, c a ≠ 0)
    (small : w ≤ 2^m) (large : 64 * 2^m ≤ w*w)
    (period : ∀ x : K, x^(2^m) = x)
    (M : K → K → K)
    (entry : ∀ a ∈ xs, ∀ b ∈ ys, M a b = trace m (c a / (a+b)))
    {r : Nat} (fac : Factors r M) : w ≤ 32*r := by
  obtain ⟨l, k, hl, e, h₁, h₂, h₃, h₄⟩ := choose_scales w m small large
  subst m
  have t := reciprocal_length l k hl xs ys hx hy (by omega) (by omega)
    sep c hc period M entry fac
  omega

end Result

end Branching.Weighted
