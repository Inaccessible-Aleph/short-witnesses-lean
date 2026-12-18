import Std

/-!
# Finite estimates for Boolean branching programs

All probabilities, weights and averages are exact rationals.  No external package is
required.  The file starts with a normalized finite average, proves the two
Cauchy–Schwarz steps, and keeps the assumptions on the trial weights explicit.
-/

namespace Branching

variable {X Y A B J : Type}

/-- The square of a rational. -/
def sq (x : Rat) : Rat := x * x

theorem sq_nonneg (x : Rat) : 0 ≤ sq x := by
  rcases (Rat.le_total : 0 ≤ x ∨ x ≤ 0) with h | h
  · exact Rat.mul_nonneg h h
  · have hn : 0 ≤ -x := by grind
    have he : sq x = (-x) * (-x) := by unfold sq; grind
    rw [he]
    exact Rat.mul_nonneg hn hn

theorem sq_mono {x y : Rat} (hx : 0 ≤ x) (h : x ≤ y) : sq x ≤ sq y :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h hx)
    (Rat.mul_le_mul_of_nonneg_right h (Rat.le_trans hx h))

theorem sum_mono {x y u v : Rat} (h : x ≤ y) (k : u ≤ v) : x + u ≤ y + v := by
  grind

/-- Positive linear functional on a discrete space. It need not have mass one. -/
structure Mass (X : Type) where
  eval : (X → Rat) → Rat
  add : ∀ f g, eval (fun x ↦ f x + g x) = eval f + eval g
  scale : ∀ (a : Rat) f, eval (fun x ↦ a * f x) = a * eval f
  mono : ∀ f g, (∀ x, f x ≤ g x) → eval f ≤ eval g

instance : CoeFun (Mass X) (fun _ ↦ (X → Rat) → Rat) := ⟨Mass.eval⟩

namespace Mass

variable (P : Mass X)

theorem congr {f g : X → Rat} (h : ∀ x, f x = g x) : P f = P g :=
  congrArg P.eval (funext h)

theorem zero : P (fun _ ↦ 0) = 0 := by
  have h := P.scale 0 (fun _ ↦ 0)
  simpa using h

theorem nonneg {f : X → Rat} (h : ∀ x, 0 ≤ f x) : 0 ≤ P f := by
  rw [← P.zero]
  exact P.mono _ _ h

theorem right (f : X → Rat) (a : Rat) : P (fun x ↦ f x * a) = P f * a := by
  rw [Rat.mul_comm (P f) a, ← P.scale]
  exact P.congr fun x ↦ Rat.mul_comm _ _

theorem sub (f g : X → Rat) : P (fun x ↦ f x - g x) = P f - P g := by
  have h (x : X) : f x - g x = f x + (-1) * g x := by grind
  simp only [h, P.add, P.scale]
  grind

/-- Composition of two independent masses. -/
def pair (Q : Mass Y) : Mass (X × Y) where
  eval f := P fun x ↦ Q fun y ↦ f (x, y)
  add f g := by simp only [Q.add, P.add]
  scale a f := by simp only [Q.scale, P.scale]
  mono f g h := P.mono _ _ fun x ↦ Q.mono _ _ fun y ↦ h (x, y)

theorem pair_eval (Q : Mass Y) (f : X × Y → Rat) :
    P.pair Q f = P fun x ↦ Q fun y ↦ f (x, y) := rfl

/-- Cauchy–Schwarz for an unnormalized nonnegative mass, including zero mass.
The proof averages a nonnegative two-point determinant square. -/
theorem cauchy (f g : X → Rat) :
    sq (P fun x ↦ f x * g x) ≤ (P fun x ↦ sq (f x)) * (P fun x ↦ sq (g x)) := by
  have h : 0 ≤ P (fun x ↦ P (fun y ↦
      sq (f x) * sq (g y) + sq (g x) * sq (f y) - (2 * (f x * g x)) * (f y * g y))) := by
    apply P.nonneg
    intro x
    apply P.nonneg
    intro y
    have he : sq (f x) * sq (g y) + sq (g x) * sq (f y) -
        (2 * (f x * g x)) * (f y * g y) = sq (f x * g y - g x * f y) := by
      unfold sq
      grind
    rw [he]
    exact sq_nonneg _
  simp only [P.sub, P.add, P.scale, P.right] at h
  let a := P fun x ↦ sq (f x)
  let b := P fun x ↦ sq (g x)
  let c := P fun x ↦ f x * g x
  change 0 ≤ a * b + b * a - 2 * c * c at h
  change c * c ≤ a * b
  have e : a * b + b * a - 2 * c * c = 2 * (a * b - c * c) := by grind
  rw [e] at h
  grind

/-- Unweighted counting measure on a finite list. Multiplicity is intentional. -/
def count : List X → Mass X
  | [] => ⟨fun _ ↦ 0, by intros; grind, by intros; grind, by intros; exact Rat.le_refl⟩
  | x :: xs =>
    let Q := count xs
    { eval := fun f ↦ f x + Q f
      add := by
        intro f g
        rw [Q.add]
        grind
      scale := by
        intro a f
        rw [Q.scale]
        grind
      mono := fun f g h ↦ sum_mono (h x) (Q.mono f g h) }

theorem count_nil (f : X → Rat) : count [] f = 0 := rfl

theorem count_cons (x : X) (xs : List X) (f : X → Rat) :
    count (x :: xs) f = f x + count xs f := rfl

theorem commute_count (xs : List Y) (f : X → Y → Rat) :
    (P fun x ↦ count xs (f x)) = count xs (fun y ↦ P fun x ↦ f x y) := by
  induction xs with
  | nil => simp only [count_nil, P.zero]
  | cons y ys ih => simp only [count_cons, P.add, ih]

/-- Normalizing factor for a list. -/
def size (xs : List X) : Rat := count xs (fun _ ↦ 1)

theorem size_pos {xs : List X} (h : xs ≠ []) : 0 < size xs := by
  cases xs with
  | nil => exact False.elim (h rfl)
  | cons x xs =>
    have ht := (count xs).nonneg (f := fun _ ↦ 1) (by intro; decide)
    unfold size
    rw [count_cons]
    grind

end Mass

/-- A normalized mass that can be interchanged with other finite summations. -/
structure IsAverage (P : Mass X) : Prop where
  one : P (fun _ ↦ 1) = 1
  swap : ∀ {Y : Type} (Q : Mass Y) (f : X → Y → Rat),
    (P fun x ↦ Q (f x)) = Q (fun y ↦ P fun x ↦ f x y)

namespace Mass

/-- Reweight a mass by a nonnegative density. -/
def tilt (P : Mass X) (w : X → Rat) (hw : ∀ x, 0 ≤ w x) : Mass X where
  eval f := P fun x ↦ w x * f x
  add f g := by simp only [Rat.mul_add, P.add]
  scale a f := by
    rw [← P.scale]
    apply P.congr
    intro x
    grind
  mono f g h := P.mono _ _ fun x ↦ Rat.mul_le_mul_of_nonneg_left (h x) (hw x)

/-- Uniform average, including multiplicities, on a nonempty list. -/
def uniform (xs : List X) (h : xs ≠ []) : Mass X :=
  (count xs).tilt (fun _ ↦ (size xs)⁻¹)
    fun _ ↦ Rat.le_of_lt (Rat.inv_pos.mpr (size_pos h))

theorem uniform_eval (xs : List X) (h : xs ≠ []) (f : X → Rat) :
    uniform xs h f = (size xs)⁻¹ * count xs f := (count xs).scale _ _

theorem uniform_avg (xs : List X) (h : xs ≠ []) : IsAverage (uniform xs h) where
  one := by
    rw [uniform_eval]
    exact Rat.inv_mul_cancel _ (Rat.ne_of_gt (size_pos h))
  swap := by
    intro Y Q f
    simp only [uniform_eval, Q.scale, Q.commute_count]

end Mass

namespace IsAverage

variable {P : Mass X} {Q : Mass Y}

theorem const (p : IsAverage P) (a : Rat) : P (fun _ ↦ a) = a := by
  have e := P.scale a (fun _ ↦ 1)
  rw [p.one] at e
  simpa using e

theorem pair (p : IsAverage P) (q : IsAverage Q) : IsAverage (P.pair Q) where
  one := by simp only [Mass.pair_eval, q.one, p.one]
  swap := by
    intro Z R f
    change (P fun x ↦ Q fun y ↦ R fun z ↦ f (x, y) z) =
      R fun z ↦ P fun x ↦ Q fun y ↦ f (x, y) z
    simp only [q.swap R, p.swap R]

theorem jensen (p : IsAverage P) (f : X → Rat) :
    sq (P f) ≤ P (fun x ↦ sq (f x)) := by
  have h := P.cauchy (fun _ ↦ 1) f
  have e : sq 1 = 1 := Rat.one_mul _
  simpa only [e, p.one, Rat.one_mul] using h

theorem bound (p : IsAverage P) {f : X → Rat} {b : Rat} (h : ∀ x, f x ≤ b) :
    P f ≤ b := by
  have u := P.mono f (fun _ ↦ b) h
  rw [p.const] at u
  exact u

end IsAverage

namespace Mass

/-- Square of a sum as a sum over independent copies. -/
theorem expand (P : Mass X) (f : X → Rat) :
    sq (P f) = P.pair P (fun t ↦ f t.1 * f t.2) := by
  simp only [sq, pair_eval, P.scale, P.right]

/-- The four-corner average written as a sum of squares. -/
def box (P : Mass A) (Q : Mass B) (K : A → B → Rat) : Rat :=
  Q.pair Q fun t ↦ sq (P fun a ↦ K a t.1 * K a t.2)

/-- A two-sided weighted average. -/
def mixed (P : Mass A) (Q : Mass B) (f : A → Rat) (g : B → Rat) (K : A → B → Rat) :
    Rat := P fun a ↦ f a * (Q fun b ↦ g b * K a b)

variable {P : Mass A}

theorem box_nonneg (P : Mass A) (Q : Mass B) (K : A → B → Rat) : 0 ≤ box P Q K :=
  (Q.pair Q).nonneg fun _ ↦ sq_nonneg _

theorem box_expand (P : Mass A) (Q : Mass B) (K : A → B → Rat) :
    box P Q K =
      (Q.pair Q fun b ↦ P.pair P fun a ↦
        (K a.1 b.1 * K a.1 b.2) * (K a.2 b.1 * K a.2 b.2)) := by
  unfold box
  apply (Q.pair Q).congr
  intro b
  exact P.expand _

theorem inner_expand (p : IsAverage P) (Q : Mass B) (g : B → Rat) (K : A → B → Rat) :
    (P fun a ↦ sq (Q fun b ↦ g b * K a b)) =
      (Q.pair Q fun t ↦ (g t.1 * g t.2) * (P fun a ↦ K a t.1 * K a t.2)) := by
  calc
    _ = P (fun a ↦ Q.pair Q fun t ↦
        (g t.1 * g t.2) * (K a t.1 * K a t.2)) := by
      apply P.congr
      intro a
      rw [Q.expand]
      apply (Q.pair Q).congr
      intro t
      grind
    _ = _ := by rw [p.swap (Q.pair Q)]; simp only [P.scale]

theorem tensor_square (Q : Mass B) (g : B → Rat) :
    (Q.pair Q fun t ↦ sq (g t.1 * g t.2)) = sq (Q fun b ↦ sq (g b)) := by
  rw [Q.expand]
  apply (Q.pair Q).congr
  intro t
  unfold sq
  grind

/-- Two Cauchy–Schwarz inequalities. This is the unrooted finite form of A4 §4.1. -/
theorem box_cauchy (p : IsAverage P) (Q : Mass B)
    (f : A → Rat) (g : B → Rat) (K : A → B → Rat) :
    sq (sq (mixed P Q f g K)) ≤
      sq (P fun a ↦ sq (f a)) * (sq (Q fun b ↦ sq (g b)) * box P Q K) := by
  let u (a : A) := Q fun b ↦ g b * K a b
  let v (t : B × B) := g t.1 * g t.2
  let z (t : B × B) := P fun a ↦ K a t.1 * K a t.2
  let r := P fun a ↦ sq (f a)
  let s := Q fun b ↦ sq (g b)
  have h₁ : sq (mixed P Q f g K) ≤ r * (P fun a ↦ sq (u a)) := P.cauchy f u
  have h₂ : sq (P fun a ↦ sq (u a)) ≤ sq s * box P Q K := by
    change sq (P fun a ↦ sq (Q fun b ↦ g b * K a b)) ≤ _
    unfold s
    rw [inner_expand p Q g K, ← tensor_square Q g]
    exact (Q.pair Q).cauchy v z
  have he (r d : Rat) : sq (r * d) = sq r * sq d := by unfold sq; grind
  have h₃ := sq_mono (sq_nonneg _) h₁
  rw [he] at h₃
  exact Rat.le_trans h₃ (Rat.mul_le_mul_of_nonneg_left h₂ (sq_nonneg r))

end Mass

theorem sq_mul (a b : Rat) : sq (a * b) = sq a * sq b := by unfold sq; grind

theorem product_mono {x y a b : Rat} (hx : 0 ≤ x) (hb : 0 ≤ b)
    (h : x ≤ a) (k : y ≤ b) : x * y ≤ a * b :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_left k hx) (Rat.mul_le_mul_of_nonneg_right h hb)

theorem IsAverage.fourth {P : Mass X} (p : IsAverage P) (f : X → Rat) :
    sq (sq (P f)) ≤ P (fun x ↦ sq (sq (f x))) :=
  Rat.le_trans (sq_mono (sq_nonneg _) (p.jensen f)) (p.jensen fun x ↦ sq (f x))

namespace Record

variable {D : Mass X} {P : Mass A} {Q : Mass B} {V : Mass J}

/-- The blue trial and sign are evaluated at the shifted input. -/
def corner (shift : A → B → X → X) (T : X → J → Rat) (x : X) (j : J) (a : A) (b : B) :
    Rat := T (shift a b x) j

/-- A4 (14). The product of the two red weights is invariant for each fixed pair
of directions. Neither weight is required to be invariant separately. -/
theorem change_base (d : IsAverage D) (v : IsAverage V)
    (shift : A → B → X → X) (u : X → A → Rat) (w : X → B → Rat)
    (g f : X → Rat) (T : X → J → Rat)
    (red : ∀ x, (P.pair Q fun t ↦ u x t.1 * w x t.2) = g x)
    (blue : ∀ x, (V fun j ↦ T x j) = f x)
    (preserve : ∀ a b (F : X → Rat), (D fun x ↦ F (shift a b x)) = D F)
    (stable : ∀ x a b, u (shift a b x) a * w (shift a b x) b = u x a * w x b) :
    (D fun x ↦ g x * f x) =
      (D.pair V fun z ↦ P.mixed Q (u z.1) (w z.1) (corner shift T z.1 z.2)) := by
  let L := P.pair Q
  calc
    _ = (D fun x ↦ L fun t ↦ u x t.1 * w x t.2 * f x) := by
      apply D.congr
      intro x
      rw [L.right, red]
    _ = (D fun x ↦ L fun t ↦ u x t.1 * w x t.2 * f (shift t.1 t.2 x)) := by
      rw [d.swap L, d.swap L]
      apply L.congr
      intro t
      rw [← preserve t.1 t.2 (fun x ↦ u x t.1 * w x t.2 * f x)]
      apply D.congr
      intro x
      rw [stable]
    _ = _ := by
      rw [Mass.pair_eval]
      apply D.congr
      intro x
      have h (j : J) : P.mixed Q (u x) (w x) (corner shift T x j) =
          L (fun t ↦ u x t.1 * w x t.2 * T (shift t.1 t.2 x) j) := by
        unfold L Mass.mixed
        rw [Mass.pair_eval]
        apply P.congr
        intro a
        rw [← Q.scale]
        apply Q.congr
        intro b
        exact (Rat.mul_assoc _ _ _).symm
      simp only [h, v.swap L, V.scale, blue]

/-- A4 (15), without fourth roots. It permits distinct bounds on the two row
weights and distinct distributions for their directions. -/
theorem estimate (d : IsAverage D) (p : IsAverage P) (v : IsAverage V)
    (shift : A → B → X → X) (u : X → A → Rat) (w : X → B → Rat)
    (g f : X → Rat) (T : X → J → Rat) (r s : Rat)
    (red : ∀ x, (P.pair Q fun t ↦ u x t.1 * w x t.2) = g x)
    (blue : ∀ x, (V fun j ↦ T x j) = f x)
    (preserve : ∀ a b (F : X → Rat), (D fun x ↦ F (shift a b x)) = D F)
    (stable : ∀ x a b, u (shift a b x) a * w (shift a b x) b = u x a * w x b)
    (hu : ∀ x, (P fun a ↦ sq (u x a)) ≤ r)
    (hw : ∀ x, (Q fun b ↦ sq (w x b)) ≤ s) :
    sq (sq (D fun x ↦ g x * f x)) ≤
      sq r * sq s * (D.pair V fun z ↦ P.box Q (corner shift T z.1 z.2)) := by
  rw [change_base d v shift u w g f T red blue preserve stable]
  let k (z : X × J) := corner shift T z.1 z.2
  let m (z : X × J) := P.mixed Q (u z.1) (w z.1) (k z)
  refine Rat.le_trans ((d.pair v).fourth m) ?_
  rw [← (D.pair V).scale]
  apply (D.pair V).mono
  intro z
  let x := z.1
  have h := Mass.box_cauchy p Q (u x) (w x) (k z)
  rw [← Rat.mul_assoc] at h
  have e := sq_mono (P.nonneg fun a ↦ sq_nonneg (u x a)) (hu x)
  have l := sq_mono (Q.nonneg fun b ↦ sq_nonneg (w x b)) (hw x)
  have hl := product_mono (sq_nonneg _) (sq_nonneg s) e l
  exact Rat.le_trans h (Rat.mul_le_mul_of_nonneg_right hl (Mass.box_nonneg P Q (k z)))

end Record

/-- A finite mixture representation of an input distribution. The conditional laws
may overlap. What matters is that they realize exactly the indicated average. -/
structure Split (D : Mass X) (L : Type) where
  out : Mass L
  leaf : L → Mass X
  normalized : IsAverage out
  conditional : ∀ l, IsAverage (leaf l)
  disintegrate : ∀ f, D f = out (fun l ↦ leaf l f)

namespace Leaf

variable {D : Mass X} {V : Mass J} {L R : Type}

/-- Indicator in the coefficient field. -/
def bit (b : Bool) : Rat := if b then 1 else 0

theorem bit_pos (b : Bool) : 0 ≤ bit b := by cases b <;> simp [bit] <;> grind

/-- A leaf first averages the phase over its own unconditional free coordinates.
A small leaf is instead controlled by the mean weight of successful tests. -/
theorem cap (bad small : Bool) (a W δ η s : Rat)
    (ha : 0 ≤ a) (hw : a ≤ W) (hd : 0 ≤ δ) (he : 0 ≤ η)
    (hs : s ≤ 1)
    (tiny : small = true → a ≤ W * δ)
    (cancel : bad = false → small = false → s ≤ η) :
    a * s ≤ W * (bit bad + δ + η) := by
  have hW := Rat.le_trans ha hw
  have h₁ : a * s ≤ a := by
    have h := Rat.mul_le_mul_of_nonneg_left hs ha
    simpa using h
  cases bad with
  | true =>
    have h : 1 ≤ bit true + δ + η := by simp [bit]; grind
    have h₂ := Rat.mul_le_mul_of_nonneg_left h hW
    rw [Rat.mul_one] at h₂
    exact Rat.le_trans h₁ (Rat.le_trans hw h₂)
  | false =>
    cases small with
    | true =>
      have h : δ ≤ bit false + δ + η := by simp [bit]; grind
      exact Rat.le_trans h₁
        (Rat.le_trans (tiny rfl) (Rat.mul_le_mul_of_nonneg_left h hW))
    | false =>
      have h : η ≤ bit false + δ + η := by simp [bit]; grind
      exact Rat.le_trans (product_mono ha he hw (cancel rfl rfl))
        (Rat.mul_le_mul_of_nonneg_left h hW)

/-- Finite form of the three contributions in A4 (16). The factorization on a
conditional leaf is stated for each test index j, without any independence across
the four simulations. Only the common tests are averaged. -/
theorem average {H : Mass R} (h : IsAverage H) (v : IsAverage V)
    (split : R → Split D L) (trial : R → X → J → Rat)
    (phase : R → X → Rat) (weight : R → L → J → Rat)
    (bad : R → Bool) (small : R → L → Bool) (W b δ η : Rat)
    (hW : 0 ≤ W) (hd : 0 ≤ δ) (he : 0 ≤ η)
    (hb : (H fun r ↦ bit (bad r)) ≤ b)
    (one : ∀ r x, phase r x ≤ 1)
    (matchLeaf : ∀ r l j, ((split r).leaf l fun x ↦ trial r x j) =
      weight r l j * (split r).leaf l (phase r))
    (pos : ∀ r l j, 0 ≤ weight r l j)
    (max : ∀ r l j, weight r l j ≤ W)
    (tiny : ∀ r l, small r l = true → V (weight r l) ≤ W * δ)
    (cancel : ∀ r l, bad r = false → small r l = false →
      (split r).leaf l (phase r) ≤ η) :
    (H fun r ↦ D.pair V fun z ↦ trial r z.1 z.2) ≤ W * (b + δ + η) := by
  have hr (r : R) : (D.pair V fun z ↦ trial r z.1 z.2) ≤
      W * (bit (bad r) + δ + η) := by
    rw [Mass.pair_eval, (split r).disintegrate]
    apply (split r).normalized.bound
    intro l
    let Q := (split r).leaf l
    have a : (Q fun x ↦ V (trial r x)) = V (weight r l) * Q (phase r) := by
      rw [((split r).conditional l).swap V, ← V.right]
      exact V.congr fun j ↦ matchLeaf r l j
    rw [a]
    exact cap (bad r) (small r l) _ W δ η _
      (V.nonneg (pos r l)) (v.bound (max r l)) hd he
      (((split r).conditional l).bound (one r)) (tiny r l) (cancel r l)
  refine Rat.le_trans (H.mono _ _ hr) ?_
  rw [H.scale, H.add, H.add, h.const, h.const]
  apply Rat.mul_le_mul_of_nonneg_left _ hW
  exact sum_mono (sum_mono hb Rat.le_refl) Rat.le_refl

end Leaf

namespace Record

variable {D : Mass X} {P : Mass A} {Q : Mass B} {V : Mass J} {L : Type}

/-- The order of the four directions matches the iterated square in box_expand. -/
abbrev Four (A B : Type) := (B × B) × (A × A)

/-- The distribution of two copies of each row direction. -/
def directions (P : Mass A) (Q : Mass B) : Mass (Four A B) :=
  (Q.pair Q).pair (P.pair P)

/-- Product of the four trial-weighted values before taking absolute values. -/
def four (shift : A → B → X → X) (T : X → J → Rat) (r : Four A B) (x : X) (j : J) :
    Rat :=
  let K := corner shift T x j
  (K r.2.1 r.1.1 * K r.2.1 r.1.2) * (K r.2.2 r.1.1 * K r.2.2 r.1.2)

theorem four_average (d : IsAverage D) (v : IsAverage V)
    (P : Mass A) (Q : Mass B) (shift : A → B → X → X) (T : X → J → Rat) :
    (D.pair V fun z ↦ P.box Q (corner shift T z.1 z.2)) =
      (directions P Q fun r ↦ D.pair V fun z ↦ four shift T r z.1 z.2) := by
  rw [← (d.pair v).swap (directions P Q)]
  apply (D.pair V).congr
  intro z
  exact Mass.box_expand _ _ _

/-- A4 (14)–(16) as a single finite statement.

Red: the normalized row weights factor, remain stable when shifting, and have
bounded second moments. Blue: a common trial, a mixture of leaves for each fixed
quadruple, and the indicated small-leaf or phase-cancellation bound. No absolute
value is taken inside the phase average, even for the leaves with many free bits. -/
theorem local_bound (d : IsAverage D) (p : IsAverage P) (q : IsAverage Q) (v : IsAverage V)
    (shift : A → B → X → X) (u : X → A → Rat) (w : X → B → Rat)
    (g f : X → Rat) (T : X → J → Rat) (r s : Rat)
    (red : ∀ x, (P.pair Q fun t ↦ u x t.1 * w x t.2) = g x)
    (blue : ∀ x, (V fun j ↦ T x j) = f x)
    (preserve : ∀ a b (F : X → Rat), (D fun x ↦ F (shift a b x)) = D F)
    (stable : ∀ x a b, u (shift a b x) a * w (shift a b x) b = u x a * w x b)
    (hu : ∀ x, (P fun a ↦ sq (u x a)) ≤ r)
    (hw : ∀ x, (Q fun b ↦ sq (w x b)) ≤ s)
    (split : Four A B → Split D L)
    (phase : Four A B → X → Rat) (weight : Four A B → L → J → Rat)
    (bad : Four A B → Bool) (small : Four A B → L → Bool) (W b δ η : Rat)
    (hW : 0 ≤ W) (hd : 0 ≤ δ) (he : 0 ≤ η)
    (hb : (directions P Q fun t ↦ Leaf.bit (bad t)) ≤ b)
    (one : ∀ t x, phase t x ≤ 1)
    (matchLeaf : ∀ t l j, ((split t).leaf l fun x ↦ four shift T t x j) =
      weight t l j * (split t).leaf l (phase t))
    (pos : ∀ t l j, 0 ≤ weight t l j)
    (max : ∀ t l j, weight t l j ≤ W)
    (tiny : ∀ t l, small t l = true → V (weight t l) ≤ W * δ)
    (cancel : ∀ t l, bad t = false → small t l = false →
      (split t).leaf l (phase t) ≤ η) :
    sq (sq (D fun x ↦ g x * f x)) ≤ sq r * sq s * (W * (b + δ + η)) := by
  have h := estimate d p v shift u w g f T r s red blue preserve stable hu hw
  rw [four_average d v] at h
  refine Rat.le_trans h (Rat.mul_le_mul_of_nonneg_left ?_
    (Rat.mul_nonneg (sq_nonneg r) (sq_nonneg s)))
  have norm : IsAverage (directions P Q) := (q.pair q).pair (p.pair p)
  exact Leaf.average norm v split (four shift T) phase weight bad small W b δ η
    hW hd he hb one matchLeaf pos max tiny cancel

end Record

namespace Multiplicity

variable {D : Mass X} {Q : Mass B} {L : Type}

/-- Per-path contributions to the red list. The weight can include an indicator
that the path is compatible with the specified input. -/
def red (P : Mass L) (r : X → L → Rat) (x : X) : Rat := P (r x)

/-- The two short probes, with both orders and also equal probes allowed. -/
def paired (P : Mass L) (r : X → L → Rat) (v : L → B → Rat)
    (x : X) (b b' : B) : Rat :=
  P fun l ↦ r x l * (v l b * v l b')

/-- One path at a time. Once the selected short probe avoids the path, moving
the input preserves that path's matching weight. -/
theorem move_one (d : IsAverage D) (q : IsAverage Q)
    (shift : B → X → X) (r : X → Rat) (v : B → Rat) (f : X → Rat)
    (norm : Q v = 1)
    (preserve : ∀ b (F : X → Rat), (D fun x ↦ F (shift b x)) = D F)
    (stable : ∀ x b, r (shift b x) * v b = r x * v b) :
    (D fun x ↦ Q fun b ↦ r x * v b * f (shift b x)) = D (fun x ↦ r x * f x) := by
  rw [d.swap Q]
  calc
    _ = (Q fun b ↦ D fun x ↦ r x * v b * f x) := by
      apply Q.congr
      intro b
      rw [← preserve b (fun x ↦ r x * v b * f x)]
      apply D.congr
      intro x
      rw [stable]
    _ = _ := by simp only [q.swap D, Q.right, Q.scale, norm, Rat.mul_one]

/-- B6 (5), the first identity. The mass on paths need not be normalized and
the test function is arbitrary, with no sign condition. -/
theorem independent (d : IsAverage D) (q : IsAverage Q)
    (P : Mass L) (shift : B → X → X) (r : X → L → Rat) (v : L → B → Rat) (f : X → Rat)
    (norm : ∀ l, Q (v l) = 1)
    (preserve : ∀ b (F : X → Rat), (D fun x ↦ F (shift b x)) = D F)
    (stable : ∀ x l b, r (shift b x) l * v l b = r x l * v l b) :
    (D fun x ↦ Q fun b ↦ Q fun b' ↦ paired P r v x b b' * f (shift b x)) =
      (D fun x ↦ red P r x * f x) := by
  simp only [paired, red, ← P.right, q.swap P, d.swap P]
  apply P.congr
  intro l
  simp only [Q.right, Q.scale, norm, Rat.mul_one]
  exact move_one d q shift (fun x ↦ r x l) (v l) f (norm l) preserve
    (fun x b ↦ stable x l b)

/-- B6 (5), the diagonal. The constant c is the reciprocal success probability. -/
theorem diagonal (d : IsAverage D) (q : IsAverage Q)
    (P : Mass L) (shift : B → X → X) (r : X → L → Rat) (v : L → B → Rat) (f : X → Rat)
    (c : Rat) (norm : ∀ l, Q (v l) = 1)
    (self : ∀ l b, v l b * v l b = c * v l b)
    (preserve : ∀ b (F : X → Rat), (D fun x ↦ F (shift b x)) = D F)
    (stable : ∀ x l b, r (shift b x) l * v l b = r x l * v l b) :
    (D fun x ↦ Q fun b ↦ paired P r v x b b * f (shift b x)) =
      c * (D fun x ↦ red P r x * f x) := by
  simp only [paired, red, ← P.right, q.swap P, d.swap P]
  rw [← P.scale]
  apply P.congr
  intro l
  have h (x : X) (b : B) :
      r x l * (v l b * v l b) * f (shift b x) = c * (r x l * v l b * f (shift b x)) := by
    rw [self]
    grind
  simp only [h, Q.scale, D.scale]
  rw [move_one d q shift (fun x ↦ r x l) (v l) f (norm l) preserve
    (fun x b ↦ stable x l b)]

/-- The squared bound in B6 (6). It follows by Cauchy–Schwarz for the
unnormalized mass of compatible paths, without selecting a path at the input. -/
theorem norm_bound (q : IsAverage Q) (P : Mass L) (r : X → L → Rat)
    (v : L → B → Rat) (c : Rat) (x : X) (pos : ∀ l, 0 ≤ r x l)
    (moment : ∀ l, (Q fun b ↦ sq (v l b)) = c) :
    (Q.pair Q fun t ↦ sq (paired P r v x t.1 t.2)) ≤ sq (red P r x) * sq c := by
  let A := P.tilt (r x) pos
  let g (t : B × B) (l : L) := v l t.1 * v l t.2
  have ha : A (fun _ ↦ 1) = red P r x := by
    change (P fun l ↦ r x l * 1) = P (r x)
    simp
  have step (t : B × B) :
      sq (paired P r v x t.1 t.2) ≤ red P r x * (A fun l ↦ sq (g t l)) := by
    have h := A.cauchy (fun _ ↦ 1) (g t)
    have he : sq 1 = 1 := Rat.one_mul _
    simp only [he, ha, Rat.one_mul] at h
    exact h
  refine Rat.le_trans ((Q.pair Q).mono _ _ step) ?_
  rw [(Q.pair Q).scale, (q.pair q).swap A]
  have h (l : L) : (Q.pair Q fun t ↦ sq (g t l)) = sq c := by
    unfold g
    rw [Q.tensor_square, moment]
  simp only [h]
  change red P r x * (P fun l ↦ r x l * sq c) ≤ _
  rw [P.right]
  unfold red sq
  grind

end Multiplicity

namespace Multiplicity

variable {D : Mass X}

/-- The four-term arithmetic mean inequality. Signed functions are allowed. -/
theorem four_point (a b c d : Rat) :
    4 * ((a * b) * (c * d)) ≤
      (sq (sq a) + sq (sq b)) + (sq (sq c) + sq (sq d)) := by
  have h := sq_nonneg (sq a - sq b)
  have k := sq_nonneg (sq c - sq d)
  have l := sq_nonneg (a * b - c * d)
  have e : (sq (sq a) + sq (sq b)) + (sq (sq c) + sq (sq d)) -
      4 * ((a * b) * (c * d)) =
      (sq (sq a - sq b) + sq (sq c - sq d)) + 2 * sq (a * b - c * d) := by
    unfold sq
    grind
  have : 0 ≤ (sq (sq a) + sq (sq b)) + (sq (sq c) + sq (sq d)) -
      4 * ((a * b) * (c * d)) := by
    rw [e]
    grind
  grind

/-- B6 (10). All four shifted fourth moments agree. Pointwise AM–GM is enough. -/
theorem shifted_four (D : Mass X) (w : X → Rat) (u v s t : X → X)
    (hu : ∀ F : X → Rat, (D fun x ↦ F (u x)) = D F)
    (hv : ∀ F : X → Rat, (D fun x ↦ F (v x)) = D F)
    (hs : ∀ F : X → Rat, (D fun x ↦ F (s x)) = D F)
    (ht : ∀ F : X → Rat, (D fun x ↦ F (t x)) = D F) :
    (D fun x ↦ (w (u x) * w (v x)) * (w (s x) * w (t x))) ≤
      D (fun x ↦ sq (sq (w x))) := by
  let f (x : X) := sq (sq (w x))
  have h := D.mono _ _ (fun x ↦ four_point (w (u x)) (w (v x)) (w (s x)) (w (t x)))
  rw [D.scale, D.add, D.add, D.add, hu f, hv f, hs f, ht f] at h
  change _ ≤ D f
  grind

end Multiplicity

namespace Multiplicity

variable {D : Mass X} {P : Mass A} {Q : Mass B} {V : Mass J} {L : Type}

/-- Expectation over a short direction after choosing a long direction. -/
def response (Q : Mass B) (shift : A → B → X → X) (T : X → J → Rat) (v : L → B → Rat)
    (x : X) (j : J) (a : A) (l : L) : Rat :=
  Q fun b ↦ v l b * T (shift a b x) j

/-- The change of variables preceding B6 (4). The two probes have mean one on
each path. With zero total weight this is still an equality. -/
theorem change_paths (d : IsAverage D) (p : IsAverage P) (h : IsAverage V)
    (M : Mass L) (shift : A → B → X → X) (r : X → L → Rat)
    (u : L → A → Rat) (v : L → B → Rat) (T : X → J → Rat) (f : X → Rat)
    (hu : ∀ l, P (u l) = 1) (hv : ∀ l, Q (v l) = 1)
    (blue : ∀ x, V (T x) = f x)
    (preserve : ∀ a b (F : X → Rat), (D fun x ↦ F (shift a b x)) = D F)
    (stable : ∀ x l a b,
      (r (shift a b x) l * u l a) * v l b = (r x l * u l a) * v l b) :
    (D fun x ↦ red M r x * f x) =
      (D fun x ↦ V fun j ↦ P fun a ↦ M fun l ↦
        r x l * (u l a * response Q shift T v x j a l)) := by
  unfold red
  simp only [← M.right, d.swap M, h.swap M, p.swap M]
  apply M.congr
  intro l
  have normal (x : X) :
      (P.pair Q fun t ↦ (r x l * u l t.1) * v l t.2) = r x l := by
    simp only [Mass.pair_eval, Q.scale, hv, Rat.mul_one, P.scale, hu]
  rw [Record.change_base d h shift (fun x a ↦ r x l * u l a) (fun _ ↦ v l)
    (fun x ↦ r x l) f T normal blue preserve (fun x a b ↦ stable x l a b)]
  simp only [Mass.pair_eval, Mass.mixed, Record.corner, Rat.mul_assoc, response]

/-- A dependence on the input can be retained in the path weights by using a
single nonnegative mass for the entire first Cauchy–Schwarz step. -/
theorem weighted_first (D : Mass X) (h : IsAverage V) (P : Mass A)
    (M : Mass L) (r : X → L → Rat) (u : L → A → Rat) (g : X → J → A → L → Rat) (c : Rat)
    (pos : ∀ x l, 0 ≤ r x l)
    (p : IsAverage P) (moment : ∀ l, (P fun a ↦ sq (u l a)) = c) :
    sq (D fun x ↦ V fun j ↦ P fun a ↦ M fun l ↦ r x l * (u l a * g x j a l)) ≤
      ((D fun x ↦ red M r x) * c) *
        (D fun x ↦ V fun j ↦ P fun a ↦ M fun l ↦ r x l * sq (g x j a l)) := by
  let R := (D.pair (V.pair (P.pair M))).tilt
    (fun z ↦ r z.1 z.2.2.2) (fun z ↦ pos _ _)
  let e (z : X × J × A × L) := u z.2.2.2 z.2.2.1
  let t (z : X × J × A × L) := g z.1 z.2.1 z.2.2.1 z.2.2.2
  have a : (R fun z ↦ sq (e z)) = (D fun x ↦ red M r x) * c := by
    change (D fun x ↦ V fun _ ↦ P fun s ↦ M fun l ↦ r x l * sq (u l s)) = _
    simp only [p.swap M, P.scale, moment, h.const, M.right, D.right, red]
  have b := R.cauchy e t
  rw [a] at b
  exact b

/-- B6 (4). The reciprocal success probability c is used once. -/
theorem first_bound (d : IsAverage D) (p : IsAverage P) (h : IsAverage V)
    (M : Mass L) (shift : A → B → X → X) (r : X → L → Rat)
    (u : L → A → Rat) (v : L → B → Rat) (T : X → J → Rat) (f : X → Rat) (c : Rat)
    (pos : ∀ x l, 0 ≤ r x l)
    (hu : ∀ l, P (u l) = 1) (hv : ∀ l, Q (v l) = 1)
    (moment : ∀ l, (P fun a ↦ sq (u l a)) = c)
    (blue : ∀ x, V (T x) = f x)
    (preserve : ∀ a b (F : X → Rat), (D fun x ↦ F (shift a b x)) = D F)
    (stable : ∀ x l a b,
      (r (shift a b x) l * u l a) * v l b = (r x l * u l a) * v l b) :
    sq (D fun x ↦ red M r x * f x) ≤
      ((D fun x ↦ red M r x) * c) *
        (D fun x ↦ V fun j ↦ P fun a ↦ M fun l ↦ r x l * sq (response Q shift T v x j a l)) := by
  rw [change_paths d p h M shift r u v T f hu hv blue preserve stable]
  exact weighted_first D h P M r u (response Q shift T v) c pos p moment

end Multiplicity

namespace Polar

open Lean.Grind

variable {K I : Type} [CommRing K] [IsCharP K 2]

/-- The sign attached to a Boolean phase. -/
def sign (b : Bool) : Rat := if b then -1 else 1

theorem sign_mul (b c : Bool) : sign (b ^^ c) = sign b * sign c := by
  cases b <;> cases c <;> simp [sign] <;> grind

theorem sign_sq (b : Bool) : sq (sign b) = 1 := by
  cases b <;> simp [sign, sq] <;> grind

/-- Double differencing in characteristic two. -/
theorem cubic (x u v : K) :
    x^3 + (x + u)^3 + (x + v)^3 + (x + u + v)^3 = u * v * (u + v) := by
  grind

/-- Four shifts can overlap and the two directions need not coincide in size. -/
theorem four_shifts (x a b c d : K) :
    ((x + a + b)^3 + (x + a + d)^3) + ((x + c + b)^3 + (x + c + d)^3) =
      (a + c) * (b + d) * ((a + c) + (b + d)) := by
  grind

/-- The field element under the trace in A4 (1), with the pivot coefficient
and suffix factor grouped together. -/
def form (rows : List I) (w x a b : I → K) : K :=
  (rows.map fun i ↦ w i * (x i + a i + b i)^3).sum

/-- The field element under the trace in A4 (6). -/
def second (rows : List I) (w a b c d : I → K) : K :=
  (rows.map fun i ↦ w i * ((a i + c i) * (b i + d i) * ((a i + c i) + (b i + d i)))).sum

theorem form_identity (rows : List I) (w x a b c d : I → K) :
    (form rows w x a b + form rows w x a d) +
      (form rows w x c b + form rows w x c d) = second rows w a b c d := by
  unfold form second
  induction rows with
  | nil => simp only [List.map_nil, List.sum_nil]; grind
  | cons i is ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [← ih, ← four_shifts (x i)]
    grind

/-- The four-corner product of Boolean signs in A4 (6). Only additivity of
the trace is used. -/
theorem sign_identity (tr : K → Bool) (linear : ∀ x y, tr (x + y) = (tr x ^^ tr y))
    (rows : List I) (w x a b c d : I → K) :
    (sign (tr (form rows w x a b)) * sign (tr (form rows w x a d))) *
      (sign (tr (form rows w x c b)) * sign (tr (form rows w x c d))) =
      sign (tr (second rows w a b c d)) := by
  rw [← form_identity rows w x]
  simp only [linear, sign_mul]

end Polar

namespace Bias

open scoped Classical

variable {D : Mass X} {P : Mass Y} {n : Nat}

/-- Indicator of a proposition. -/
noncomputable def flag (p : Prop) : Rat := if p then 1 else 0

/-- Each bit can be flipped while preserving all later bits and the measure.
An upper triangular system of pivot translations is sufficient. -/
def Toggles (D : Mass X) (h : X → Fin n → Bool) : Prop :=
  ∀ i, ∃ u : X → X, (∀ f, (D fun x ↦ f (u x)) = D f) ∧
    (∀ x, h (u x) i = !(h x i)) ∧ (∀ x j, i < j → h (u x) j = h x j)

theorem toggle_tail {h : X → Fin (n + 1) → Bool} (v : Toggles D h) :
    Toggles D (fun x j ↦ h x j.succ : X → Fin n → Bool) := by
  intro i
  obtain ⟨u, m, a, b⟩ := v i.succ
  exact ⟨u, m, a, fun x j hj ↦ b x j.succ (Fin.succ_lt_succ_iff.mpr hj)⟩

theorem reduce_flag {h g : Fin (n + 1) → Bool} (k : Fin (n + 1) → Bool)
    (a : g 0 = !(h 0)) (b : ∀ j : Fin n, g j.succ = h j.succ) :
    flag (h = k) + flag (g = k) =
      flag ((fun j : Fin n ↦ h j.succ) = (fun j : Fin n ↦ k j.succ)) := by
  have e : h = k ↔ h 0 = k 0 ∧
      (fun j : Fin n ↦ h j.succ) = (fun j : Fin n ↦ k j.succ) := by
    constructor
    · intro hk
      subst k
      exact ⟨rfl, rfl⟩
    · rintro ⟨hz, hs⟩
      funext i
      exact Fin.cases hz (fun j ↦ congrFun hs j) i
  have f : g = k ↔ h 0 ≠ k 0 ∧
      (fun j : Fin n ↦ h j.succ) = (fun j : Fin n ↦ k j.succ) := by
    constructor
    · intro hk
      subst k
      exact ⟨by grind, (funext b).symm⟩
    · rintro ⟨hz, hs⟩
      funext i
      have hf : g 0 = k 0 := by
        rw [a]
        revert hz
        cases h 0 <;> cases k 0 <;> simp
      exact Fin.cases hf (fun j ↦ (b j).trans (congrFun hs j)) i
  unfold flag
  rw [e, f]
  split <;> split <;> split <;> grind

/-- Exact fiber size in probability form. No division and no real powers. -/
theorem fiber (d : IsAverage D) (h : X → Fin n → Bool) (v : Toggles D h)
    (k : Fin n → Bool) :
    (2 : Rat)^n * (D fun x ↦ flag (h x = k)) = 1 := by
  induction n with
  | zero =>
    have e (x : X) : h x = k := funext fun i ↦ Fin.elim0 i
    simp only [flag, e, ite_true, d.one, Rat.mul_one]
    rfl
  | succ n ih =>
    obtain ⟨u, m, a, b⟩ := v 0
    let H : X → Fin n → Bool := fun x j ↦ h x j.succ
    let K : Fin n → Bool := fun j ↦ k j.succ
    have h₂ : (D fun x ↦ flag (H x = K)) =
        2 * D (fun x ↦ flag (h x = k)) := by
      have t (x : X) : flag (h x = k) + flag (h (u x) = k) = flag (H x = K) :=
        reduce_flag k (a x) (fun j ↦ b x _ j.succ_pos)
      have l := D.congr t
      rw [D.add, m (fun x ↦ flag (h x = k))] at l
      grind
    rw [Rat.pow_succ, Rat.mul_assoc, ← h₂]
    exact ih H (toggle_tail v) K

end Bias

namespace Bias

open scoped Classical

variable {D : Mass X} {P : Mass Y} {n : Nat}

theorem nonneg_pow_two (n : Nat) : 0 ≤ (2 : Rat)^n := by
  induction n with
  | zero => change 0 ≤ (1 : Rat); decide
  | succ n ih =>
    rw [Rat.pow_succ]
    exact Rat.mul_nonneg ih (by decide)

theorem flip_zero (P : Mass Y) (f : Y → Rat) (r : Y → Y)
    (preserve : ∀ g, (P fun y ↦ g (r y)) = P g)
    (flip : ∀ y, f (r y) = -f y) : P f = 0 := by
  have a (y : Y) : f (r y) = -1 * f y := by rw [flip]; grind
  have e := preserve f
  simp only [a, P.scale] at e
  grind

theorem sign_upper {s : Rat} (hs : sq s = 1) : s ≤ 1 := by
  have h := sq_nonneg (s - 1)
  have e : sq (s - 1) = sq s - 2 * s + 1 := by unfold sq; grind
  rw [e, hs] at h
  grind

/-- The affine-in-the-rows case of A4 (7). The bits h include possible linear
shifts. Apply this estimate to both signs for the two-sided bound. -/
theorem affine (d : IsAverage D) (p : IsAverage P) (h : X → Fin n → Bool)
    (v : Toggles D h) (f : X → Y → Rat) (hf : ∀ x y, sq (f x y) = 1)
    (row : ∀ i, ∃ r : Y → Y, (∀ g, (P fun y ↦ g (r y)) = P g) ∧
      ∀ x y, f x (r y) = Polar.sign (h x i) * f x y) :
    (2 : Rat)^n * (D fun x ↦ P (f x)) ≤ 1 := by
  let k : Fin n → Bool := fun _ ↦ false
  have a (x : X) : P (f x) ≤ flag (h x = k) := by
    by_cases e : h x = k
    · rw [flag, ite_eq_left e]
      exact p.bound fun y ↦ sign_upper (hf x y)
    rw [flag, ite_eq_right e]
    have t : ∃ i, h x i = true := by
      apply Classical.byContradiction
      intro h₀
      apply e
      funext i
      change h x i = false
      cases q : h x i with
      | false => rfl
      | true => exact False.elim (h₀ ⟨i, q⟩)
    obtain ⟨i, hi⟩ := t
    obtain ⟨r, pr, fr⟩ := row i
    have u : P (f x) = 0 := by
      apply flip_zero P (f x) r pr
      intro y
      rw [fr, hi]
      simp [Polar.sign]
      grind
    rw [u]
    exact Rat.le_refl
  have b := Rat.mul_le_mul_of_nonneg_left (D.mono _ _ a) (nonneg_pow_two n)
  rw [fiber d h v k] at b
  exact b

/-- A row flip may have a factor depending on the row itself. In a product
of two copies its square disappears. This permits arbitrary pure-row terms. -/
def RowAction (P : Mass Y) (h : X → Fin n → Bool) (f : X → Y → Rat) : Prop :=
  ∀ i, ∃ (r : Y → Y) (b : Y → Rat), (∀ g, (P fun y ↦ g (r y)) = P g) ∧
    (∀ y, sq (b y) = 1) ∧ ∀ x y, f x (r y) = b y * Polar.sign (h x i) * f x y

theorem row_dot (p : IsAverage P) (h : X → Fin n → Bool) (f : X → Y → Rat)
    (hf : ∀ x y, sq (f x y) = 1) (row : RowAction P h f) (x z : X) :
    (P fun y ↦ f x y * f z y) ≤ flag (h x = h z) := by
  by_cases e : h x = h z
  · rw [flag, ite_eq_left e]
    apply p.bound
    intro y
    apply sign_upper
    rw [sq_mul, hf, hf, Rat.one_mul]
  rw [flag, ite_eq_right e]
  have t : ∃ i, h x i ≠ h z i := by
    apply Classical.byContradiction
    intro h₀
    exact e (funext fun i ↦ Classical.byContradiction fun a ↦ h₀ ⟨i, a⟩)
  obtain ⟨i, hi⟩ := t
  obtain ⟨r, b, pr, sb, fr⟩ := row i
  have hs : Polar.sign (h x i) * Polar.sign (h z i) = -1 := by
    revert hi
    cases h x i <;> cases h z i <;> simp [Polar.sign]
  have u : (P fun y ↦ f x y * f z y) = 0 := by
    apply flip_zero P _ r pr
    intro y
    rw [fr, fr]
    have a : b y * Polar.sign (h x i) * f x y * (b y * Polar.sign (h z i) * f z y) =
        sq (b y) * (Polar.sign (h x i) * Polar.sign (h z i)) * (f x y * f z y) := by
      unfold sq
      grind
    rw [a, sb, hs]
    grind
  rw [u]
  exact Rat.le_refl

/-- A5 (5) and A6 (3) in the form 2^r · bias² ≤ 1. -/
theorem quadratic (d : IsAverage D) (p : IsAverage P) (h : X → Fin n → Bool)
    (v : Toggles D h) (f : X → Y → Rat) (hf : ∀ x y, sq (f x y) = 1)
    (row : RowAction P h f) :
    (2 : Rat)^n * sq (D fun x ↦ P (f x)) ≤ 1 := by
  rw [d.swap P]
  have u := Rat.mul_le_mul_of_nonneg_left
    (p.jensen (fun y ↦ D fun x ↦ f x y)) (nonneg_pow_two n)
  refine Rat.le_trans u ?_
  simp only [D.expand, p.swap (D.pair D)]
  rw [Mass.pair_eval, ← D.scale]
  apply d.bound
  intro x
  rw [← fiber d h v (h x)]
  apply Rat.mul_le_mul_of_nonneg_left _ (nonneg_pow_two n)
  apply D.mono
  intro z
  have a := row_dot p h f hf row x z
  rwa [eq_comm (a := h x)] at a

end Bias

end Branching
