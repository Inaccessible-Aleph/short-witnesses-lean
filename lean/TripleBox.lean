import BranchingProofs

/-!
# Three independent strings and pairwise tests

The weights can have either sign and can depend on arbitrary pairs of strings.
All statements are finite rational inequalities.
-/
namespace Branching.Triple

variable {A B C X : Type} {P : Mass A} {Q : Mass B} {R : Mass C}

def eighth (x : Rat) := sq (sq (sq x))

theorem eighth_nonneg (x : Rat) : 0 ≤ eighth x := sq_nonneg _

theorem eighth_mono {x y : Rat} (hx : 0 ≤ x) (h : x ≤ y) : eighth x ≤ eighth y :=
  sq_mono (sq_nonneg _) (sq_mono (sq_nonneg _) (sq_mono hx h))

theorem jensen {D : Mass X} (d : IsAverage D) (f : X → Rat) :
    eighth (D f) ≤ D fun x ↦ eighth (f x) :=
  Rat.le_trans (sq_mono (sq_nonneg _) (d.fourth f)) (d.jensen fun x ↦ sq (sq (f x)))

theorem bounded_mul {x y : Rat} (hx : sq x ≤ 1) (hy : sq y ≤ 1) : sq (x * y) ≤ 1 := by
  rw [sq_mul]
  exact Rat.le_trans (product_mono (sq_nonneg _) (by decide) hx hy) (by decide +kernel)

def weighted (P : Mass A) (Q : Mass B) (R : Mass C) (K : A → B → C → Rat)
    (h : A → B → Rat) (f : A → C → Rat) (g : B → C → Rat) : Rat :=
  P fun a ↦ Q fun b ↦ h a b * R fun c ↦ (f a c * g b c) * K a b c

def squareKernel (K : A → B → C → Rat) (t : C × C) (a : A) (b : B) :=
  K a b t.1 * K a b t.2

def cube (P : Mass A) (Q : Mass B) (R : Mass C) (K : A → B → C → Rat) : Rat :=
  R.pair R fun t ↦ Mass.box P Q (squareKernel K t)

theorem cube_nonneg (P : Mass A) (Q : Mass B) (R : Mass C) (K : A → B → C → Rat) :
    0 ≤ cube P Q R K := (R.pair R).nonneg fun _ ↦ Mass.box_nonneg _ _ _

theorem box_bound (p : IsAverage P) (q : IsAverage Q)
    (f : A → Rat) (g : B → Rat) (K : A → B → Rat)
    (hf : ∀ a, sq (f a) ≤ 1) (hg : ∀ b, sq (g b) ≤ 1) :
    sq (sq (Mass.mixed P Q f g K)) ≤ Mass.box P Q K := by
  have l := sq_mono (P.nonneg fun a ↦ sq_nonneg (f a)) (p.bound hf)
  have r := sq_mono (Q.nonneg fun b ↦ sq_nonneg (g b)) (q.bound hg)
  have e : sq 1 = 1 := Rat.one_mul _
  rw [e] at l r
  have i := Rat.mul_le_mul_of_nonneg_right r (Mass.box_nonneg P Q K)
  rw [Rat.one_mul] at i
  have j := product_mono (sq_nonneg _) (Mass.box_nonneg P Q K) l i
  rw [Rat.one_mul] at j
  exact Rat.le_trans (Mass.box_cauchy p Q f g K) j

theorem le_eq {x y : Rat} (h : x = y) : x ≤ y := by rw [h]; exact Rat.le_refl

theorem double (p : IsAverage P) (q : IsAverage Q) (R : Mass C) (K : A → B → C → Rat)
    (h : A → B → Rat) (f : A → C → Rat) (g : B → C → Rat)
    (hh : ∀ a b, sq (h a b) ≤ 1) :
    sq (weighted P Q R K h f g) ≤ R.pair R fun t ↦
      Mass.mixed P Q (fun a ↦ f a t.1 * f a t.2)
        (fun b ↦ g b t.1 * g b t.2) (squareKernel K t) := by
  let D := P.pair Q
  let F (z : A × B) := R fun c ↦ (f z.1 c * g z.2 c) * K z.1 z.2 c
  have u := (p.pair q).bound (f := fun z ↦ sq (h z.1 z.2)) fun z ↦ hh z.1 z.2
  have v := Rat.mul_le_mul_of_nonneg_right u (D.nonneg fun z ↦ sq_nonneg (F z))
  rw [Rat.one_mul] at v
  refine Rat.le_trans (Rat.le_trans (D.cauchy (fun z ↦ h z.1 z.2) F) v) ?_
  apply le_eq
  unfold F
  simp only [R.expand]
  rw [(p.pair q).swap (R.pair R)]
  apply (R.pair R).congr
  intro t
  unfold Mass.mixed
  rw [Mass.pair_eval]
  apply P.congr
  intro a
  rw [← Q.scale]
  apply Q.congr
  intro b
  unfold squareKernel
  grind

/-- Three Cauchy–Schwarz steps eliminate all the pairwise weights. -/
theorem box_cauchy (p : IsAverage P) (q : IsAverage Q) (r : IsAverage R)
    (K : A → B → C → Rat) (h : A → B → Rat) (f : A → C → Rat) (g : B → C → Rat)
    (hh : ∀ a b, sq (h a b) ≤ 1) (hf : ∀ a c, sq (f a c) ≤ 1)
    (hg : ∀ b c, sq (g b c) ≤ 1) :
    eighth (weighted P Q R K h f g) ≤ cube P Q R K := by
  have l := sq_mono (sq_nonneg _) (double p q R K h f g hh)
  refine Rat.le_trans (sq_mono (sq_nonneg _) l) ?_
  refine Rat.le_trans ((r.pair r).fourth _) ?_
  apply (R.pair R).mono
  intro t
  exact box_bound p q _ _ _ (fun a ↦ bounded_mul (hf a t.1) (hf a t.2))
    (fun b ↦ bounded_mul (hg b t.1) (hg b t.2))

def face (K : A → B → C → Rat) (a : A × A) (b : B × B) (c : C) : Rat :=
  (K a.1 b.1 c * K a.1 b.2 c) * (K a.2 b.1 c * K a.2 b.2 c)

/-- The eight corners regroup into a square in the third direction. -/
theorem cube_expand (P : Mass A) (Q : Mass B) (r : IsAverage R) (K : A → B → C → Rat) :
    cube P Q R K = Q.pair Q fun b ↦ P.pair P fun a ↦ sq (R (face K a b)) := by
  unfold cube
  simp only [Mass.box_expand]
  rw [(r.pair r).swap (Q.pair Q)]
  apply (Q.pair Q).congr
  intro b
  rw [(r.pair r).swap (P.pair P)]
  apply (P.pair P).congr
  intro a
  rw [R.expand]
  apply (R.pair R).congr
  intro t
  unfold squareKernel face
  grind

end Branching.Triple
