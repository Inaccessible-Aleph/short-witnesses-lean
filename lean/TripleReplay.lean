import TripleBox
import CubeProgram

/-!
# Replaying three parts of a computation

Each reader only needs to be stable under changes outside its transcript.
Displacements can overlap, repeat a position, or cancel in pairs.
-/
namespace Branching.Program.Three

open TraceBias TraceBias.Cube Triple

variable {K A : Type}

/-- A full transcript restricted to the tested positions and the local decision. -/
abbrev View (K : Type) := List K × Bool

structure Reader (K : Type) where
  run : Bits K → View K
  stable : ∀ x y, (∀ i ∈ (run x).1, y i = x i) → run y = run x

def byTree (T : Tree K Bool) : Reader K := ⟨T.see, T.replay⟩

/-- Every sample acts on inputs. Its avoidance test is allowed to inspect all
sampled positions, including positions with zero net displacement. -/
structure Move (K A : Type) where
  law : Mass A
  avg : IsAverage law
  mask : A → Bits K
  avoids : A → List K → Bool
  off : ∀ a L, avoids a L = true → ∀ i ∈ L, mask a i = false

namespace Move

def act (P : Move K A) (a : A) (x : Bits K) : Bits K := fun i ↦ x i ^^ P.mask a i

def ok (P : Move K A) (a : A) (u v : View K) : Bool :=
  P.avoids a u.1 && P.avoids a v.1

def prob (P : Move K A) (u v : View K) : Rat := P.law fun a ↦ Leaf.bit (P.ok a u v)

def cut (P : Move K A) (d : Rat) (u v : View K) : Rat :=
  if d ≤ P.prob u v then d * (P.prob u v)⁻¹ else 0

def pass (P : Move K A) (d : Rat) (u v : View K) : Bool := decide (d ≤ P.prob u v)

theorem norm (P : Move K A) {d : Rat} (hd : 0 < d) (u v : View K) :
    P.cut d u v * P.prob u v = d * Leaf.bit (P.pass d u v) := by
  unfold cut pass Leaf.bit
  by_cases e : d ≤ P.prob u v
  · simp only [e, ↓reduceIte]
    rw [Rat.mul_assoc, Rat.inv_mul_cancel _ (Rat.ne_of_gt (show 0 < P.prob u v by grind))]
    simp
  · simp [e]

theorem cut_bound (P : Move K A) {d : Rat} (hd : 0 < d) (u v : View K) :
    sq (P.cut d u v) ≤ 1 := by
  unfold cut
  split
  · rename_i e
    have pos := Rat.inv_pos.mpr (show 0 < P.prob u v by grind)
    have h := Rat.mul_le_mul_of_nonneg_right e (Rat.le_of_lt pos)
    rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt (show 0 < P.prob u v by grind))] at h
    exact Rat.le_trans (sq_mono (Rat.le_of_lt (Rat.mul_pos hd pos)) h) (by decide +kernel)
  · decide +kernel

end Move

variable (P Q R : Move K A) (F G J : Reader K)

def total (x : Bits K) (a b c : A) : Bits K :=
  R.act c (Q.act b (P.act a x))

def tests (d : Rat) (u v w : View K) : Bool :=
  u.2 && v.2 && w.2 && P.pass d v w && Q.pass d w u && R.pass d u v

def edge (d : Rat) (a b : A) (u v : View K) : Rat :=
  Leaf.bit u.2 * (Leaf.bit (P.avoids a v.1) * Leaf.bit (Q.avoids b u.1)) * R.cut d u v

theorem bit_bound (b : Bool) : sq (Leaf.bit b) ≤ 1 := by cases b <;> decide +kernel

theorem edge_bound {d : Rat} (hd : 0 < d) (a b : A) (u v : View K) :
    sq (edge P Q R d a b u v) ≤ 1 :=
  bounded_mul (bounded_mul (bit_bound _) (bounded_mul (bit_bound _) (bit_bound _)))
    (R.cut_bound hd _ _)

def kernel (d : Rat) (a b c : A) (u v w : View K) : Rat :=
  edge P Q R d a b u v * (edge R P Q d c a w u * edge Q R P d b c v w)

def allowed (a b c : A) (u v w : View K) : Prop :=
  P.ok a v w = true ∧ Q.ok b w u = true ∧ R.ok c u v = true

theorem and_bit (a b : Bool) : Leaf.bit (a && b) = Leaf.bit a * Leaf.bit b := by
  cases a <;> cases b <;> simp [Leaf.bit]

theorem kernel_eq (d : Rat) (a b c : A) (u v w : View K) :
    kernel P Q R d a b c u v w =
      Leaf.bit (u.2 && v.2 && w.2) *
        ((P.cut d v w * Leaf.bit (P.ok a v w)) *
        ((Q.cut d w u * Leaf.bit (Q.ok b w u)) * (R.cut d u v * Leaf.bit (R.ok c u v)))) := by
  simp only [kernel, edge, Move.ok, and_bit]
  grind

theorem only_if {d : Rat} {a b c : A} {u v w : View K}
    (h : kernel P Q R d a b c u v w ≠ 0) : allowed P Q R a b c u v w := by
  rw [kernel_eq] at h
  refine ⟨?_, ?_, ?_⟩
  · cases e : P.ok a v w
    · simp [e, Leaf.bit] at h
    · rfl
  · cases e : Q.ok b w u
    · simp [e, Leaf.bit] at h
    · rfl
  · cases e : R.ok c u v
    · simp [e, Leaf.bit] at h
    · rfl

theorem prob_def (u v : View K) : (P.law fun a ↦ Leaf.bit (P.ok a u v)) = P.prob u v := rfl

theorem inserted {d : Rat} (hd : 0 < d) (u v w : View K) :
    (P.law fun a ↦ Q.law fun b ↦ R.law fun c ↦ kernel P Q R d a b c u v w) =
      d * d * d * Leaf.bit (tests P Q R d u v w) := by
  simp only [kernel_eq, Mass.scale, Mass.right, prob_def, Move.norm _ hd,
    tests, and_bit]
  grind

/-- At an allowed triple, each transcript agrees with the one produced
by using only that reader's own sample. Both implications are needed. -/
theorem transfer (x : Bits K) (a b c : A) {u v w : View K}
    (ok : allowed P Q R a b c u v w) :
    (F.run (total P Q R x a b c) = u ↔ F.run (P.act a x) = u) ∧
    (G.run (total P Q R x a b c) = v ↔ G.run (Q.act b x) = v) ∧
    (J.run (total P Q R x a b c) = w ↔ J.run (R.act c x) = w) := by
  have replay (T : Reader K) (t : View K) (y : Bits K) (h : T.run y = t)
      (z : Bits K) (same : ∀ k ∈ t.1, z k = y k) : T.run z = t := by
    subst t
    exact T.stable _ _ same
  have i := replay F u
  have j := replay G v
  have k := replay J w
  simp only [allowed, Move.ok, Bool.and_eq_true] at ok
  have e (l) (h : l ∈ u.1) : total P Q R x a b c l = P.act a x l := by
    simp [total, Move.act, Q.off b u.1 ok.2.1.2 l h, R.off c u.1 ok.2.2.1 l h]
  have f (l) (h : l ∈ v.1) : total P Q R x a b c l = Q.act b x l := by
    simp [total, Move.act, P.off a v.1 ok.1.1 l h, R.off c v.1 ok.2.2.2 l h]
  have g (l) (h : l ∈ w.1) : total P Q R x a b c l = R.act c x l := by
    simp [total, Move.act, P.off a w.1 ok.1.2 l h, Q.off b w.1 ok.2.1.1 l h]
  exact ⟨⟨fun h ↦ i _ h _ fun l hl ↦ (e l hl).symm, fun h ↦ i _ h _ e⟩,
    ⟨fun h ↦ j _ h _ fun l hl ↦ (f l hl).symm, fun h ↦ j _ h _ f⟩,
    ⟨fun h ↦ k _ h _ fun l hl ↦ (g l hl).symm, fun h ↦ k _ h _ g⟩⟩

theorem replay (d : Rat) (x : Bits K) (a b c : A) :
    let y := total P Q R x a b c
    kernel P Q R d a b c (F.run y) (G.run y) (J.run y) =
      kernel P Q R d a b c (F.run (P.act a x)) (G.run (Q.act b x)) (J.run (R.act c x)) := by
  intro y
  by_cases h : kernel P Q R d a b c (F.run y) (G.run y) (J.run y) = 0
  · rw [h]
    symm
    by_cases h' : kernel P Q R d a b c (F.run (P.act a x)) (G.run (Q.act b x))
        (J.run (R.act c x)) = 0
    · exact h'
    have t := transfer P Q R F G J x a b c (only_if P Q R h')
    have i : F.run y = F.run (P.act a x) := t.1.mpr rfl
    have j : G.run y = G.run (Q.act b x) := t.2.1.mpr rfl
    have k : J.run y = J.run (R.act c x) := t.2.2.mpr rfl
    rw [← i, ← j, ← k]
    exact h
  · have t := transfer P Q R F G J x a b c (only_if P Q R h)
    have i : F.run (P.act a x) = F.run y := t.1.mp rfl
    have j : G.run (Q.act b x) = G.run y := t.2.1.mp rfl
    have k : J.run (R.act c x) = J.run y := t.2.2.mp rfl
    rw [i, j, k]

def phase (χ : Bits K → Rat) (x : Bits K) (a b c : A) : Rat :=
  χ (total P Q R x a b c)

def centered (d : Rat) (χ : Bits K → Rat) (x : Bits K) : Rat :=
  weighted P.law Q.law R.law (phase P Q R χ x)
    (fun a b ↦ edge P Q R d a b (F.run (P.act a x)) (G.run (Q.act b x)))
    (fun a c ↦ edge R P Q d c a (J.run (R.act c x)) (F.run (P.act a x)))
    (fun b c ↦ edge Q R P d b c (G.run (Q.act b x)) (J.run (R.act c x)))

def score (d : Rat) (χ : Bits K → Rat) (x : Bits K) : Rat :=
  Leaf.bit (tests P Q R d (F.run x) (G.run x) (J.run x)) * χ x

variable {D : Mass (Bits K)}

/-- The sampling law at the original point is evaluated before changing the center. -/
theorem change_center (av : IsAverage D)
    (p : ∀ a, Preserves D (P.act a)) (q : ∀ b, Preserves D (Q.act b))
    (r : ∀ c, Preserves D (R.act c)) {d : Rat} (hd : 0 < d) (χ : Bits K → Rat) :
    d * d * d * D (score P Q R F G J d χ) = D (centered P Q R F G J d χ) := by
  let val (a b c : A) (x : Bits K) :=
    kernel P Q R d a b c (F.run x) (G.run x) (J.run x) * χ x
  let W := P.law.pair (Q.law.pair R.law)
  calc
    _ = D fun y ↦ W fun t ↦ val t.1 t.2.1 t.2.2 y := by
      rw [← D.scale]
      apply D.congr
      intro y
      simp only [W, Mass.pair_eval, val, Mass.right, inserted P Q R hd, score, Rat.mul_assoc]
    _ = D fun x ↦ W fun t ↦
        val t.1 t.2.1 t.2.2 (total P Q R x t.1 t.2.1 t.2.2) := by
      rw [av.swap W, av.swap W]
      apply W.congr
      rintro ⟨a, b, c⟩
      exact ((r c).comp ((q b).comp (p a)) (val a b c)).symm
    _ = _ := by
      apply D.congr
      intro x
      unfold centered weighted W
      simp only [Mass.pair_eval]
      apply P.law.congr
      intro a
      apply Q.law.congr
      intro b
      rw [← R.law.scale]
      apply R.law.congr
      intro c
      unfold val
      rw [replay P Q R F G J d x a b c]
      simp only [kernel, phase, Rat.mul_assoc]

/-- An adaptive test has small signed mass whenever the mean eight-corner
product for the chosen phase is small. -/
theorem estimate (av : IsAverage D)
    (p : ∀ a, Preserves D (P.act a)) (q : ∀ b, Preserves D (Q.act b))
    (r : ∀ c, Preserves D (R.act c)) {d : Rat} (hd : 0 < d) (χ : Bits K → Rat) :
    eighth (d * d * d * D (score P Q R F G J d χ)) ≤
      D fun x ↦ cube P.law Q.law R.law (phase P Q R χ x) := by
  rw [change_center P Q R F G J av p q r hd]
  refine Rat.le_trans (Triple.jensen av _) ?_
  apply D.mono
  intro x
  exact box_cauchy P.avg Q.avg R.avg _ _ _ _
    (fun a b ↦ edge_bound P Q R hd a b _ _) (fun a c ↦ edge_bound R P Q hd c a _ _)
    (fun b c ↦ edge_bound Q R P hd b c _ _)

end Branching.Program.Three
