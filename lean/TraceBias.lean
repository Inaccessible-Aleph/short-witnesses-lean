import BranchingProofs
import WeightedRank

/-!
# Binary pivots and cancellation on a weighted reciprocal trace block

This file connects the separated-length lower bound and the two finite
averaging inequalities. Pivoting uses only genuine column translations and
their compositions. The row sign can have an additional pure-row factor.
-/

open Lean.Grind

namespace Branching.TraceBias

open Weighted

variable {K X Y : Type}

/-- View a Boolean entry in the field. -/
def value [Field K] (b : Bool) : K := if b then 1 else 0

/-- The Boolean matrix has a length-r separated expansion on this block.
Only the restrictions of the field functions to xs and ys matter. -/
def Short [Field K] (xs ys : List K) (M : K → K → Bool) (r : Nat) : Prop :=
  ∃ T : K → K → K, Factors r T ∧ ∀ a ∈ xs, ∀ b ∈ ys, T a b = value (M a b)

/-- Binary elimination by adding the product of one column and one row. -/
def sweep (M : K → K → Bool) (p q : K) (a b : K) : Bool :=
  M a b ^^ (M a q && M p b)

section Shorter

variable [Field K] {xs ys : List K} {M : K → K → Bool}

theorem zero_short (h : ∀ a ∈ xs, ∀ b ∈ ys, M a b = false) (r : Nat) : Short xs ys M r := by
  refine ⟨fun _ _ ↦ 0, ⟨fun _ _ ↦ 0, fun _ _ ↦ 0, ?_⟩, ?_⟩
  · intro a b
    simp only [Semiring.zero_mul, tot_empty]
  · intro a ha b hb
    rw [h a ha b hb]
    rfl

theorem pivot_exists {r : Nat} (h : ¬Short xs ys M r) :
    ∃ a ∈ xs, ∃ b ∈ ys, M a b = true := by
  apply Classical.byContradiction
  intro k
  apply h
  apply zero_short
  intro a ha b hb
  cases e : M a b with
  | false => rfl
  | true => exact False.elim (k ⟨a, ha, b, hb, e⟩)

variable [IsCharP K 2]

theorem undo_sweep (p q a b : K) (M : K → K → Bool) :
    value (sweep M p q a b) + (value (M a q) : K) * value (M p b) = value (M a b) := by
  unfold sweep
  cases M a b <;> cases M a q <;> cases M p b <;> simp [value] <;> grind

theorem undo_length (p q : K) {r : Nat} (h : Short xs ys (sweep M p q) r) :
    Short xs ys M (r+1) := by
  obtain ⟨T, t, e⟩ := h
  let A (a b : K) : K := value (M a q) * value (M p b)
  have u : Factors 1 A := by
    refine ⟨fun _ a ↦ value (M a q), fun _ b ↦ value (M p b), ?_⟩
    intro a b
    simp only [A, tot]
    grind
  refine ⟨_, t.add u, ?_⟩
  intro a ha b hb
  change T a b + A a b = _
  rw [e a ha b hb]
  exact undo_sweep p q a b M

end Shorter

/-- Translation of a probability space, as an identity on all averages. -/
def Preserves (D : Mass X) (u : X → X) : Prop := ∀ f, (D fun x ↦ f (u x)) = D f

/-- Each column corresponds to a translation. It adds the column to all row
labels and preserves a collection of features fixed at previous pivots. -/
def Actions {Z : Type} (D : Mass X) (xs ys : List K) (M : K → K → Bool)
    (h : X → K → Bool) (g : X → Z) : Prop :=
  ∀ b ∈ ys, ∃ u : X → X, Preserves D u ∧ (∀ x, g (u x) = g x) ∧
    ∀ x a, a ∈ xs → h (u x) a = (h x a ^^ M a b)

/-- Witness independent flips while also preserving all earlier features. -/
def Pivots {Z : Type} (D : Mass X) (xs : List K) (h : X → K → Bool)
    (g : X → Z) (n : Nat) : Prop :=
  ∃ a : Fin n → K, (∀ i, a i ∈ xs) ∧
    ∀ i, ∃ u : X → X, Preserves D u ∧ (∀ x, g (u x) = g x) ∧
      (∀ x, h (u x) (a i) = !(h x (a i))) ∧
      ∀ x j, i < j → h (u x) (a j) = h x (a j)

section Elimination

variable {D : Mass X} {xs ys : List K} {M : K → K → Bool} {h : X → K → Bool}
variable {Z : Type} {g : X → Z}

theorem Preserves.comp {u v : X → X} (a : Preserves D u) (b : Preserves D v) :
    Preserves D (fun x ↦ u (v x)) := by
  intro f
  exact (b (fun x ↦ f (u x))).trans (a f)

theorem Actions.kill (act : Actions D xs ys M h g) (p q : K)
    (hp : p ∈ xs) (hq : q ∈ ys) (key : M p q = true) :
    Actions D xs ys (sweep M p q) h (fun x ↦ (g x, h x p)) := by
  intro b hb
  obtain ⟨u, m, a, e⟩ := act b hb
  cases t : M p b with
  | false =>
    refine ⟨u, m, ?_, ?_⟩
    · intro x
      simp [a, e x p hp, t]
    · intro x i hi
      simp [sweep, e x i hi, t]
  | true =>
    obtain ⟨v, n, c, d⟩ := act q hq
    refine ⟨fun x ↦ v (u x), n.comp m, ?_, ?_⟩
    · intro x
      simp [a, c, d _ p hp, e x p hp, t, key]
    · intro x i hi
      rw [d _ i hi, e _ i hi]
      simp only [sweep, t, Bool.and_true, Bool.xor_assoc]

theorem Pivots.extend {n : Nat} (p : K) (hp : p ∈ xs)
    (s : Pivots D xs h (fun x ↦ (g x, h x p)) n)
    (u : X → X) (pu : Preserves D u) (gu : ∀ x, g (u x) = g x)
    (hu : ∀ x, h (u x) p = !(h x p)) : Pivots D xs h g (n+1) := by
  obtain ⟨l, hl, fl⟩ := s
  let a : Fin (n+1) → K := Fin.lastCases p l
  have al : a (Fin.last n) = p := Fin.lastCases_last
  have ac (i : Fin n) : a i.castSucc = l i := Fin.lastCases_castSucc i
  refine ⟨a, ?_, ?_⟩
  · intro i
    induction i using Fin.lastCases with
    | last => rw [al]; exact hp
    | cast j => rw [ac]; exact hl j
  · intro i
    induction i using Fin.lastCases with
    | last =>
      rw [al]
      exact ⟨u, pu, gu, hu, fun _ j hj ↦ False.elim (by have := Fin.val_last n; omega)⟩
    | cast i =>
      obtain ⟨v, pv, gv, hv, w⟩ := fl i
      refine ⟨v, pv, (fun x ↦ congrArg Prod.fst (gv x)), ?_, ?_⟩
      · intro x
        rw [ac]
        exact hv x
      · intro x j
        induction j using Fin.lastCases with
        | last =>
          intro _
          rw [al]
          exact congrArg Prod.snd (gv x)
        | cast j =>
          intro hj
          rw [ac]
          exact w x j (Fin.castSucc_lt_castSucc_iff.mp hj)

/-- Either a short representation exists or Gaussian elimination produces
binary translations for the requested number of independent labels. -/
theorem pivots_or_short [Field K] [IsCharP K 2] (n : Nat)
    (act : Actions D xs ys M h g) :
    Pivots D xs h g n ∨ ∃ r, r < n ∧ Short xs ys M r := by
  induction n generalizing Z M with
  | zero =>
    left
    exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    by_cases z : Short xs ys M 0
    · exact Or.inr ⟨0, by omega, z⟩
    obtain ⟨p, hp, q, hq, key⟩ := pivot_exists z
    rcases ih (act.kill p q hp hq key) with good | ⟨r, hr, short⟩
    · left
      obtain ⟨u, pu, gu, t⟩ := act q hq
      apply Pivots.extend p hp good u pu gu
      intro x
      rw [t x p hp, key, Bool.xor_true]
    · exact Or.inr ⟨r+1, by omega, undo_length p q short⟩

end Elimination

section WeightedBlock

variable [Field K] [IsCharP K 2]

/-- The numerical and finite field hypotheses used for one weighted block. -/
structure Block (K : Type) [Field K] (m w : Nat) where
  xs : List K
  ys : List K
  hx : xs.Nodup
  hy : ys.Nodup
  nx : xs.length = w
  ny : ys.length = w
  sep : ∀ a ∈ xs, a ∉ ys
  c : K → K
  nonzero : ∀ a ∈ xs, c a ≠ 0
  small : w ≤ 2^m
  large : 64 * 2^m ≤ w*w
  period : ∀ x : K, x^(2^m) = x

namespace Block

open scoped Classical

variable {m w : Nat} {D : Mass X} {P : Mass Y}

/-- Evaluate the trace as a Boolean value on the two given lists. -/
noncomputable def matrix (B : Block K m w) (a b : K) : Bool :=
  decide (trace m (B.c a / (a+b)) = 1)

theorem matrix_value (B : Block K m w) (a b : K) :
    (value (B.matrix a b) : K) = trace m (B.c a / (a+b)) := by
  unfold matrix value
  rcases trace_bool m B.period (B.c a / (a+b)) with e | e
  · simp only [e, decide_eq_true_eq, ite_eq_right Field.zero_ne_one]
  · simp only [e, decide_eq_true_eq, ite_true]

/-- Any Boolean block with the prescribed single-column translations has at
least ceil(w/32) independent row labels. -/
theorem pivot_labels (B : Block K m w) (h : X → K → Bool)
    (act : Actions D B.xs B.ys B.matrix h (fun _ ↦ ())) :
    ∃ a : Fin ((w+31)/32) → K, (∀ i, a i ∈ B.xs) ∧
      Bias.Toggles D (fun x i ↦ h x (a i)) := by
  rcases pivots_or_short ((w+31)/32) act with good | ⟨r, hr, N, fac, eq⟩
  · obtain ⟨a, ha, t⟩ := good
    refine ⟨a, ha, ?_⟩
    intro i
    obtain ⟨u, pu, _, hu, hj⟩ := t i
    exact ⟨u, pu, hu, hj⟩
  · have on (a : K) (ha : a ∈ B.xs) (b : K) (hb : b ∈ B.ys) :
        N a b = trace m (B.c a / (a+b)) :=
      (eq a ha b hb).trans (B.matrix_value a b)
    have t := weighted_rank m w B.xs B.ys B.hx B.hy B.nx B.ny B.sep B.c B.nonzero
      B.small B.large B.period N on fac
    omega

/-- A4 (7) from a weighted reciprocal block. The action hypotheses are just
the effects of flipping one column or one row on the corresponding phases. -/
theorem affine_bias (B : Block K m w) (d : IsAverage D) (p : IsAverage P)
    (h : X → K → Bool) (f : X → Y → Rat) (hf : ∀ x y, sq (f x y) = 1)
    (cols : Actions D B.xs B.ys B.matrix h (fun _ ↦ ()))
    (rows : ∀ a ∈ B.xs, ∃ r : Y → Y, Preserves P r ∧
      ∀ x y, f x (r y) = Polar.sign (h x a) * f x y) :
    (2 : Rat)^((w+31)/32) * (D fun x ↦ P (f x)) ≤ 1 := by
  obtain ⟨a, ha, v⟩ := B.pivot_labels h cols
  exact Bias.affine d p _ v f hf (fun i ↦ rows _ (ha i))

/-- A5 (5) with arbitrary pure terms, again using elementary weighted rank. -/
theorem quadratic_bias (B : Block K m w) (d : IsAverage D) (p : IsAverage P)
    (h : X → K → Bool) (f : X → Y → Rat) (hf : ∀ x y, sq (f x y) = 1)
    (cols : Actions D B.xs B.ys B.matrix h (fun _ ↦ ()))
    (rows : ∀ a ∈ B.xs, ∃ (r : Y → Y) (b : Y → Rat), Preserves P r ∧
      (∀ y, sq (b y) = 1) ∧ ∀ x y, f x (r y) = b y * Polar.sign (h x a) * f x y) :
    (2 : Rat)^((w+31)/32) * sq (D fun x ↦ P (f x)) ≤ 1 := by
  obtain ⟨a, ha, v⟩ := B.pivot_labels h cols
  exact Bias.quadratic d p _ v f hf (fun i ↦ rows _ (ha i))

end Block

end WeightedBlock

/-- Boolean assignments indexed by the field. A listed cube sets unlisted
coordinates to zero. -/
abbrev Bits (K : Type) := K → Bool

namespace Cube

open scoped Classical

/-- Push a finite mass forward along a function. -/
def push (D : Mass X) (u : X → Y) : Mass Y where
  eval f := D fun x ↦ f (u x)
  add _ _ := D.add _ _
  scale _ _ := D.scale _ _
  mono _ _ h := D.mono _ _ fun x ↦ h (u x)

theorem push_avg {D : Mass X} (d : IsAverage D) (u : X → Y) : IsAverage (push D u) where
  one := d.one
  swap Q f := d.swap Q (fun x ↦ f (u x))

/-- The uniform Boolean distribution. -/
def coin : Mass Bool := Mass.uniform [false, true] (by decide)

theorem coin_avg : IsAverage coin := Mass.uniform_avg _ _

theorem coin_flip (f : Bool → Rat) : (coin fun b ↦ f (!b)) = coin f := by
  simp only [coin, Mass.uniform_eval, Mass.count_cons, Mass.count_nil,
    Bool.not_false, Bool.not_true]
  grind

noncomputable def flip (i : K) (x : Bits K) : Bits K :=
  fun j ↦ if j = i then !(x j) else x j

theorem flip_flip (i : K) (x : Bits K) : flip i (flip i x) = x := by
  funext j
  unfold flip
  split <;> simp

theorem flip_comm (i j : K) (x : Bits K) : flip i (flip j x) = flip j (flip i x) := by
  funext k
  unfold flip
  split <;> split <;> rfl

noncomputable def turn (i : K) (b : Bool) (x : Bits K) : Bits K :=
  if b then flip i x else x

theorem turn_flip (i : K) (b : Bool) (x : Bits K) :
    flip i (turn i b x) = turn i (!b) x := by
  cases b <;> simp [turn, flip_flip]

theorem turn_comm (i j : K) (b : Bool) (x : Bits K) :
    flip j (turn i b x) = turn i b (flip j x) := by
  cases b
  · rfl
  · exact flip_comm j i x

/-- Add a fresh independent fair bit at each listed coordinate. -/
noncomputable def law : List K → Mass (Bits K)
  | [] => push coin fun _ _ ↦ false
  | i :: xs => push (coin.pair (law xs)) fun z ↦ turn i z.1 z.2

theorem law_avg (xs : List K) : IsAverage (law xs) := by
  induction xs with
  | nil => exact push_avg coin_avg _
  | cons i xs ih => exact push_avg (coin_avg.pair ih) _

theorem law_cons (i : K) (xs : List K) (f : Bits K → Rat) :
    law (i :: xs) f = coin fun b ↦ law xs (fun x ↦ f (turn i b x)) := rfl

theorem preserves (xs : List K) (j : K) (hj : j ∈ xs) :
    Preserves (law xs) (flip j) := by
  intro f
  induction xs generalizing f with
  | nil => simp at hj
  | cons i xs ih =>
    rw [law_cons, law_cons]
    rcases List.mem_cons.mp hj with e | h
    · subst j
      simp only [turn_flip]
      exact coin_flip (fun b ↦ law xs (fun x ↦ f (turn i b x)))
    · apply coin.congr
      intro b
      simp only [turn_comm]
      exact ih h (fun x ↦ f (turn i b x))

/-- Binary dot product on the given support. -/
def dot : List K → Bits K → Bits K → Bool
  | [], _, _ => false
  | i :: xs, x, y => (x i && y i) ^^ dot xs x y

theorem dot_off (xs : List K) (x y : Bits K) (j : K) (h : j ∉ xs) :
    dot xs x (flip j y) = dot xs x y := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    have e : i ≠ j := by intro a; exact h (by simp [a])
    have t : j ∉ xs := by intro a; exact h (List.mem_cons_of_mem _ a)
    rw [dot, dot, ih t]
    simp [flip, e]

theorem dot_on (xs : List K) (hu : xs.Nodup) (x y : Bits K) (j : K) (h : j ∈ xs) :
    dot xs x (flip j y) = (dot xs x y ^^ x j) := by
  induction xs with
  | nil => simp at h
  | cons i xs ih =>
    obtain ⟨hi, hx⟩ := List.nodup_cons.mp hu
    rw [dot, dot]
    rcases List.mem_cons.mp h with e | e
    · subst j
      rw [dot_off xs x y i hi]
      have a : flip i y i = !(y i) := by simp [flip]
      rw [a]
      cases x i <;> cases y i <;> cases dot xs x y <;> rfl
    · have a : i ≠ j := by intro a; exact hi (a.symm ▸ e)
      rw [ih hx e]
      simp only [flip, ite_eq_right a, Bool.xor_assoc]

end Cube

namespace Block

open Cube

variable [Field K] [IsCharP K 2] {m w : Nat}

/-- The affine row labels h(x) = Mx + z in binary coordinates. -/
noncomputable def labels (B : Block K m w) (z x : Bits K) : Bits K :=
  fun a ↦ z a ^^ dot B.ys (B.matrix a) x

/-- A single mixed term with arbitrary Boolean functions on the two halves.
The extra z is a fixed linear shift on the row variables. -/
noncomputable def phase (B : Block K m w) (z : Bits K)
    (f g : Bits K → Bool) (x y : Bits K) : Bool :=
  (f x ^^ g y) ^^ dot B.xs (B.labels z x) y

/-- The uniform signed expectation on the specified block. -/
noncomputable def average (B : Block K m w) (z : Bits K)
    (f g : Bits K → Bool) : Rat :=
  law B.ys fun x ↦ law B.xs fun y ↦ Polar.sign (B.phase z f g x y)

omit [IsCharP K 2] in
theorem label_actions (B : Block K m w) (z : Bits K) :
    Actions (law B.ys) B.xs B.ys B.matrix (B.labels z) (fun _ ↦ ()) := by
  intro b hb
  refine ⟨flip b, preserves B.ys b hb, fun _ ↦ rfl, ?_⟩
  intro x a _
  simp only [labels, dot_on B.ys B.hy _ x b hb, Bool.xor_assoc]

/-- Actual uniform columns and rows with no pure row term. The estimate is
given for both signs. This includes arbitrary constants and linear terms. -/
theorem affine_average (B : Block K m w) (z : Bits K)
    (f : Bits K → Bool) (s : Bool) :
    (2 : Rat)^((w+31)/32) * (Polar.sign s * B.average z f (fun _ ↦ false)) ≤ 1 := by
  unfold average
  simp only [← (law B.ys).scale (Polar.sign s), ← (law B.xs).scale (Polar.sign s)]
  apply B.affine_bias (law_avg _) (law_avg _) (B.labels z)
  · intro x y
    rw [sq_mul, Polar.sign_sq, Polar.sign_sq, Rat.one_mul]
  · exact B.label_actions z
  · intro a ha
    refine ⟨flip a, preserves _ _ ha, ?_⟩
    intro x y
    simp only [phase, dot_on B.xs B.hx _ y a ha, Polar.sign_mul]
    grind

/-- With arbitrary pure terms the square of the bias satisfies the same bound. -/
theorem quadratic_average (B : Block K m w) (z : Bits K)
    (f g : Bits K → Bool) :
    (2 : Rat)^((w+31)/32) * sq (B.average z f g) ≤ 1 := by
  unfold average
  apply B.quadratic_bias (law_avg _) (law_avg _) (B.labels z)
  · intro x y
    exact Polar.sign_sq _
  · exact B.label_actions z
  · intro a ha
    refine ⟨flip a, fun y ↦ Polar.sign (g (flip a y)) * Polar.sign (g y),
      preserves _ _ ha, ?_, ?_⟩
    · intro y
      rw [sq_mul, Polar.sign_sq, Polar.sign_sq, Rat.one_mul]
    · intro x y
      simp only [phase, dot_on B.xs B.hx _ y a ha, Polar.sign_mul]
      have t := Polar.sign_sq (g y)
      unfold sq at t
      grind

end Block

namespace Pole

variable [Field K]

/-- A sum of simple fractions with nonzero coefficients on distinct poles. -/
def rational : List K → (K → K) → K → K
  | [], _, _ => 0
  | a :: xs, w, t => w a / (t+a) + rational xs w t

/-- Unweighted reciprocal sum. -/
def sum (xs : List K) (x : K) : K := rational xs (fun _ ↦ 1) x

variable [IsCharP K 2]

theorem diff_one (a b x r t : K) (h : x ≠ b) (k : r ≠ b) :
    (x+a) * (t / (x+b)) + (r+a) * (t / (r+b)) =
      (x+r) * ((t * (a+b) / (r+b)) / (x+b)) := by
  have hx : x+b ≠ 0 := by grind
  have hr : r+b ≠ 0 := by grind
  have ux := Field.mul_inv_cancel hx
  have ur := Field.mul_inv_cancel hr
  simp only [Field.div_eq_mul_inv]
  grind

theorem diff_sum (a x r : K) (p : List K) (w : K → K) (hx : x ∉ p) (hr : r ∉ p) :
    (x+a) * rational p w x + (r+a) * rational p w r =
      (x+r) * rational p (fun b ↦ w b * (a+b) / (r+b)) x := by
  induction p with
  | nil => simp only [rational]; grind
  | cons b p ih =>
    have u : x ≠ b := by intro e; exact hx (by simp [e])
    have v : r ≠ b := by intro e; exact hr (by simp [e])
    have ht := ih (fun h ↦ hx (List.mem_cons_of_mem _ h))
      (fun h ↦ hr (List.mem_cons_of_mem _ h))
    have s := diff_one a b x r (w b) u v
    simp only [rational]
    grind

theorem root_step {p : List K} {w : K → K} {x a : K}
    (hx : x ∉ a :: p) (hz : rational (a :: p) w x = 0) :
    (x+a) * rational p w x = w a := by
  have t : x+a ≠ 0 := by
    have : x ≠ a := by intro e; exact hx (by simp [e])
    grind
  rw [rational] at hz
  have e : (x+a) * (w a / (x+a)) = w a := by grind
  grind

/-- Count zero evaluations by eliminating one pole and one test point.
No polynomial degree or interpolation hypothesis is needed here. -/
theorem fewer_roots (p xs : List K) (w : K → K)
    (np : p ≠ []) (hp : p.Nodup) (hw : ∀ a ∈ p, w a ≠ 0)
    (hx : xs.Nodup) (sep : ∀ x ∈ xs, x ∉ p)
    (hz : ∀ x ∈ xs, rational p w x = 0) : xs.length < p.length := by
  induction p generalizing xs w with
  | nil => exact False.elim (np rfl)
  | cons a p ih =>
    obtain ⟨ha, hp⟩ := List.nodup_cons.mp hp
    cases xs with
    | nil => simp
    | cons r xs =>
      obtain ⟨hr, hx⟩ := List.nodup_cons.mp hx
      have s := sep r (by simp)
      have sp : r ∉ p := fun h ↦ s (List.mem_cons_of_mem _ h)
      have e := root_step s (hz r (by simp))
      by_cases t : p = []
      · subst p
        have u := hw a (by simp)
        simp only [rational, Semiring.mul_zero] at e
        exact False.elim (u e.symm)
      let v (b : K) := w b * (a+b) / (r+b)
      have hv (b : K) (hb : b ∈ p) : v b ≠ 0 := by
        have a₀ : a ≠ b := by intro d; exact ha (d.symm ▸ hb)
        have r₀ : r ≠ b := by intro d; exact sp (d.symm ▸ hb)
        have b₀ := hw b (List.mem_cons_of_mem _ hb)
        unfold v
        grind
      have sx (x : K) (h : x ∈ xs) : x ∉ p :=
        fun g ↦ sep x (List.mem_cons_of_mem _ h) (List.mem_cons_of_mem _ g)
      have z (x : K) (h : x ∈ xs) : rational p v x = 0 := by
        have d : x ≠ r := by intro q; exact hr (q ▸ h)
        have y := List.mem_cons_of_mem r h
        have k := root_step (sep x y) (hz x y)
        have m := diff_sum a x r p w (sx x h) sp
        rw [e, k] at m
        change w a + w a = (x+r) * rational p v x at m
        grind
      exact Nat.succ_lt_succ (ih xs v t hp hv hx sx z)

end Pole

namespace Pole

open scoped Classical

/-- Symmetric difference, represented by toggling successive list entries. -/
noncomputable def toggle (a : K) (ys : List K) : List K :=
  if a ∈ ys then ys.erase a else a :: ys

noncomputable def delta : List K → List K → List K
  | [], ys => ys
  | a :: xs, ys => toggle a (delta xs ys)

theorem toggle_nodup (a : K) (ys : List K) (h : ys.Nodup) : (toggle a ys).Nodup := by
  unfold toggle
  split
  · exact List.erase_sublist.nodup h
  · exact List.nodup_cons.mpr ⟨by assumption, h⟩

theorem delta_nodup (xs ys : List K) (hy : ys.Nodup) : (delta xs ys).Nodup := by
  induction xs with
  | nil => exact hy
  | cons a xs ih => exact toggle_nodup a _ ih

theorem delta_length (xs ys : List K) : (delta xs ys).length ≤ xs.length + ys.length := by
  induction xs with
  | nil => simp [delta]
  | cons a xs ih =>
    rw [delta, List.length_cons]
    unfold toggle
    split
    · have t := List.erase_sublist (a := a) (l := delta xs ys)
      have := t.length_le
      omega
    · rw [List.length_cons]
      omega

theorem delta_out {xs ys : List K} {a : K} (hx : a ∉ xs) (hy : a ∉ ys) :
    a ∉ delta xs ys := by
  induction xs with
  | nil => exact hy
  | cons b xs ih =>
    have t := ih (fun z ↦ hx (List.mem_cons_of_mem _ z))
    have e : a ≠ b := by intro q; exact hx (by simp [q])
    rw [delta]
    unfold toggle
    split
    · intro z
      exact t (List.mem_of_mem_erase z)
    · simp [e, t]

variable [Field K] [IsCharP K 2]

theorem erase_sum (x a : K) (xs : List K) (h : a ∈ xs) :
    sum (xs.erase a) x = 1 / (x+a) + sum xs x := by
  induction xs with
  | nil => simp at h
  | cons b xs ih =>
    by_cases e : b = a
    · subst b
      rw [List.erase_cons_head]
      unfold sum
      rw [rational]
      grind
    · have r : a ∈ xs := (List.mem_cons.mp h).resolve_left (Ne.symm e)
      have t := ih r
      rw [List.erase_cons_tail (by simpa using e : ¬(b == a) = true)]
      unfold sum at *
      rw [rational, rational, t]
      grind

theorem delta_sum (xs ys : List K) (x : K) : sum (delta xs ys) x = sum xs x + sum ys x := by
  induction xs with
  | nil => simp only [delta, sum, rational]; grind
  | cons a xs ih =>
    have e : sum (toggle a (delta xs ys)) x = 1/(x+a) + sum (delta xs ys) x := by
      unfold toggle
      split
      · exact erase_sum x a _ (by assumption)
      · rfl
    rw [delta, e, ih, show sum (a :: xs) x = 1/(x+a) + sum xs x by rfl]
    grind

end Pole

namespace Pole

open scoped Classical

variable [Field K] [IsCharP K 2]

/-- Discard rows at which one reciprocal sum vanishes. -/
theorem keep (p xs : List K) (np : p ≠ []) (hp : p.Nodup) (hx : xs.Nodup)
    (sep : ∀ x ∈ xs, x ∉ p) :
    ∃ ys : List K, ys.Sublist xs ∧ (∀ x ∈ ys, sum p x ≠ 0) ∧
      xs.length < ys.length + p.length := by
  let f (x : K) := decide (sum p x = 0)
  let g (x : K) := !(f x)
  have length (zs : List K) :
      (zs.filter f).length + (zs.filter g).length = zs.length := by
    induction zs with
    | nil => rfl
    | cons a zs ih =>
      cases e : f a
      · have t : g a = true := by simp [g, e]
        simp only [List.filter_cons, e, t, Bool.false_eq_true, ite_false, ite_true,
          List.length_cons]
        omega
      · have t : g a = false := by simp [g, e]
        simp only [List.filter_cons, e, t, Bool.false_eq_true, ite_false, ite_true,
          List.length_cons]
        omega
  have hz (x : K) (h : x ∈ xs.filter f) : rational p (fun _ ↦ 1) x = 0 :=
    of_decide_eq_true (List.mem_filter.mp h).2
  have u := fewer_roots p (xs.filter f) (fun _ ↦ 1) np hp
    (fun _ _ ↦ Ne.symm Field.zero_ne_one) (List.filter_sublist.nodup hx)
    (fun x h ↦ sep x (List.mem_filter.mp h).1) hz
  refine ⟨xs.filter g, List.filter_sublist, ?_, ?_⟩
  · intro x h
    have := (List.mem_filter.mp h).2
    simpa [f, g] using this
  · have m := length xs
    omega

/-- The mixed row coefficient after differencing. -/
def weight (p q : List K) (x : K) : K :=
  sum p x * sum q x * (sum p x + sum q x)

/-- Apply the zero count three times. The two directions may overlap. -/
theorem live_rows (p q xs : List K) (hp : p.Nodup) (hq : q.Nodup)
    (np : p ≠ []) (nq : q ≠ []) (nd : delta p q ≠ []) (hx : xs.Nodup)
    (sep : ∀ x ∈ xs, x ∉ p ∧ x ∉ q) :
    ∃ ys : List K, ys.Sublist xs ∧ (∀ x ∈ ys, weight p q x ≠ 0) ∧
      xs.length ≤ ys.length + 2*(p.length+q.length) := by
  obtain ⟨u, su, hu, lu⟩ := keep p xs np hp hx (fun x t ↦ (sep x t).1)
  obtain ⟨v, sv, hv, lv⟩ := keep q u nq hq (su.nodup hx)
    (fun x t ↦ (sep x (su.subset t)).2)
  have sx := sv.trans su
  have out (x : K) (h : x ∈ v) : x ∉ delta p q :=
    delta_out (sep x (sx.subset h)).1 (sep x (sx.subset h)).2
  obtain ⟨y, sy, hy, ly⟩ := keep (delta p q) v nd (delta_nodup p q hq) (sx.nodup hx) out
  refine ⟨y, sy.trans sx, ?_, ?_⟩
  · intro x t
    have a := hu x (sv.subset (sy.subset t))
    have b := hv x (sy.subset t)
    have c := hy x t
    rw [delta_sum] at c
    unfold weight
    grind
  · have := delta_length p q
    omega

/-- For a given target side length produce the actual weighted block. -/
theorem make_block (p q xs ys : List K) (hp : p.Nodup) (hq : q.Nodup)
    (np : p ≠ []) (nq : q ≠ []) (nd : delta p q ≠ []) (hx : xs.Nodup)
    (hy : ys.Nodup) (sep : ∀ x ∈ xs, x ∉ p ∧ x ∉ q)
    (away : ∀ x ∈ xs, x ∉ ys) (m w : Nat) (period : ∀ x : K, x^(2^m) = x)
    (lo : 64 * 2^m ≤ w*w) (hi : w ≤ 2^m)
    (need : w + 2*(p.length+q.length) ≤ xs.length) (room : w ≤ ys.length) :
    ∃ B : Block K m w, B.xs.Sublist xs ∧ B.ys.Sublist ys ∧ B.c = weight p q := by
  obtain ⟨u, su, hu, t⟩ := live_rows p q xs hp hq np nq nd hx sep
  have h : w ≤ u.length := by omega
  have a := (List.take_sublist w u).trans su
  have b := List.take_sublist w ys
  refine ⟨⟨u.take w, ys.take w, a.nodup hx, b.nodup hy, ?_, ?_, ?_, weight p q,
    ?_, hi, lo, period⟩, a, b, rfl⟩
  · rw [List.length_take, Nat.min_eq_left h]
  · rw [List.length_take, Nat.min_eq_left room]
  · exact fun x tx ty ↦ away x (a.subset tx) (b.subset ty)
  · exact fun x tx ↦ hu x (List.mem_of_mem_take tx)

end Pole

namespace Block

open Cube
open scoped Classical

variable [Field K] [IsCharP K 2] {m w : Nat}

/-- Trace as a Boolean. -/
noncomputable def tr (m : Nat) (x : K) : Bool := decide (trace m x = 1)

theorem tr_value (period : ∀ x : K, x^(2^m) = x) (a : K) :
    (value (tr m a) : K) = trace m a := by
  unfold tr value
  rcases trace_bool m period a with e | e
  · simp only [e, decide_eq_true_eq, ite_eq_right Field.zero_ne_one]
  · simp only [e, decide_eq_true_eq, ite_true]

theorem tr_add (period : ∀ x : K, x^(2^m) = x) (a b : K) :
    tr m (a+b) = (tr m a ^^ tr m b) := by
  have e : (value (tr m (a+b)) : K) = value (tr m a) + value (tr m b) := by
    simp only [tr_value period, trace_linear]
  cases p : tr m (a+b) <;> cases u : tr m a <;> cases v : tr m b <;>
    simp only [p, u, v, value] at e <;> grind

theorem tr_zero (period : ∀ x : K, x^(2^m) = x) : tr m (0 : K) = false := by
  have e := tr_add period 0 0
  rw [Semiring.add_zero, Bool.xor_self] at e
  exact e

omit [IsCharP K 2] in
def linear (xs : List K) (v : K → K) (x : Bits K) : K :=
  (xs.map fun a ↦ if x a then v a else 0).sum

theorem tr_dot (period : ∀ x : K, x^(2^m) = x) (xs : List K)
    (v : K → K) (x : Bits K) :
    tr m (linear xs v x) = dot xs (fun a ↦ tr m (v a)) x := by
  unfold linear
  induction xs with
  | nil => exact tr_zero period
  | cons a xs ih =>
    rw [List.map_cons, List.sum_cons, dot, tr_add period, ih]
    cases x a <;> simp [tr_zero period]

/-- A possibly shifted suffix sum, using exactly the true column labels. -/
def suffix (B : Block K m w) (base : K → K) (x : Bits K) (a : K) : K :=
  base a + linear B.ys (fun b ↦ 1/(a+b)) x

omit [IsCharP K 2] in
theorem linear_scale (xs : List K) (u : K → K) (x : Bits K) (a : K) :
    a * linear xs u x = linear xs (fun b ↦ a * u b) x := by
  unfold linear
  induction xs with
  | nil => simp only [List.map_nil, List.sum_nil, Semiring.mul_zero]
  | cons b xs ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
      Semiring.left_distrib, ih]
    cases x b <;> simp [Semiring.mul_zero]

theorem row_label (B : Block K m w) (base : K → K) (x : Bits K) (a : K) :
    tr m (B.c a * B.suffix base x a) =
      B.labels (fun i ↦ tr m (B.c i * base i)) x a := by
  unfold suffix labels
  rw [Semiring.left_distrib, tr_add B.period, linear_scale, tr_dot B.period]
  have e : (fun b ↦ tr m (B.c a * (1/(a+b)))) = B.matrix a := by
    funext b
    change tr m _ = tr m (B.c a / (a+b))
    simp only [Field.div_eq_mul_inv, Semiring.one_mul]
  rw [e]

/-- Group the pivot variable and the linear suffix term in the cubic form. -/
def prefactor (B : Block K m w) (base : K → K) (x y : Bits K) (a : K) : K :=
  if y a then B.suffix base x a else 0

/-- The sign of a cubic trace evaluation for one pair of shifts. -/
noncomputable def cornerSign (B : Block K m w) (base t u v : K → K)
    (x y : Bits K) : Rat :=
  Polar.sign (tr m (Polar.form B.xs (B.prefactor base x y) t u v))

end Block

namespace Block

open Cube

variable [Field K] [IsCharP K 2] {m w : Nat}

/-- Product with repetitions. -/
noncomputable def corners (B : Block K m w) (base t : K → K) (a b c d : List K)
    (x y : Bits K) : Rat :=
  let s (u v : List K) := B.cornerSign base t (Pole.sum u) (Pole.sum v) x y
  (s a b * s a d) * (s c b * s c d)

/-- The four sparse shifts leave a mixed term on the surviving row and column
sets. In particular the original prefix t has disappeared. -/
theorem corners_eq (B : Block K m w) (base t : K → K) (a b c d : List K)
    (weight : B.c = Pole.weight (Pole.delta a c) (Pole.delta b d)) (x y : Bits K) :
    B.corners base t a b c d x y =
      Polar.sign (dot B.xs (B.labels (fun i ↦ tr m (B.c i * base i)) x) y) := by
  unfold corners cornerSign
  dsimp only
  rw [Polar.sign_identity (tr m) (tr_add B.period)]
  have e : Polar.second B.xs (B.prefactor base x y)
      (Pole.sum a) (Pole.sum b) (Pole.sum c) (Pole.sum d) =
      linear B.xs (fun i ↦ B.c i * B.suffix base x i) y := by
    unfold Polar.second linear
    congr 2
    funext i
    rw [weight]
    simp only [Pole.weight, Pole.delta_sum, prefactor]
    cases y i <;> simp <;> grind
  rw [e, tr_dot B.period]
  have l : (fun i ↦ tr m (B.c i * B.suffix base x i)) =
      B.labels (fun i ↦ tr m (B.c i * base i)) x := funext (row_label B base x)
  rw [l]

/-- Finite A4 phase estimate on the chosen live square. It holds for either
sign of the result and for every fixed contribution from the other columns. -/
theorem corners_bias (B : Block K m w) (base t : K → K) (a b c d : List K)
    (weight : B.c = Pole.weight (Pole.delta a c) (Pole.delta b d)) (s : Bool) :
    (2 : Rat)^((w+31)/32) *
      (Polar.sign s * (law B.ys fun x ↦ law B.xs fun y ↦ B.corners base t a b c d x y)) ≤ 1 := by
  simp only [B.corners_eq base t a b c d weight]
  have h := B.affine_average (fun i ↦ tr m (B.c i * base i)) (fun _ ↦ false) s
  simpa only [average, phase, Bool.false_xor] using h

/-- The version with arbitrary pure row and column phases. -/
theorem corners_square (B : Block K m w) (base t : K → K) (a b c d : List K)
    (weight : B.c = Pole.weight (Pole.delta a c) (Pole.delta b d))
    (f g : Bits K → Bool) :
    (2 : Rat)^((w+31)/32) * sq (law B.ys fun x ↦ law B.xs fun y ↦
      Polar.sign (f x ^^ g y) * B.corners base t a b c d x y) ≤ 1 := by
  simp only [B.corners_eq base t a b c d weight, ← Polar.sign_mul]
  exact B.quadratic_average (fun i ↦ tr m (B.c i * base i)) f g

end Block

/-- A phase bound including the choice of surviving rows, for two unordered
pairs of directions of sizes at most t and s. Distinctness and disjointness
are list conditions. No pairwise disjointness of the four lists is assumed.
The ambient prefix and suffix contributions are arbitrary. -/
theorem four_corner_square [Field K] [IsCharP K 2]
    (m w t s : Nat) (period : ∀ x : K, x^(2^m) = x)
    (hi : w ≤ 2^m) (lo : 64*2^m ≤ w*w)
    (xs ys a b c d : List K) (hx : xs.Nodup) (hy : ys.Nodup)
    (hc : c.Nodup) (hd : d.Nodup)
    (lenA : a.length ≤ t) (lenB : b.length ≤ s)
    (lenC : c.length ≤ t) (lenD : d.length ≤ s)
    (away : ∀ z ∈ xs, z ∉ ys)
    (sep : ∀ z ∈ xs, z ∉ a ∧ z ∉ b ∧ z ∉ c ∧ z ∉ d)
    (nonA : Pole.delta a c ≠ []) (nonB : Pole.delta b d ≠ [])
    (nonSum : Pole.delta (Pole.delta a c) (Pole.delta b d) ≠ [])
    (need : w + 4*(t+s) ≤ xs.length) (room : w ≤ ys.length) :
    ∃ B : Block K m w, B.xs.Sublist xs ∧ B.ys.Sublist ys ∧
      B.c = Pole.weight (Pole.delta a c) (Pole.delta b d) ∧
      (∀ (base pre : K → K) (e : Bool), (2 : Rat)^((w+31)/32) *
        (Polar.sign e * (Cube.law B.ys fun x ↦ Cube.law B.xs fun y ↦
          B.corners base pre a b c d x y)) ≤ 1) ∧
      (∀ (base pre : K → K) (f g : Bits K → Bool),
        (2 : Rat)^((w+31)/32) * sq (Cube.law B.ys fun x ↦ Cube.law B.xs fun y ↦
          Polar.sign (f x ^^ g y) * B.corners base pre a b c d x y) ≤ 1) := by
  have u := Pole.delta_length a c
  have v := Pole.delta_length b d
  have fresh (z : K) (hz : z ∈ xs) :
      z ∉ Pole.delta a c ∧ z ∉ Pole.delta b d := by
    obtain ⟨za, zb, zc, zd⟩ := sep z hz
    exact ⟨Pole.delta_out za zc, Pole.delta_out zb zd⟩
  obtain ⟨B, x, y, weight⟩ := Pole.make_block (Pole.delta a c) (Pole.delta b d) xs ys
    (Pole.delta_nodup a c hc) (Pole.delta_nodup b d hd) nonA nonB nonSum hx hy fresh
    away m w period lo hi (by omega) room
  exact ⟨B, x, y, weight, fun base pre ↦ B.corners_bias base pre a b c d weight,
    fun base pre ↦ B.corners_square base pre a b c d weight⟩

end Branching.TraceBias
