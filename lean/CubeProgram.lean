import TraceBias

/-!
# Adaptive bit queries and conditional resampling

A deterministic query tree can test a variable again, stop early, and return
arbitrary data. The complete transcript records the indices tested. Its support
is finite even when the index type has not been given an enumeration.
Uniform resampling of sets chosen from the transcript is proved below.
-/

namespace Branching.Program

open TraceBias TraceBias.Cube
open scoped Classical

variable {K I X Z : Type}

/-- A finite binary decision tree. The leaf label may include the final state
and any counters used by a segment test. -/
inductive Tree (K I : Type) where
  | ret (a : I)
  | ask (i : K) (left right : Tree K I)

namespace Tree

/-- The transcript keeps the sequence of indices and the leaf's payload. -/
def see : Tree K I → Bits K → List K × I
  | ret a, _ => ([], a)
  | ask i l r, x =>
    let p := if x i then r.see x else l.see x
    (i :: p.1, p.2)

/-- All possible records, including paths that may be inconsistent. -/
def views : Tree K I → List (List K × I)
  | ret a => [([], a)]
  | ask i l r => (l.views ++ r.views).map fun p ↦ (i :: p.1, p.2)

theorem seen (T : Tree K I) (x : Bits K) : T.see x ∈ T.views := by
  induction T with
  | ret a => simp [views, see]
  | ask i l r hl hr =>
    unfold see views
    split
    · exact List.mem_map_of_mem (List.mem_append_right _ hr)
    · exact List.mem_map_of_mem (List.mem_append_left _ hl)

/-- Agreement on the positions tested at x is sufficient. -/
theorem replay (T : Tree K I) (x y : Bits K)
    (same : ∀ i ∈ (T.see x).1, y i = x i) : T.see y = T.see x := by
  induction T with
  | ret a => rfl
  | ask i l r hl hr =>
    have hi : y i = x i := same i (by simp [see])
    cases h : x i
    · simp only [see, hi, h, Bool.false_eq_true, ↓reduceIte] at same ⊢
      rw [hl (fun j hj ↦ same j (List.mem_cons_of_mem _ hj))]
    · simp only [see, hi, h, ↓reduceIte] at same ⊢
      rw [hr (fun j hj ↦ same j (List.mem_cons_of_mem _ hj))]

/-- Append a second query procedure whose choice can depend on the first result. -/
def next : Tree K I → (I → Tree K Z) → Tree K Z
  | ret a, k => k a
  | ask i l r, k => ask i (l.next k) (r.next k)

theorem see_next (T : Tree K I) (k : I → Tree K Z) (x : Bits K) :
    (T.next k).see x =
      ((T.see x).1 ++ ((k (T.see x).2).see x).1, ((k (T.see x).2).see x).2) := by
  induction T with
  | ret a => rfl
  | ask i l r hl hr =>
    cases h : x i <;> simp [next, see, h, hl, hr]

/-- Test a shifted version of the same input. -/
def shifted (s : Bits K) : Tree K I → Tree K I
  | ret a => ret a
  | ask i l r =>
    if s i then ask i (r.shifted s) (l.shifted s)
           else ask i (l.shifted s) (r.shifted s)

theorem see_shifted (T : Tree K I) (s x : Bits K) :
    (T.shifted s).see x = T.see (fun i ↦ x i ^^ s i) := by
  induction T with
  | ret a => rfl
  | ask i l r hl hr =>
    cases hi : s i <;> cases hx : x i <;> simp [shifted, see, hi, hx, hl, hr]

end Tree

/-- A flip in a selected list, controlled by a whole bit assignment. -/
noncomputable def turnList (xs : List K) (z x : Bits K) : Bits K :=
  fun i ↦ if i ∈ xs then x i ^^ z i else x i

theorem turnList_off (xs : List K) (z x : Bits K) (i : K) (h : i ∉ xs) :
    turnList xs z x i = x i := by simp [turnList, h]

theorem turnList_cons (xs : List K) (i : K) (hi : i ∉ xs) (z x : Bits K) :
    turnList (i :: xs) z x = turn i (z i) (turnList xs z x) := by
  funext j
  by_cases h : j = i
  · subst j
    cases hz : z i <;> simp [turnList, turn, Cube.flip, hi, hz]
  · cases hz : z i <;> simp [turnList, turn, Cube.flip, h]

theorem turnList_preserves (all xs : List K) (hs : ∀ i ∈ xs, i ∈ all) (z : Bits K) :
    Preserves (law all) (turnList xs z) := by
  induction xs with
  | nil =>
    intro f
    have e (x : Bits K) : turnList [] z x = x := by funext i; simp [turnList]
    exact (law all).congr (fun x ↦ congrArg f (e x))
  | cons i xs ih =>
    have a := ih (fun j hj ↦ hs _ (List.mem_cons_of_mem _ hj))
    by_cases hi : i ∈ xs
    · have e : turnList (i :: xs) z = turnList xs z := by
        funext x j
        by_cases h : j = i
        · subst j; simp [turnList, hi]
        · simp [turnList, h]
      rw [e]
      exact a
    · intro f
      simp only [turnList_cons xs i hi]
      rw [a (fun x ↦ f (turn i (z i) x))]
      cases hz : z i
      · rfl
      · exact preserves all i (hs i (by simp)) f

section Local

variable {Y : Type} {D : Mass X}

/-- A finite number of branches can choose different averaging laws. Each move
preserves the input law before selection, and preserves the corresponding fiber
in both directions. No independence between the choice and the data is needed. -/
theorem local_average (d : IsAverage D) (view : X → I) (keys : List I)
    (full : ∀ x, view x ∈ keys) (mix : I → Mass Y) (avg : ∀ i, IsAverage (mix i))
    (u : I → Y → X → X)
    (keep : ∀ i y, Preserves D (u i y))
    (same : ∀ i y x, view (u i y x) = i ↔ view x = i) (f : X → Rat) :
    D f = D (fun x ↦ mix (view x) (fun y ↦ f (u (view x) y x))) := by
  let A (g : X → Rat) (x : X) := mix (view x) (fun y ↦ g (u (view x) y x))
  have localEq (i : I) (g : X → Rat) (off : ∀ x, view x ≠ i → g x = 0) :
      D g = D (A g) := by
    have c : D g = D (fun x ↦ mix i (fun y ↦ g (u i y x))) := by
      rw [d.swap (mix i)]
      exact Eq.trans ((avg i).const (D g)).symm ((mix i).congr (fun y ↦ (keep i y g).symm))
    refine Eq.trans c (D.congr ?_)
    intro x
    unfold A
    by_cases h : view x = i
    · rw [h]
    · have l (y : Y) : g (u i y x) = 0 := off _ (fun a ↦ h ((same i y x).mp a))
      have r (y : Y) : g (u (view x) y x) = 0 := by
        apply off
        rw [(same _ y x).mpr rfl]
        exact h
      simp only [l, r, Mass.zero]
  have recur (p : List I) (g : X → Rat) (off : ∀ x, view x ∉ p → g x = 0) :
      D g = D (A g) := by
    induction p generalizing g with
    | nil =>
      have zero (x : X) : g x = 0 := off x (by simp)
      simp only [A, zero, Mass.zero]
      exact Eq.trans (D.congr zero) D.zero
    | cons i p ih =>
      let h (x : X) : Rat := if view x = i then g x else 0
      have ha := localEq i h (by intro x hx; simp [h, hx])
      have hb : D (fun x ↦ g x - h x) = D (A (fun x ↦ g x - h x)) := by
        apply ih
        intro x hx
        by_cases e : view x = i
        · simp [h, e]; grind
        · have zg := off x (by simp [e, hx])
          simp [h, e, zg]; grind
      simp only [A, Mass.sub] at ha hb
      unfold A
      grind
  exact recur keys f (by intro x h; exact False.elim (h (full x)))

end Local

/-- The coordinates in each list will be resampled independently. -/
structure Pick (all : List K) (seen : List K) where
  rows : List K
  cols : List K
  rowInside : ∀ i ∈ rows, i ∈ all
  colInside : ∀ i ∈ cols, i ∈ all
  clear : ∀ i ∈ seen, i ∉ rows ∧ i ∉ cols

namespace Pick

variable {all seen : List K}

noncomputable def moves (p : Pick all seen) : Mass (Bits K × Bits K) :=
  (law p.cols).pair (law p.rows)

theorem moves_avg (p : Pick all seen) : IsAverage p.moves :=
  (law_avg _).pair (law_avg _)

noncomputable def act (p : Pick all seen) (z : Bits K × Bits K) (x : Bits K) : Bits K :=
  turnList p.rows z.2 (turnList p.cols z.1 x)

theorem act_off (p : Pick all seen) (z : Bits K × Bits K) (x : Bits K)
    (i : K) (h : i ∈ seen) : p.act z x i = x i := by
  simp only [act, turnList_off _ _ _ _ (p.clear i h).1, turnList_off _ _ _ _ (p.clear i h).2]

theorem act_preserves (p : Pick all seen) (z : Bits K × Bits K) :
    Preserves (law all) (p.act z) := by
  intro f
  unfold act
  rw [turnList_preserves all p.cols p.colInside z.1 (fun x ↦ f (turnList p.rows z.2 x))]
  exact turnList_preserves _ _ p.rowInside _ _

end Pick

namespace Tree

variable {all : List K}

/-- Membership in an adaptive transcript fiber survives the chosen move in
both directions. The transcript need not have positive probability. -/
theorem stable (T : Tree K I) (v : List K × I) (p : Pick all v.1)
    (z : Bits K × Bits K) (x : Bits K) :
    T.see (p.act z x) = v ↔ T.see x = v := by
  constructor
  · intro h
    rw [← h]
    apply T.replay
    intro i hi
    rw [h] at hi
    exact (p.act_off z x i hi).symm
  · intro h
    refine Eq.trans (T.replay x (p.act z x) ?_) h
    intro i hi
    rw [h] at hi
    exact p.act_off z x i hi

/-- Uniform resampling after the queries. The outer label may be represented by
an entire seed input. Several seeds can give the same conditional leaf. -/
noncomputable def partition (T : Tree K I) (take : ∀ v : List K × I, Pick all v.1) :
    Split (law all) (Bits K) where
  out := law all
  leaf x := push (take (T.see x)).moves (fun z ↦ (take (T.see x)).act z x)
  normalized := law_avg _
  conditional x := push_avg (take (T.see x)).moves_avg _
  disintegrate f := local_average (law_avg all) T.see T.views T.seen
    (fun v ↦ (take v).moves) (fun v ↦ (take v).moves_avg)
    (fun v ↦ (take v).act) (fun v ↦ (take v).act_preserves)
    (fun v ↦ T.stable v (take v)) f

theorem leaf_eval (T : Tree K I) (take : ∀ v : List K × I, Pick all v.1)
    (x : Bits K) (f : Bits K → Rat) :
    (T.partition take).leaf x f =
      (take (T.see x)).moves fun z ↦ f ((take (T.see x)).act z x) := rfl

theorem factor (T : Tree K I) (take : ∀ v : List K × I, Pick all v.1)
    (x : Bits K) (f : Bits K → Rat) (w : List K × I → Rat) :
    (T.partition take).leaf x (fun y ↦ w (T.see y) * f y) =
      w (T.see x) * (T.partition take).leaf x f := by
  rw [leaf_eval, leaf_eval, ← Mass.scale]
  apply Mass.congr
  intro z
  rw [(T.stable (T.see x) (take (T.see x)) z x).mpr rfl]

end Tree

/-- The input positions are field labels. The three sublists can be sparse in
the ambient field. Extra input positions are allowed and may be queried. -/
structure Parts (K : Type) where
  all : List K
  u : List K
  y : List K
  z : List K
  hu : u.Nodup
  hy : y.Nodup
  hz : z.Nodup
  au : u ⊆ all
  ay : y ⊆ all
  az : z ⊆ all
  yu : ∀ i ∈ y, i ∉ u
  zu : ∀ i ∈ z, i ∉ u
  yz : ∀ i ∈ y, i ∉ z

open Lean.Grind
open TraceBias.Block

section FieldFacts

variable [Field K] [IsCharP K 2]

omit [IsCharP K 2] in
theorem linear_congr (xs : List K) (f g : K → K) (x y : Bits K)
    (hf : ∀ i ∈ xs, f i = g i) (hb : ∀ i ∈ xs, x i = y i) :
    linear xs f x = linear xs g y := by
  unfold linear
  apply congrArg List.sum
  apply List.map_congr_left
  intro i h
  rw [hf _ h, hb _ h]

omit [IsCharP K 2] in
theorem linear_clear (xs ys : List K) (f : K → K) (x z : Bits K)
    (h : ∀ i ∈ xs, i ∉ ys) :
    linear xs f (turnList ys z x) = linear xs f x :=
  linear_congr _ _ _ _ _ (fun _ _ ↦ rfl) (fun _ hi ↦ turnList_off _ _ _ _ (h _ hi))

/-- Linearity under masked bit flips, including the case of existing 1s. -/
theorem linear_turn (xs ys : List K) (f : K → K) (x z : Bits K)
    (nd : xs.Nodup) (sub : ys.Sublist xs) :
    linear xs f (turnList ys z x) = linear xs f x + linear ys f z := by
  induction sub with
  | slnil => simp [linear, Semiring.add_zero]
  | @cons a b i sub ih =>
    have n := List.nodup_cons.mp nd
    have h : i ∉ a := fun hi ↦ n.1 (sub.subset hi)
    have e := ih n.2
    unfold linear at *
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
        turnList_off _ _ _ _ h, e]
    grind
  | @cons_cons a b i sub ih =>
    have n := List.nodup_cons.mp nd
    have e : linear b f (turnList (i :: a) z x) = linear b f (turnList a z x) := by
      apply linear_congr _ _ _ _ _ (fun _ _ ↦ rfl)
      intro j hj
      have hj' : j ≠ i := fun h ↦ n.1 (h ▸ hj)
      simp [turnList, hj']
    have eq := Eq.trans e (ih n.2)
    have l : turnList (i :: a) z x i = (x i ^^ z i) := by simp [turnList]
    unfold linear at *
    simp only [List.map_cons, List.sum_cons, eq, l]
    cases x i <;> cases z i <;> simp only [Bool.false_xor, Bool.true_xor, Bool.not_true,
      Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;> grind

/-- A sum of reciprocal poles, gated by the input bits. -/
def poles (xs : List K) (x : Bits K) (i : K) : K :=
  linear xs (fun j ↦ 1/(i+j)) x

omit [IsCharP K 2] in
theorem poles_ones (xs : List K) (i : K) :
    poles xs (fun _ ↦ true) i = Pole.sum xs i := by
  unfold poles linear Pole.sum
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    rw [List.map_cons, List.sum_cons, Pole.rational]
    rw [ih]
    rfl

end FieldFacts

namespace Parts

/-- A set of prefix positions encoded as a sublist. -/
abbrev Dir (P : Parts K) := {a : List K // a.Sublist P.u}

variable (P : Parts K)

noncomputable def shifted (a b : P.Dir) (x : Bits K) : Bits K :=
  turnList b.val (fun _ ↦ true) (turnList a.val (fun _ ↦ true) x)

theorem shifted_preserves (a b : P.Dir) : Preserves (law P.all) (P.shifted a b) := by
  intro f
  unfold shifted
  rw [turnList_preserves P.all a.val (fun _ h ↦ P.au (a.property.subset h))
    (fun _ ↦ true) (fun x ↦ f (turnList b.val (fun _ ↦ true) x))]
  exact turnList_preserves _ _ (fun _ h ↦ P.au (b.property.subset h)) _ _

theorem shifted_off (a b : P.Dir) (x : Bits K) (i : K) (hi : i ∉ P.u) :
    P.shifted a b x i = x i := by
  have ha : i ∉ a.val := fun h ↦ hi (a.property.subset h)
  have hb : i ∉ b.val := fun h ↦ hi (b.property.subset h)
  simp [shifted, turnList, ha, hb]

variable [Field K] [IsCharP K 2] {m w : Nat}

/-- Exactly the three-block quartic from A4. -/
noncomputable def output (m : Nat) (x : Bits K) : Bool :=
  tr m ((P.y.map fun i ↦
    (if x i then poles P.z x i else 0) * (poles P.u x i)^3).sum)

theorem prefix_shift (a b : P.Dir) (x : Bits K) (i : K) :
    poles P.u (P.shifted a b x) i =
      poles P.u x i + Pole.sum a.val i + Pole.sum b.val i := by
  unfold shifted poles
  rw [linear_turn _ _ _ _ _ P.hu b.property, linear_turn _ _ _ _ _ P.hu a.property]
  rw [← poles_ones, ← poles_ones]
  rfl

omit [IsCharP K 2] in
theorem suffix_shift (a b : P.Dir) (x : Bits K) (i : K) :
    poles P.z (P.shifted a b x) i = poles P.z x i :=
  linear_congr _ _ _ _ _ (fun _ _ ↦ rfl)
    (fun j hj ↦ P.shifted_off a b x j (P.zu j hj))

theorem as_form (a b : P.Dir) (x : Bits K) :
    P.output m (P.shifted a b x) =
      tr m (Polar.form P.y (fun i ↦ if x i then poles P.z x i else 0)
                  (poles P.u x) (Pole.sum a.val) (Pole.sum b.val)) := by
  unfold output Polar.form
  apply congrArg (tr m)
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  rw [P.prefix_shift, P.suffix_shift, P.shifted_off a b x i (P.yu i hi)]

abbrev Four := Record.Four P.Dir P.Dir

noncomputable def dx (r : P.Four) : List K := Pole.delta r.2.1.val r.2.2.val
noncomputable def dy (r : P.Four) : List K := Pole.delta r.1.1.val r.1.2.val

noncomputable def amplitude (m : Nat) (x : Bits K) : Rat :=
  Polar.sign (P.output m x)

noncomputable def product (m : Nat) (r : P.Four) (x : Bits K) : Rat :=
  Record.four P.shifted (fun y (_ : Unit) ↦ P.amplitude m y) r x ()

def interaction (c : K → K) (x : Bits K) : K :=
  linear P.y (fun i ↦ c i * poles P.z x i) x

/-- Mixed difference of the genuine bit polynomial, before any coordinates are
fixed. Repetition of a direction or overlap of the two masks is allowed. -/
theorem product_eq (period : ∀ x : K, x^(2^m) = x) (r : P.Four) (x : Bits K) :
    P.product m r x =
      Polar.sign (tr m (P.interaction (Pole.weight (P.dx r) (P.dy r)) x)) := by
  unfold product Record.four Record.corner amplitude
  dsimp only
  simp only [P.as_form]
  rw [Polar.sign_identity (tr m) (tr_add period)]
  apply congrArg Polar.sign
  apply congrArg (tr m)
  unfold Polar.second interaction linear
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  simp only [dx, dy, Pole.weight, Pole.delta_sum]
  cases x i <;> simp <;> grind

omit [IsCharP K 2] in
theorem prod_cap (r : P.Four) (x : Bits K) : P.product m r x ≤ 1 := by
  unfold product Record.four Record.corner amplitude
  dsimp only
  rw [← Polar.sign_mul, ← Polar.sign_mul, ← Polar.sign_mul]
  unfold Polar.sign
  split <;> grind

/-- The effect of a fresh row assignment on the surviving mixed term. -/
theorem row_change (xs : List K) (h : xs.Sublist P.y) (c : K → K) (x y : Bits K) :
    P.interaction c (turnList xs y x) =
      P.interaction c x + linear xs (fun i ↦ c i * poles P.z x i) y := by
  have e (i : K) : poles P.z (turnList xs y x) i = poles P.z x i := by
    refine linear_clear _ _ _ _ _ ?_
    intro j hj hj'
    exact P.yz _ (h.subset hj') hj
  unfold interaction
  simp only [e]
  exact linear_turn _ _ _ _ _ P.hy h

theorem col_change (B : Block K m w) (h : B.ys.Sublist P.z) (x z : Bits K) (i : K) :
    poles P.z (turnList B.ys z x) i = B.suffix (poles P.z x) z i := by
  unfold poles suffix
  exact linear_turn _ _ _ _ _ P.hz h

/-- Pointwise identification with the affine block of TraceBias. -/
theorem block_product (B : Block K m w)
    (rows : B.xs.Sublist P.y) (cols : B.ys.Sublist P.z)
    (r : P.Four) (hc : B.c = Pole.weight (P.dx r) (P.dy r))
    (x z y : Bits K) :
    P.product m r (turnList B.xs y (turnList B.ys z x)) =
      Polar.sign (B.phase (fun i ↦ tr m (B.c i * poles P.z x i))
        (fun q ↦ tr m (P.interaction B.c (turnList B.ys q x))) (fun _ ↦ false) z y) := by
  rw [P.product_eq B.period, ← hc, P.row_change B.xs rows,
    tr_add B.period, tr_dot B.period]
  have e : (fun i ↦ tr m (B.c i * poles P.z (turnList B.ys z x) i)) =
      B.labels (fun i ↦ tr m (B.c i * poles P.z x i)) z := by
    funext i
    rw [P.col_change B cols, B.row_label]
  simp only [e, phase, Bool.xor_false]

/-- Conditional bias of the actual four evaluations on any certified block. -/
theorem block_bias (B : Block K m w)
    (rows : B.xs.Sublist P.y) (cols : B.ys.Sublist P.z)
    (r : P.Four) (hc : B.c = Pole.weight (P.dx r) (P.dy r)) (x : Bits K) :
    (law B.ys fun z ↦ law B.xs fun y ↦
      P.product m r (turnList B.xs y (turnList B.ys z x))) ≤
        ((2 : Rat)^((w+31)/32))⁻¹ := by
  simp only [P.block_product B rows cols r hc x]
  have h := B.affine_average (fun i ↦ tr m (B.c i * poles P.z x i))
    (fun q ↦ tr m (P.interaction B.c (turnList B.ys q x))) false
  have pos : 0 < (2 : Rat)^((w+31)/32) := Rat.pow_pos (by decide)
  apply Rat.le_of_mul_le_mul_left _ pos
  rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt pos)]
  simpa only [Polar.sign, Bool.false_eq_true, ↓reduceIte, Rat.one_mul, average] using h

/-- Coordinates of an input list outside a full transcript. -/
noncomputable def free (xs seen : List K) : List K :=
  xs.filter (fun i ↦ decide (i ∉ seen))

omit [Field K] [IsCharP K 2] in
theorem free_sub (xs seen : List K) : (free xs seen).Sublist xs := List.filter_sublist

omit [Field K] [IsCharP K 2] in
theorem free_out {xs seen : List K} {i : K} (h : i ∈ free xs seen) : i ∉ seen :=
  of_decide_eq_true (List.mem_filter.mp h).2

def Good (r : P.Four) : Prop :=
  P.dx r ≠ [] ∧ P.dy r ≠ [] ∧ Pole.delta (P.dx r) (P.dy r) ≠ []

/-- The only size criteria for the algebraic part of a leaf. -/
def Room (w : Nat) (r : P.Four) (seen : List K) : Prop :=
  w + 2*((P.dx r).length + (P.dy r).length) ≤ (free P.y seen).length ∧
  w ≤ (free P.z seen).length

/-- A block extracted from the actual unqueried coordinates of a leaf. -/
theorem live_block (r : P.Four) (seen : List K) (period : ∀ x : K, x^(2^m) = x)
    (lo : 64 * 2^m ≤ w*w) (hi : w ≤ 2^m)
    (good : P.Good r) (room : P.Room w r seen) :
    ∃ B : Block K m w, B.xs.Sublist (free P.y seen) ∧ B.ys.Sublist (free P.z seen) ∧
      B.c = Pole.weight (P.dx r) (P.dy r) := by
  have hy := free_sub P.y seen
  have hz := free_sub P.z seen
  have no (a b : P.Dir) (i : K) (h : i ∈ free P.y seen) :
      i ∉ Pole.delta a.val b.val :=
    Pole.delta_out (fun h' ↦ P.yu _ (hy.subset h) (a.property.subset h'))
      (fun h' ↦ P.yu _ (hy.subset h) (b.property.subset h'))
  refine Pole.make_block (P.dx r) (P.dy r) _ _ ?_ ?_ good.1 good.2.1 good.2.2
    (hy.nodup P.hy) (hz.nodup P.hz) ?_ ?_ m w period lo hi room.1 room.2
  · exact Pole.delta_nodup _ _ (r.2.2.property.nodup P.hu)
  · exact Pole.delta_nodup _ _ (r.1.2.property.nodup P.hu)
  · exact fun i h ↦ ⟨no _ _ i h, no _ _ i h⟩
  · exact fun i h h' ↦ P.yz _ (hy.subset h) (hz.subset h')

/-- On an exceptional branch there is no need to move the input. On a regular
branch the identified square proves the desired bias for every seed input. -/
theorem select (r : P.Four) (seen : List K) (period : ∀ x : K, x^(2^m) = x)
    (lo : 64 * 2^m ≤ w*w) (hi : w ≤ 2^m) :
    ∃ p : Pick P.all seen, P.Good r → P.Room w r seen → ∀ x : Bits K,
      (p.moves fun z ↦ P.product m r (p.act z x)) ≤ ((2 : Rat)^((w+31)/32))⁻¹ := by
  by_cases h : P.Good r ∧ P.Room w r seen
  · obtain ⟨B,hx,hy,hc⟩ := P.live_block r seen period lo hi h.1 h.2
    have a := hx.trans (free_sub P.y seen)
    have b := hy.trans (free_sub P.z seen)
    let p : Pick P.all seen :=
      { rows := B.xs
        cols := B.ys
        rowInside := fun _ hi ↦ P.ay (a.subset hi)
        colInside := fun _ hi ↦ P.az (b.subset hi)
        clear := fun _ hi ↦ ⟨fun e ↦ free_out (hx.subset e) hi,
          fun e ↦ free_out (hy.subset e) hi⟩ }
    exact ⟨p, fun _ _ x ↦ P.block_bias B a b r hc x⟩
  · refine ⟨⟨[], [], by simp, by simp, by simp⟩, ?_⟩
    intro good room
    exact False.elim (h ⟨good, room⟩)

/-- Selection over every possible transcript yields the disintegration needed
in the finite fourth-moment bound. -/
theorem split_bias (r : P.Four) (T : Tree K I) (period : ∀ x : K, x^(2^m) = x)
    (lo : 64 * 2^m ≤ w*w) (hi : w ≤ 2^m) :
    ∃ S : Split (law P.all) (Bits K),
      (∀ x : Bits K, P.Good r → P.Room w r (T.see x).1 →
        S.leaf x (P.product m r) ≤ ((2 : Rat)^((w+31)/32))⁻¹) ∧
      (∀ (f : Bits K → Rat) (v : List K × I → Rat) x,
        S.leaf x (fun z ↦ v (T.see z) * f z) = v (T.see x) * S.leaf x f) := by
  have h (v : List K × I) := P.select r v.1 period lo hi
  let take (v : List K × I) := Classical.choose (h v)
  exact ⟨T.partition take, fun x g r ↦ Classical.choose_spec (h (T.see x)) g r x,
    fun f v x ↦ T.factor take x f v⟩

end Parts

namespace Tree

def both (T : Tree K I) (R : Tree K Z) : Tree K (I × Z) :=
  T.next fun i ↦ R.next fun j ↦ .ret (i, j)

theorem see_both (T : Tree K I) (R : Tree K Z) (x : Bits K) :
    (T.both R).see x = ((T.see x).1 ++ (R.see x).1, (T.see x).2, (R.see x).2) := by
  simp [both, see_next, see]

end Tree

namespace Parts

variable (P : Parts K)

/-- The bit mask used by the two sparse directions. -/
noncomputable def mask (a b : P.Dir) : Bits K :=
  P.shifted a b (fun _ ↦ false)

theorem mask_eval (a b : P.Dir) (x : Bits K) :
    (fun i ↦ x i ^^ P.mask a b i) = P.shifted a b x := by
  funext i
  by_cases ha : i ∈ a.val <;> by_cases hb : i ∈ b.val <;>
    simp [mask, shifted, turnList, ha, hb]

/-- Four simulations of the same adaptive blue procedure on a single input. -/
noncomputable def joint (T : Tree K I) (r : P.Four) : Tree K ((I × I) × (I × I)) :=
  let S (a b : P.Dir) := T.shifted (P.mask a b)
  (Tree.both (S r.2.1 r.1.1) (S r.2.1 r.1.2)).both
    (Tree.both (S r.2.2 r.1.1) (S r.2.2 r.1.2))

theorem joint_indices (T : Tree K I) (r : P.Four) (x : Bits K) :
    ((P.joint T r).see x).1 =
      ((T.see (P.shifted r.2.1 r.1.1 x)).1 ++ (T.see (P.shifted r.2.1 r.1.2 x)).1) ++
      ((T.see (P.shifted r.2.2 r.1.1 x)).1 ++ (T.see (P.shifted r.2.2 r.1.2 x)).1) := by
  simp only [joint, Tree.see_both, Tree.see_shifted, P.mask_eval]

theorem shifted_twice (a b : P.Dir) (x : Bits K) :
    P.shifted a b (P.shifted a b x) = x := by
  rw [← P.mask_eval, ← P.mask_eval]
  funext i
  change ((x i ^^ P.mask a b i) ^^ P.mask a b i) = x i
  cases x i <;> cases P.mask a b i <;> rfl

/-- The row subset is allowed if the red tree did not test any of its bits. -/
noncomputable def avoids (seen : List K) (a : P.Dir) : Bool :=
  decide (∀ i ∈ seen, i ∉ a.val)

noncomputable def mass (A : Mass P.Dir) (seen : List K) : Rat :=
  A fun a ↦ Leaf.bit (P.avoids seen a)

noncomputable def sample (R : Tree K I) (pass : List K × I → Bool) (A : Mass P.Dir)
    (x : Bits K) (a : P.Dir) : Rat :=
  if pass (R.see x) then
    (P.mass A (R.see x).1)⁻¹ * Leaf.bit (P.avoids (R.see x).1 a)
  else 0

theorem sample_avg (R : Tree K I) (pass : List K × I → Bool) (A : Mass P.Dir)
    (x : Bits K) (good : pass (R.see x) = true → 0 < P.mass A (R.see x).1) :
    A (P.sample R pass A x) = Leaf.bit (pass (R.see x)) := by
  unfold sample
  cases h : pass (R.see x)
  · simp [Leaf.bit, A.zero]
  · simp only [↓reduceIte, A.scale]
    exact Rat.inv_mul_cancel _ (Rat.ne_of_gt (good h))

theorem sample_sq (R : Tree K I) (pass : List K × I → Bool) (A : Mass P.Dir)
    (x : Bits K) (bound : Rat) (pos : 0 ≤ bound)
    (good : pass (R.see x) = true →
      0 < P.mass A (R.see x).1 ∧ (P.mass A (R.see x).1)⁻¹ ≤ bound) :
    (A fun a ↦ sq (P.sample R pass A x a)) ≤ bound := by
  have same (a : P.Dir) : sq (P.sample R pass A x a) =
      (P.mass A (R.see x).1)⁻¹ * P.sample R pass A x a := by
    cases h : pass (R.see x) <;> cases g : P.avoids (R.see x).1 a <;>
      simp [sq, sample, h, g, Leaf.bit]
  simp only [same, A.scale, P.sample_avg R pass A x (fun h ↦ (good h).1)]
  cases h : pass (R.see x)
  · simpa [Leaf.bit] using pos
  · simpa [Leaf.bit] using (good h).2

/-- Whenever the normalized factor is nonzero, the corresponding list avoids
all queries. The input may have untested coordinates outside the prefix too. -/
theorem sample_support (R : Tree K I) (pass : List K × I → Bool) (A : Mass P.Dir)
    (x : Bits K) (a : P.Dir) (nonzero : P.sample R pass A x a ≠ 0) :
    ∀ i ∈ (R.see x).1, i ∉ a.val := by
  apply Classical.byContradiction
  intro h
  simp [sample, avoids, h, Leaf.bit] at nonzero

theorem transport (R : Tree K I) (pass : List K × I → Bool)
    (A B : Mass P.Dir) (x : Bits K) (a b : P.Dir) :
    P.sample R pass A (P.shifted a b x) a * P.sample R pass B (P.shifted a b x) b =
      P.sample R pass A x a * P.sample R pass B x b := by
  let c (y : Bits K) := P.sample R pass A y a * P.sample R pass B y b
  have stable (y : Bits K) (h : c y ≠ 0) : c (P.shifted a b y) = c y := by
    have ha : P.sample R pass A y a ≠ 0 := by
      intro e
      simp [c, e] at h
    have hb : P.sample R pass B y b ≠ 0 := by
      intro e
      simp [c, e] at h
    have ea := P.sample_support R pass A y a ha
    have eb := P.sample_support R pass B y b hb
    have eq := R.replay y (P.shifted a b y) (by
      intro i hi
      simp [shifted, turnList, ea i hi, eb i hi])
    simp only [c, sample, eq]
  by_cases h : c x = 0
  · by_cases e : c (P.shifted a b x) = 0
    · exact Eq.trans e h.symm
    · have m := stable _ e
      rw [P.shifted_twice] at m
      exact m.symm
  · exact stable x h

theorem paired_avg (R : Tree K I) (pass : List K × I → Bool)
    (A B : Mass P.Dir) (x : Bits K)
    (a : pass (R.see x) = true → 0 < P.mass A (R.see x).1)
    (b : pass (R.see x) = true → 0 < P.mass B (R.see x).1) :
    (A.pair B fun t ↦ P.sample R pass A x t.1 * P.sample R pass B x t.2) =
      Leaf.bit (pass (R.see x)) := by
  simp only [Mass.pair_eval, B.scale, A.right, P.sample_avg R pass A x a,
    P.sample_avg R pass B x b]
  cases pass (R.see x) <;> simp [Leaf.bit]

variable {J : Type} {m w : Nat}

noncomputable def defect (r : P.Four) : Bool := decide (¬P.Good r)
noncomputable def cramped (T : Tree K Z) (w : Nat) (r : P.Four) (x : Bits K) : Bool :=
  decide (¬P.Room w r ((P.joint T r).see x).1)

/-- A single common trial is used in the four runs. -/
def joined (b : Z → J → Rat) (v : (Z × Z) × (Z × Z)) (j : J) : Rat :=
  b v.1.1 j * b v.1.2 j * (b v.2.1 j * b v.2.2 j)

noncomputable def score (T : Tree K Z) (b : Z → J → Rat) (r : P.Four)
    (x : Bits K) (j : J) : Rat :=
  joined b ((P.joint T r).see x).2 j

variable [Field K] [IsCharP K 2]

noncomputable def trial (m : Nat) (T : Tree K Z) (b : Z → J → Rat)
    (x : Bits K) (j : J) : Rat :=
  b (T.see x).2 j * P.amplitude m x

omit [IsCharP K 2] in
theorem pointwise (T : Tree K Z) (b : Z → J → Rat) (r : P.Four)
    (x : Bits K) (j : J) :
    Record.four P.shifted (P.trial m T b) r x j =
      P.score T b r x j * P.product m r x := by
  simp only [Record.four, Record.corner, trial, score, joint, Tree.see_both,
    Tree.see_shifted, P.mask_eval, product, joined]
  grind

noncomputable def term (m : Nat) (R : Tree K I) (rp : List K × I → Bool)
    (T : Tree K Z) (bp : Z → Bool) (x : Bits K) : Rat :=
  Leaf.bit (rp (R.see x)) * (Leaf.bit (bp (T.see x).2) * P.amplitude m x)

/-- An adaptive, finite form of the A4 single-record bound. In particular the
cancellation, disintegration, red invariance, and red second moment estimates
are consequences, not hypotheses. The remaining bounds concern only the
probabilities and amplitudes of the combinatorial trials. -/
theorem adaptive_bound
    (period : ∀ x : K, x^(2^m) = x) (lo : 64 * 2^m ≤ w*w) (hi : w ≤ 2^m)
    (R : Tree K I) (rp : List K × I → Bool) (T : Tree K Z) (bp : Z → Bool)
    (A B : Mass P.Dir) (V : Mass J) (a : IsAverage A) (b : IsAverage B) (v : IsAverage V)
    (u : Z → J → Rat) (av : ∀ i, V (u i) = Leaf.bit (bp i))
    (r s W β δ : Rat) (hr : 0 ≤ r) (hs : 0 ≤ s) (hW : 0 ≤ W) (hd : 0 ≤ δ)
    (redA : ∀ x, rp (R.see x) = true →
      0 < P.mass A (R.see x).1 ∧ (P.mass A (R.see x).1)⁻¹ ≤ r)
    (redB : ∀ x, rp (R.see x) = true →
      0 < P.mass B (R.see x).1 ∧ (P.mass B (R.see x).1)⁻¹ ≤ s)
    (rare : (Record.directions A B fun t ↦ Leaf.bit (P.defect t)) ≤ β)
    (weights : ∀ t x j, 0 ≤ P.score T u t x j ∧ P.score T u t x j ≤ W)
    (small : ∀ t x, P.cramped T w t x = true → V (P.score T u t x) ≤ W * δ) :
    sq (sq (law P.all (P.term m R rp T bp))) ≤
      sq r * sq s * (W * (β + δ + ((2 : Rat)^((w+31)/32))⁻¹)) := by
  have split (t : P.Four) := P.split_bias t (P.joint T t) period lo hi
  let S (t : P.Four) := Classical.choose (split t)
  have eta : 0 ≤ ((2 : Rat)^((w+31)/32))⁻¹ :=
    Rat.le_of_lt (Rat.inv_pos.mpr (Rat.pow_pos (by decide)))
  refine Record.local_bound (law_avg P.all) a b v P.shifted
    (P.sample R rp A) (P.sample R rp B) (fun x ↦ Leaf.bit (rp (R.see x)))
    (fun x ↦ Leaf.bit (bp (T.see x).2) * P.amplitude m x)
    (P.trial m T u) r s ?_ ?_ (P.shifted_preserves) (P.transport R rp A B)
    (fun x ↦ P.sample_sq R rp A x r hr (redA x))
    (fun x ↦ P.sample_sq R rp B x s hs (redB x))
    S (P.product m) (P.score T u) P.defect (P.cramped T w) W β δ _
    hW hd eta rare P.prod_cap ?_ (fun t x j ↦ (weights t x j).1)
    (fun t x j ↦ (weights t x j).2) small ?_
  · exact fun x ↦ P.paired_avg R rp A B x (fun h ↦ (redA x h).1) (fun h ↦ (redB x h).1)
  · intro x
    unfold trial
    rw [V.right, av]
  · intro t x j
    have h := (Classical.choose_spec (split t)).2 (P.product m t)
      (fun z ↦ joined u z.2 j) x
    simp only [pointwise]
    exact h
  · intro t x g l
    have hg : P.Good t := by simpa [defect] using g
    have hl : P.Room w t ((P.joint T t).see x).1 := by simpa [cramped] using l
    exact (Classical.choose_spec (split t)).1 x hg hl

end Parts

end Branching.Program
