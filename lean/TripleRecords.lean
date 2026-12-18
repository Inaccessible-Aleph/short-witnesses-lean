import TripleReplay
import FiniteMachine

/-!
# Three groups of independent segment tests

A fourth, shared color is checked by all three readers. Each position can be
used by a direction exactly when all its tests have that direction's color.
Thus each failure probability reduces to the previously proved binary one.
-/
namespace Branching.Program.Three

open TraceBias TraceBias.Cube Color Finite
open scoped Classical

variable {K Q : Type}

inductive Tint
  | a | b | c | shared
  deriving DecidableEq

open Tint

/-- The three single colors and the shared color have equal probabilities. -/
def paint : Mass Tint where
  eval f := (1/4)*(f a + f b + f c + f shared)
  add f g := by grind
  scale r f := by grind
  mono f g h := Rat.mul_le_mul_of_nonneg_left
    (sum_mono (sum_mono (sum_mono (h _) (h _)) (h _)) (h _)) (by decide +kernel)

theorem paint_avg : IsAverage paint where
  one := by decide +kernel
  swap P f := by
    change (1/4)*(P (f a) + P (f b) + P (f c) + P (f shared)) = _
    rw [← P.add, ← P.add, ← P.add, ← P.scale]
    rfl

def colorings : Nat → Mass (List Tint)
  | 0 => ⟨fun f ↦ f [], by intros; rfl, by intros; rfl, fun _ _ h ↦ h []⟩
  | n+1 => push (paint.pair (colorings n)) fun z ↦ z.1 :: z.2

theorem colorings_avg (n : Nat) : IsAverage (colorings n) := by
  induction n with
  | zero => exact ⟨rfl, by intros; rfl⟩
  | succ n ih => exact push_avg (paint_avg.pair ih) _

def single (i : Tint) (cs : List Tint) : List Bool := cs.map fun j ↦ decide (j = i)

theorem paint_single (i : Tint) (f : Bool → Rat) :
    (paint fun j ↦ f (decide (j = i))) = Color.coin f := by
  change (1/4)*(f (decide (a = i)) + f (decide (b = i)) + f (decide (c = i)) +
    f (decide (shared = i))) = (3/4)*f false + (1/4)*f true
  cases i <;> simp <;> grind

theorem marginal (i : Tint) (n : Nat) (f : List Bool → Rat) :
    (colorings n fun cs ↦ f (single i cs)) = shade n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    change (paint fun j ↦ colorings n fun cs ↦ f ((decide (j = i)) :: single i cs)) =
      (Color.coin fun z ↦ shade n fun bs ↦ f (z :: bs))
    have h (z : Bool) := ih (fun bs ↦ f (z :: bs))
    simp only [h]
    exact paint_single i (fun z ↦ shade n fun bs ↦ f (z :: bs))

def pick (i j : Tint) : Bool := decide (j = i ∨ j = shared)

def route (i : Tint) : List Nat → List Tint → Plan
  | [], _ => []
  | n :: ns, cs => (pick i (cs.headD shared), n) :: route i ns cs.tail

theorem route_time (i : Tint) (ns : List Nat) (cs : List Tint) :
    duration (route i ns cs) = ns.sum := by
  induction ns generalizing cs with
  | nil => rfl
  | cons n ns ih => simp [route, duration, ih]

theorem route_length (i : Tint) (ns : List Nat) (cs : List Tint) :
    (route i ns cs).length = ns.length := by
  induction ns generalizing cs with
  | nil => rfl
  | cons n ns ih => simp [route, ih]

variable (D : Machine K Q)

/-- All three tests use the same endpoint list, including the starts
following segments that they skip. -/
noncomputable def reader (i : Tint) (ns : List Nat) (cs : List Tint) (q : Q)
    (w : List Q) : Reader K := byTree (D.check true (route i ns cs) q w)

def record (x : Bits K) (ns : List Nat) (cs : List Tint) (q : Q) :=
  D.stops x (route a ns cs) q

theorem same_record (x : Bits K) (ns : List Nat) (cs : List Tint) (q : Q) (i : Tint) :
    D.stops x (route i ns cs) q = record D x ns cs q := by
  unfold record
  induction ns generalizing cs q with
  | nil => rfl
  | cons n ns ih => simp only [route, Machine.stops, ih]

theorem joint (x : Bits K) (ns : List Nat) (cs : List Tint) (q : Q) (w : List Q) :
    ((reader D a ns cs q w).run x).2 = true ∧
      ((reader D b ns cs q w).run x).2 = true ∧
      ((reader D c ns cs q w).run x).2 = true ↔ w = record D x ns cs q := by
  unfold reader byTree record
  induction ns generalizing q w cs with
  | nil => cases w <;> simp [route, Machine.check, Machine.stops, Tree.see]
  | cons n ns ih =>
    cases w with
    | nil => simp [route, Machine.check, Tree.see, Machine.stops]
    | cons u w =>
      have h := ih cs.tail u w
      cases e : cs.headD shared <;>
        simp only [route, e, pick, reduceCtorEq, or_false, or_true, decide_true, decide_false,
          Machine.stops, Machine.check, Tree.see_next, Tree.see, D.actual, Bool.and_eq_true,
          Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, List.cons.injEq] <;> grind


noncomputable def real (x : Bits K) (ns : List Nat) (cs : List Tint)
    (q : Q) (i : Tint) : View K := (reader D i ns cs q (record D x ns cs q)).run x

theorem real_true (x : Bits K) (ns : List Nat) (cs : List Tint) (q : Q) (i : Tint)
    (hi : i ≠ shared) : (real D x ns cs q i).2 = true := by
  have h := (joint D x ns cs q (record D x ns cs q)).mpr rfl
  unfold real
  cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2
  · contradiction

theorem real_fst (x : Bits K) (ns : List Nat) (cs : List Tint) (q : Q) (i : Tint) :
    (real D x ns cs q i).1 = D.reads true x (route i ns cs) q := by
  change ((D.check true (route i ns cs) q (record D x ns cs q)).see x).1 = _
  rw [← same_record D x ns cs q i, D.observed]

theorem paired (i j k : Tint) (hi : i ≠ shared)
    (hp : ∀ t, (pick j t = true ∨ pick k t = true) ↔ t ≠ i)
    (x : Bits K) (ns : List Nat) (cs : List Tint) (q : Q) (r : K) :
    r ∈ (real D x ns cs q j).1 ++ (real D x ns cs q k).1 ↔
      r ∈ seen false (logs D x ns q) (single i cs) := by
  rw [real_fst, real_fst, List.mem_append]
  induction ns generalizing cs q with
  | nil => simp [route, Machine.reads, logs, seen]
  | cons n ns ih =>
    have h := ih cs.tail (D.run x n q)
    have e : (single i cs).tail = single i cs.tail := by cases cs <;> simp [single]
    have f : (single i cs).headD false = false ↔ cs.headD shared ≠ i := by
      cases cs <;> simp [single,Ne.symm hi]
    have u := (hp (cs.headD shared)).trans f.symm
    simp only [route, Machine.reads, logs, seen, e]
    split <;> split <;> split <;> (try simp only [List.mem_append]) <;> grind

theorem visits_le (xs : List K) (x : Bits K) (ns : List Nat) (q : Q) :
    visits xs (logs D x ns q) ≤ ns.sum := by
  induction ns generalizing q with
  | nil => simp [visits, logs]
  | cons n ns ih =>
    rw [logs, visits, List.sum_cons]
    exact Nat.add_le_add (Nat.le_trans (occ_lim xs _) (D.query_cap x n q)) (ih _)

variable {A : Type} {d bnd : Rat} {n M h : Nat}

/-- The move enjoys its required probability if at least h positions
of its block lie outside the two log lists. -/
structure Safe (P : Move K A) (xs : List K) (d : Rat) (h : Nat) : Prop where
  nodup : xs.Nodup
  enough : ∀ u v : View K, h ≤ (Parts.free xs (u.1 ++ v.1)).length → P.pass d u v = true

noncomputable def fail (P : Move K A) (d : Rat) (x : Bits K)
    (ns : List Nat) (q : Q) (j k : Tint) (cs : List Tint) : Rat :=
  if P.pass d (real D x ns cs q j) (real D x ns cs q k) then 0 else 1

theorem fail_bound {P : Move K A} {xs : List K} (safe : Safe P xs d h)
    (x : Bits K) (ns : List Nat) (q : Q)
    (cap : ∀ u ∈ ns, u ≤ M) (tail : Tail false xs.length M ns.sum h bnd)
    (i j k : Tint) (hi : i ≠ shared)
    (hp : ∀ t, (pick j t = true ∨ pick k t = true) ↔ t ≠ i) :
    colorings ns.length (fail D P d x ns q j k) ≤ bnd := by
  have t := concentration xs false (logs D x ns q) tail safe.nodup
    (log_cap D x ns cap q) (visits_le D xs x ns q)
  rw [log_size, ← marginal i] at t
  refine Rat.le_trans ((colorings ns.length).mono _ _ ?_) t
  intro cs
  have r := paired D i j k hi hp x ns cs q
  have eq : Parts.free xs ((real D x ns cs q j).1 ++ (real D x ns cs q k).1) =
      Parts.free xs (seen false (logs D x ns q) (single i cs)) := by
    simp only [Parts.free, r]
  unfold fail loss
  have a := safe.enough (real D x ns cs q j) (real D x ns cs q k)
  rw [eq] at a
  split <;> split <;> grind


/-- Check all directions simultaneously. -/
noncomputable def valid (P Q' R : Move K A) (d : Rat) (x : Bits K)
    (ns : List Nat) (q : Q) (cs : List Tint) :=
  tests P Q' R d (real D x ns cs q a) (real D x ns cs q b) (real D x ns cs q c)

noncomputable def invalid (P Q' R : Move K A) (d : Rat) (x : Bits K)
    (ns : List Nat) (q : Q) (cs : List Tint) : Rat :=
  if valid D P Q' R d x ns q cs then 0 else 1

theorem invalid_bound {P Q' R : Move K A} {xs ys zs : List K}
    (sp : Safe P xs d h) (sq' : Safe Q' ys d h) (sr : Safe R zs d h)
    (x : Bits K) (ns : List Nat) (q : Q) (cap : ∀ u ∈ ns, u ≤ M)
    (lp : xs.length = n) (lq : ys.length = n) (lr : zs.length = n)
    (tail : Tail false n M ns.sum h bnd) :
    colorings ns.length (invalid D P Q' R d x ns q) ≤ 3 * bnd := by
  have ha := fail_bound D sp x ns q cap (lp.symm ▸ tail) a b c (by decide)
    (by intro t; cases t <;> decide)
  have hb := fail_bound D sq' x ns q cap (lq.symm ▸ tail) b c a (by decide)
    (by intro t; cases t <;> decide)
  have hc := fail_bound D sr x ns q cap (lr.symm ▸ tail) c a b (by decide)
    (by intro t; cases t <;> decide)
  have add := sum_mono (sum_mono ha hb) hc
  rw [← Mass.add, ← Mass.add, show bnd + bnd + bnd = 3*bnd by grind] at add
  refine Rat.le_trans ((colorings ns.length).mono _ _ ?_) add
  intro cs
  have u := real_true D x ns cs q a (by decide)
  have v := real_true D x ns cs q b (by decide)
  have w := real_true D x ns cs q c (by decide)
  simp only [invalid, valid, tests, u, v, w, Bool.true_and, fail]
  generalize P.pass _ _ _ = f
  generalize Q'.pass _ _ _ = g
  generalize R.pass _ _ _ = j
  cases f <;> cases g <;> cases j <;> decide +kernel

end Branching.Program.Three
