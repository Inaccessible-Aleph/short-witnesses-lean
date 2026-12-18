import CubeProgram

/-!
# Deterministic bit programs, segment records and the global correlation

A machine may revisit any state. At a terminal state it takes idle steps
without issuing queries. A schedule of red and blue segments is common to all
inputs. The endpoint record is checked by two separate decision trees.
-/
namespace Branching.Program

open TraceBias TraceBias.Cube
open scoped Classical

variable {K I Z Q C : Type}

/-- Attach the sequence of queried indices to a leaf's original payload. -/
def Tree.logAux (pre : List K) : Tree K I → Tree K (List K × I)
  | .ret i => .ret (pre, i)
  | .ask k l r => .ask k (l.logAux (pre ++ [k])) (r.logAux (pre ++ [k]))

theorem Tree.see_logAux (T : Tree K I) (pre : List K) (x : Bits K) :
    (T.logAux pre).see x = ((T.see x).1, pre ++ (T.see x).1, (T.see x).2) := by
  induction T generalizing pre with
  | ret i => simp [logAux, see]
  | ask k l r hl hr =>
    cases e : x k <;> simp [logAux, see, e, hl, hr]

def Tree.logged (T : Tree K I) : Tree K (List K × I) := T.logAux []

theorem Tree.see_logged (T : Tree K I) (x : Bits K) :
    T.logged.see x = ((T.see x).1, T.see x) := by
  simp [logged, see_logAux]

/-- A transition reads one coordinate and branches on its value.
In a state with no transition, the state output is used. -/
structure Machine (K Q : Type) where
  entry : Q
  ask : Q → Option (K × Q × Q)
  report : Q → Bool

/-- False for red and true for blue. -/
abbrev Plan := List (Bool × Nat)

def duration : Plan → Nat
  | [] => 0
  | j :: more => j.2 + duration more

namespace Machine

variable (D : Machine K Q)

def step (x : Bits K) (q : Q) : Q :=
  match D.ask q with
  | none => q
  | some (i, l, r) => if x i then r else l

def run (D : Machine K Q) (x : Bits K) : Nat → Q → Q
  | 0, q => q
  | n+1, q => D.run x n (D.step x q)

theorem run_add (x : Bits K) (n m : Nat) (q : Q) :
    D.run x (n + m) q = D.run x m (D.run x n q) := by
  induction n generalizing q with
  | zero => simp [run]
  | succ n ih => rw [Nat.succ_add, run, run, ih]

theorem halted (x : Bits K) (n : Nat) (q : Q) (h : D.ask q = none) :
    D.run x n q = q := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [run, step, h] using ih

/-- Time truncation is defined at every state, even on infeasible records. -/
def unroll (D : Machine K Q) : Nat → Q → Tree K Q
  | 0, q => .ret q
  | n+1, q =>
    match D.ask q with
    | none => .ret q
    | some (i, l, r) => .ask i (D.unroll n l) (D.unroll n r)

theorem actual (x : Bits K) (n : Nat) (q : Q) :
    ((D.unroll n q).see x).2 = D.run x n q := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    cases e : D.ask q with
    | none => simp [unroll, e, Tree.see, D.halted _ _ _ e]
    | some a =>
      rcases a with ⟨i,l,r⟩
      cases b : x i <;> simp [unroll, run, step, e, Tree.see, b, ih]

theorem query_cap (x : Bits K) (n : Nat) (q : Q) :
    ((D.unroll n q).see x).1.length ≤ n := by
  induction n generalizing q with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    cases e : D.ask q with
    | none => simp [unroll, e, Tree.see]
    | some a =>
      rcases a with ⟨i,l,r⟩
      cases b : x i <;> simp [unroll, Tree.see, b, e, ih]

/-- The endpoints reached in the actual execution. -/
def stops (D : Machine K Q) (x : Bits K) : Plan → Q → List Q
  | [], _ => []
  | j :: more, q =>
    let u := D.run x j.2 q
    u :: D.stops x more u

theorem stops_length (x : Bits K) (p : Plan) (q : Q) :
    (D.stops x p q).length = p.length := by
  induction p generalizing q with
  | nil => rfl
  | cons j more ih => simp [stops, ih]

theorem stops_last (x : Bits K) (p : Plan) (q : Q) :
    (D.stops x p q).getLastD q = D.run x (duration p) q := by
  induction p generalizing q with
  | nil => rfl
  | cons j more ih => simp only [stops, List.getLastD_cons, ih, duration, D.run_add]

/-- On the selected color, compare each endpoint and continue with the
specified next start. Both colors reject a record of the wrong length. -/
noncomputable def check (D : Machine K Q) (color : Bool) : Plan → Q → List Q → Tree K Bool
  | [], _, [] => .ret true
  | [], _, _ :: _ => .ret false
  | _ :: _, _, [] => .ret false
  | j :: more, q, u :: qs =>
    if j.1 = color then
      (D.unroll j.2 q).next fun a =>
        (D.check color more u qs).next fun b => .ret (decide (a = u) && b)
    else D.check color more u qs

theorem check_both (x : Bits K) (p : Plan) (q : Q) (qs : List Q) :
    (((D.check false p q qs).see x).2 = true ∧
     ((D.check true p q qs).see x).2 = true) ↔ qs = D.stops x p q := by
  induction p generalizing q qs with
  | nil => cases qs <;> simp [check, stops, Tree.see]
  | cons j more ih =>
    cases qs with
    | nil => simp [check, Tree.see, stops]
    | cons u qs =>
      rcases j with ⟨color,n⟩
      have h := ih u qs
      cases color <;> simp only [check, stops, Tree.see_next, Tree.see, D.actual,
        Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Bool.and_eq_true,
        decide_eq_true_eq, List.cons.injEq] <;> grind

end Machine
end Branching.Program

namespace Branching.Program

open TraceBias TraceBias.Cube
open scoped Classical

variable {K Q C : Type}

/-- An endpoint list and a summary of the query counts for each color. -/
abbrev Ticket (Q C : Type) := List Q × C × C

/-- The extra local tests can use both advertised counts. Only the local
transcript is available to each evaluator. -/
structure Screening (K Q C : Type) where
  summary : List K → C
  allow : Bool → Ticket Q C → List K → Bool

namespace Machine

variable (D : Machine K Q)

/-- The selected segments, in chronological order on the real input. -/
def reads (D : Machine K Q) (color : Bool) (x : Bits K) : Plan → Q → List K
  | [], _ => []
  | j :: more, q =>
    let tail := D.reads color x more (D.run x j.2 q)
    if j.1 = color then ((D.unroll j.2 q).see x).1 ++ tail else tail

theorem observed (color : Bool) (x : Bits K) (p : Plan) (q : Q) :
    ((D.check color p q (D.stops x p q)).see x).1 = D.reads color x p q := by
  induction p generalizing q with
  | nil => rfl
  | cons j more ih =>
    by_cases e : j.1 = color <;>
      simp [check, stops, reads, e, Tree.see_next, Tree.see, ih]

theorem reads_cap (x : Bits K) (p : Plan) (q : Q) :
    (D.reads false x p q).length + (D.reads true x p q).length ≤ duration p := by
  induction p generalizing q with
  | nil => exact Nat.le_refl _
  | cons j more ih =>
    rcases j with ⟨b,n⟩
    have u := D.query_cap x n q
    have v := ih (D.run x n q)
    cases b <;> simp [reads, duration] <;> omega

variable (H : Screening K Q C) (p : Plan)

def ticket (x : Bits K) : Ticket Q C :=
  (D.stops x p D.entry, H.summary (D.reads false x p D.entry),
   H.summary (D.reads true x p D.entry))

def good (x : Bits K) : Bool :=
  H.allow false (D.ticket H p x) (D.reads false x p D.entry) &&
  H.allow true (D.ticket H p x) (D.reads true x p D.entry)

noncomputable def accept (H : Screening K Q C) (c : Bool) (t : Ticket Q C)
    (v : List K × Bool) : Bool :=
  v.2 && decide (H.summary v.1 = if c then t.2.2 else t.2.1) && H.allow c t v.1

noncomputable def red (t : Ticket Q C) : Tree K Bool :=
  D.check false p D.entry t.1

noncomputable def blue (t : Ticket Q C) : Tree K (List K × Bool) :=
  (D.check true p D.entry t.1).logged

/-- A simultaneous pass certifies the unique true record, including the
two extra count summaries. This statement allows arbitrary screening rules. -/
theorem pass_iff (x : Bits K) (t : Ticket Q C) :
    (accept H false t ((D.red p t).see x) = true ∧
     accept H true t ((D.blue p t).see x).2 = true) ↔
     t = D.ticket H p x ∧ D.good H p x = true := by
  simp only [red, blue, Tree.see_logged, accept, Bool.and_eq_true,
    decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte]
  constructor
  · rintro ⟨⟨⟨r,er⟩,ar⟩,⟨⟨b,eb⟩,ab⟩⟩
    have e := (D.check_both x p D.entry t.1).mp ⟨r,b⟩
    rw [e, D.observed] at er eb ar ab
    have et : t = D.ticket H p x :=
      Prod.ext e (Prod.ext er.symm eb.symm)
    refine ⟨et, ?_⟩
    rw [et] at ar ab
    simp only [good, ar, ab, Bool.and_self]
  · rintro ⟨rfl,g⟩
    have a := (D.check_both x p D.entry (D.stops x p D.entry)).mpr rfl
    rw [good, Bool.and_eq_true] at g
    simp only [ticket, D.observed, a.1, a.2, true_and]
    exact ⟨g.1, g.2⟩

/-- The bounded-time output is defined at the full duration, after idle
steps at any terminal state. -/
def answer (x : Bits K) : Bool := D.report (D.run x (duration p) D.entry)

def prediction (t : Ticket Q C) : Bool := D.report (t.1.getLastD D.entry)

theorem predicted (x : Bits K) :
    D.prediction (D.ticket H p x) = D.answer p x := by
  simp only [prediction, ticket, D.stops_last, answer]

end Machine
end Branching.Program

namespace Branching.Program

open TraceBias TraceBias.Cube
open Lean.Grind
open scoped Classical

variable {K Q C X : Type}

namespace Control

theorem sq_reflect {a b : Rat} (hb : 0 ≤ b) (h : sq a ≤ sq b) :
    a ≤ b := by
  rcases (Rat.le_total : a ≤ b ∨ b ≤ a) with w | w
  · exact w
  by_cases e : a = b
  · grind
  have t : b < a := by grind
  have pos : 0 < a := by grind
  have h₁ := Rat.mul_le_mul_of_nonneg_right w hb
  have h₂ := Rat.mul_lt_mul_of_pos_left t pos
  unfold sq at h
  grind

theorem interval {a b : Rat} (hb : 0 ≤ b) (h : sq (sq a) ≤ sq (sq b)) :
    -b ≤ a ∧ a ≤ b := by
  have s := sq_reflect (sq_nonneg b) h
  rcases (Rat.le_total : 0 ≤ a ∨ a ≤ 0) with p | p
  · have := sq_reflect hb s
    grind
  · have eq : sq (-a) = sq a := by unfold sq; grind
    rw [← eq] at s
    have := sq_reflect hb s
    grind

theorem sign_interval {v b : Rat} (p : Bool) (h : -b ≤ v ∧ v ≤ b) :
    -b ≤ Polar.sign p * v ∧ Polar.sign p * v ≤ b := by
  cases p <;> simp only [Polar.sign, ↓reduceIte, Bool.false_eq_true] <;> grind

theorem count_off [DecidableEq X] (xs : List X) (z : X) (v : Rat) (h : z ∉ xs) :
    Mass.count xs (fun i ↦ if i = z then v else 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have zne : a ≠ z := fun e ↦ h (List.mem_cons.mpr (Or.inl e.symm))
    have zoff : z ∉ xs := fun e ↦ h (List.mem_cons.mpr (Or.inr e))
    simp [Mass.count_cons, zne, ih zoff] <;> grind

theorem count_one [DecidableEq X] (xs : List X) (z : X) (v : Rat) (h : z ∈ xs) (nd : xs.Nodup) :
    Mass.count xs (fun i ↦ if i = z then v else 0) = v := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    have u := List.nodup_cons.mp nd
    rcases List.mem_cons.mp h with e | e
    · subst a
      simp [Mass.count_cons, count_off xs z v u.1] <;> grind
    · have ne : a ≠ z := fun g ↦ u.1 (g ▸ e)
      simp [Mass.count_cons, ne, ih e u.2] <;> grind

theorem count_zero (xs : List X) (f : X → Rat) (h : ∀ i ∈ xs, f i = 0) :
    Mass.count xs f = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have z := h a (by simp)
    have w := ih (fun i k ↦ h i (List.mem_cons_of_mem _ k))
    rw [Mass.count_cons, z, w]
    grind

theorem total (xs : List X) (f : X → Rat) (b : Rat)
    (h : ∀ i ∈ xs, -b ≤ f i ∧ f i ≤ b) :
    -(Mass.size xs * b) ≤ Mass.count xs f ∧ Mass.count xs f ≤ Mass.size xs * b := by
  unfold Mass.size
  induction xs with
  | nil => simp [Mass.count_nil] <;> grind
  | cons a xs ih =>
    have u := h a (by simp)
    have v := ih (fun i k ↦ h i (List.mem_cons_of_mem _ k))
    simp only [Mass.count_cons]
    grind

end Control
end Branching.Program

namespace Branching.Program

open TraceBias TraceBias.Cube
open Lean.Grind
open scoped Classical

variable {K Q C J I Z : Type} {m w : Nat}

namespace Parts

/-- A record carries numerical resource data only. The fourth-power
inequality for the actual correlation is not a component of this structure. -/
structure Trials (P : Parts K) (J : Type) (w : Nat)
    (R : Tree K I) (rp : List K × I → Bool) (T : Tree K Z) (bp : Z → Bool)
    (bound : Rat) where
  A : Mass P.Dir
  B : Mass P.Dir
  V : Mass J
  avgA : IsAverage A
  avgB : IsAverage B
  avgV : IsAverage V
  u : Z → J → Rat
  av : ∀ i, V (u i) = Leaf.bit (bp i)
  r : Rat
  s : Rat
  W : Rat
  β : Rat
  δ : Rat
  hr : 0 ≤ r
  hs : 0 ≤ s
  hW : 0 ≤ W
  hd : 0 ≤ δ
  redA : ∀ x, rp (R.see x) = true →
    0 < P.mass A (R.see x).1 ∧ (P.mass A (R.see x).1)⁻¹ ≤ r
  redB : ∀ x, rp (R.see x) = true →
    0 < P.mass B (R.see x).1 ∧ (P.mass B (R.see x).1)⁻¹ ≤ s
  /-- Include all irregular quadruples, and optionally directions of zero mass. -/
  bad : P.Four → Bool
  regular : ∀ t, bad t = false → P.Good t
  rare : (Record.directions A B fun t ↦ Leaf.bit (bad t)) ≤ β
  weights : ∀ t x j, 0 ≤ P.score T u t x j ∧ P.score T u t x j ≤ W
  small : ∀ t x, bad t = false → P.cramped T w t x = true → V (P.score T u t x) ≤ W * δ
  budget : sq r * sq s * (W * (β + δ + ((2 : Rat)^((w+31)/32))⁻¹)) ≤ sq (sq bound)

variable [Field K] [IsCharP K 2]

theorem Trials.bound_term {P : Parts K} {R : Tree K I}
    {rp : List K × I → Bool} {T : Tree K Z} {bp : Z → Bool} {e : Rat}
    (h : Trials P J w R rp T bp e)
    (period : ∀ x : K, x^(2^m) = x) (lo : 64 * 2^m ≤ w*w) (hi : w ≤ 2^m)
    (he : 0 ≤ e) :
    -e ≤ law P.all (P.term m R rp T bp) ∧ law P.all (P.term m R rp T bp) ≤ e := by
  refine Control.interval he (Rat.le_trans ?_ h.budget)
  have split (t : P.Four) := P.split_bias t (P.joint T t) period lo hi
  let S (t : P.Four) := Classical.choose (split t)
  have eta : 0 ≤ ((2 : Rat)^((w+31)/32))⁻¹ :=
    Rat.le_of_lt (Rat.inv_pos.mpr (Rat.pow_pos (by decide)))
  refine Record.local_bound (law_avg P.all) h.avgA h.avgB h.avgV P.shifted
    (P.sample R rp h.A) (P.sample R rp h.B) (fun x ↦ Leaf.bit (rp (R.see x)))
    (fun x ↦ Leaf.bit (bp (T.see x).2) * P.amplitude m x)
    (P.trial m T h.u) h.r h.s ?_ ?_ P.shifted_preserves (P.transport R rp h.A h.B)
    (fun x ↦ P.sample_sq R rp h.A x h.r h.hr (h.redA x))
    (fun x ↦ P.sample_sq R rp h.B x h.s h.hs (h.redB x))
    S (P.product m) (P.score T h.u) h.bad
    (fun t x ↦ !h.bad t && P.cramped T w t x) h.W h.β h.δ _
    h.hW h.hd eta h.rare P.prod_cap ?_ (fun t x j ↦ (h.weights t x j).1)
    (fun t x j ↦ (h.weights t x j).2) ?_ ?_
  · exact fun x ↦ P.paired_avg R rp h.A h.B x
      (fun k ↦ (h.redA x k).1) (fun k ↦ (h.redB x k).1)
  · intro x
    unfold trial
    rw [h.V.right, h.av]
  · intro t x j
    have eq := (Classical.choose_spec (split t)).2 (P.product m t)
      (fun z ↦ joined h.u z.2 j) x
    simp only [pointwise]
    exact eq
  · intro t x hx
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hx
    exact h.small t x hx.1 hx.2
  · intro t x g l
    have hl : P.Room w t ((P.joint T t).see x).1 := by simpa [g, cramped] using l
    exact (Classical.choose_spec (split t)).1 x (h.regular t g) hl

end Parts

namespace Machine

variable (D : Machine K Q) (H : Screening K Q C) (p : Plan) (P : Parts K)
variable [Field K] [IsCharP K 2]

noncomputable def piece (m : Nat) (t : Ticket Q C) : Bits K → Rat :=
  P.term m (D.red p t) (accept H false t) (D.blue p t) (accept H true t)

noncomputable def signedPiece (m : Nat) (x : Bits K) (t : Ticket Q C) : Rat :=
  Polar.sign (D.prediction t) * D.piece H p P m t x

noncomputable def phase (m : Nat) (x : Bits K) : Rat :=
  Polar.sign (D.answer p x ^^ P.output m x)

omit [IsCharP K 2] in
theorem signedPiece_iff (x : Bits K) (t : Ticket Q C) :
    D.signedPiece H p P m x t =
      if t = D.ticket H p x ∧ D.good H p x = true then D.phase p P m x else 0 := by
  have h := D.pass_iff H p x t
  unfold signedPiece piece Parts.term
  by_cases eq : t = D.ticket H p x ∧ D.good H p x = true
  · have a := h.mpr eq
    rw [ite_eq_left eq, a.1, a.2]
    have e : D.prediction t = D.answer p x := eq.1 ▸ D.predicted H p x
    simp only [e, Leaf.bit, ↓reduceIte, phase, Polar.sign_mul, Parts.amplitude]
    grind
  · rw [ite_eq_right eq]
    have no := mt h.mp eq
    unfold Leaf.bit
    split <;> split <;> grind

omit [IsCharP K 2] in
theorem partition (xs : List (Ticket Q C)) (nd : xs.Nodup)
    (covers : ∀ x, D.good H p x = true → D.ticket H p x ∈ xs) (x : Bits K) :
    Mass.count xs (D.signedPiece H p P m x) =
      if D.good H p x then D.phase p P m x else 0 := by
  by_cases a : D.good H p x = true
  · rw [ite_eq_left a]
    have e : D.signedPiece H p P m x =
        fun t ↦ if t = D.ticket H p x then D.phase p P m x else 0 := by
      funext t
      simp only [D.signedPiece_iff, a, and_true]
    rw [e]
    exact Control.count_one _ _ _ (covers x a) nd
  · rw [ite_eq_right a]
    exact Control.count_zero _ _ (fun t _ ↦ by simp [D.signedPiece_iff, a])

end Machine
end Branching.Program

namespace Branching.Program.Machine

open TraceBias TraceBias.Cube
open Lean.Grind
open scoped Classical

variable {K Q C J : Type} {m w : Nat}
variable (D : Machine K Q) (H : Screening K Q C) (p : Plan) (P : Parts K)

noncomputable def failed (x : Bits K) : Rat :=
  if D.good H p x then 0 else 1

variable [Field K] [IsCharP K 2]

omit [IsCharP K 2] in
theorem discrepancy (xs : List (Ticket Q C)) (nd : xs.Nodup)
    (covers : ∀ x, D.good H p x = true → D.ticket H p x ∈ xs) (x : Bits K) :
    let gap := D.phase p P m x - Mass.count xs (D.signedPiece H p P m x);
    -D.failed H p x ≤ gap ∧ gap ≤ D.failed H p x := by
  rw [D.partition H p P xs nd covers]
  unfold failed phase Polar.sign
  split <;> split <;> grind

theorem sum_pieces {e : Rat} (he : 0 ≤ e)
    (period : ∀ x : K, x^(2^m) = x) (lo : 64 * 2^m ≤ w*w) (hi : w ≤ 2^m)
    (xs : List (Ticket Q C))
    (h : ∀ t ∈ xs, P.Trials J w (D.red p t) (accept H false t)
      (D.blue p t) (accept H true t) e) :
    let a := law P.all fun x ↦ Mass.count xs (D.signedPiece H p P m x);
    -(Mass.size xs * e) ≤ a ∧ a ≤ Mass.size xs * e := by
  dsimp only
  rw [Mass.commute_count]
  apply Control.total
  intro t ht
  have bound : -e ≤ law P.all (D.piece H p P m t) ∧
      law P.all (D.piece H p P m t) ≤ e :=
    (h t ht).bound_term period lo hi he
  simp only [signedPiece, Mass.scale]
  exact Control.sign_interval _ bound

/-- Global finite deterministic bound for an actual scheduled transition system.
The caller supplies the record list and combinatorial bounds for its sampling
laws. All endpoint, count, sign, and subcube arguments are discharged here.
The failure mass is measured on the original uniform cube. -/
theorem global_bound {e : Rat} (he : 0 ≤ e)
    (period : ∀ x : K, x^(2^m) = x) (lo : 64 * 2^m ≤ w*w) (hi : w ≤ 2^m)
    (xs : List (Ticket Q C)) (nd : xs.Nodup)
    (covers : ∀ x, D.good H p x = true → D.ticket H p x ∈ xs)
    (h : ∀ t ∈ xs, P.Trials J w (D.red p t) (accept H false t)
      (D.blue p t) (accept H true t) e) :
    let correlation := law P.all (D.phase p P m)
    let cost := Mass.size xs * e + law P.all (D.failed H p);
    -cost ≤ correlation ∧ correlation ≤ cost := by
  let u := law P.all
  let body (x : Bits K) := Mass.count xs (D.signedPiece H p P m x)
  have top : u (fun x ↦ D.phase p P m x - body x) ≤ u (D.failed H p) :=
    u.mono _ _ fun x ↦ (D.discrepancy H p P xs nd covers x).2
  have bot : u (fun x ↦ body x - D.phase p P m x) ≤ u (D.failed H p) := by
    apply u.mono
    intro x
    have k : -D.failed H p x ≤ D.phase p P m x - body x :=
      (D.discrepancy H p P xs nd covers x).1
    grind
  rw [u.sub] at top bot
  have both : -(Mass.size xs * e) ≤ u body ∧ u body ≤ Mass.size xs * e :=
    D.sum_pieces H p P he period lo hi xs h
  change -(Mass.size xs * e + u (D.failed H p)) ≤ u (D.phase p P m) ∧
      u (D.phase p P m) ≤ Mass.size xs * e + u (D.failed H p)
  grind

/-- If the finite resource bound is less than one, exact computation fails. -/
theorem exists_error {e : Rat} (he : 0 ≤ e)
    (period : ∀ x : K, x^(2^m) = x) (lo : 64 * 2^m ≤ w*w) (hi : w ≤ 2^m)
    (xs : List (Ticket Q C)) (nd : xs.Nodup)
    (covers : ∀ x, D.good H p x = true → D.ticket H p x ∈ xs)
    (h : ∀ t ∈ xs, P.Trials J w (D.red p t) (accept H false t)
      (D.blue p t) (accept H true t) e)
    (small : Mass.size xs * e + law P.all (D.failed H p) < 1) :
    ∃ x, D.answer p x ≠ P.output m x := by
  apply Classical.byContradiction
  intro no
  have agree (x : Bits K) : D.answer p x = P.output m x := by
    apply Classical.byContradiction
    intro ne
    exact no ⟨x,ne⟩
  have c : law P.all (D.phase p P m) = 1 := by
    rw [← (law_avg P.all).const 1]
    apply Mass.congr
    intro x
    simp only [phase, agree, Bool.xor_self, Polar.sign, Bool.false_eq_true, ↓reduceIte]
  have upper := (D.global_bound H p P he period lo hi xs nd covers h).2
  rw [c] at upper
  grind

end Branching.Program.Machine
