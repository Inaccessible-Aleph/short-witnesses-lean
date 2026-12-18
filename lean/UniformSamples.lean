import SegmentRecords

/-!
# Sampling without replacement

All samples are finite lists. We enumerate the s-element sublists of a given
ordered list, then sample them uniformly. The formulas in this file are exact
rational identities, including at the empty sample.
-/

namespace Branching.Program.Sample

open TraceBias TraceBias.Cube
open scoped Classical

variable {K X Y : Type}

/-- Pascal's recurrence for the binomial coefficient, used at rational type. -/
def ways : Nat → Nat → Rat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n+1, s+1 => ways n (s+1) + ways n s

theorem ways_nonneg (n s : Nat) : 0 ≤ ways n s := by
  induction n generalizing s with
  | zero => cases s <;> simp only [ways] <;> grind
  | succ n ih =>
    cases s with
    | zero => rw [ways]; grind
    | succ s =>
      rw [ways]
      have := ih s
      have := ih (s+1)
      grind

theorem ways_pos {n s : Nat} (h : s ≤ n) : 0 < ways n s := by
  induction n generalizing s with
  | zero =>
    have : s = 0 := by omega
    rw [this,ways]
    decide
  | succ n ih =>
    cases s with
    | zero => rw [ways]; decide
    | succ s =>
      have a := ih (Nat.le_of_succ_le_succ h)
      have b := ways_nonneg n (s+1)
      rw [ways]
      grind

theorem ways_mono {n n' : Nat} (s : Nat) (h : n ≤ n') : ways n s ≤ ways n' s := by
  induction h with
  | refl => exact Rat.le_refl
  | @step j h ih =>
    cases s with
    | zero => simp only [ways]; grind
    | succ s =>
      have a := ways_nonneg j s
      rw [ways]
      grind

/-- The sublists in the order obtained by omitting the first entry before
taking it. A list with distinct entries represents each subset just once. -/
def choices : List K → Nat → List (List K)
  | _, 0 => [[]]
  | [], _ + 1 => []
  | x :: xs, s+1 => choices xs (s+1) ++ (choices xs s).map (x :: ·)

theorem mem_choices {xs l : List K} {s : Nat} :
    l ∈ choices xs s ↔ l.Sublist xs ∧ l.length = s := by
  induction xs generalizing l s with
  | nil =>
    cases s <;> cases l <;> simp [choices]
  | cons x xs ih =>
    cases s with
    | zero => cases l <;> simp [choices]
    | succ s =>
      simp only [choices, List.mem_append, List.mem_map, ih, List.sublist_cons_iff]
      constructor
      · rintro (⟨a,b⟩ | ⟨ys,⟨a,b⟩,rfl⟩)
        · exact ⟨Or.inl a,b⟩
        · exact ⟨Or.inr ⟨ys,rfl,a⟩,by simp [b]⟩
      · rintro ⟨a,b⟩
        rcases a with a | ⟨ys,rfl,a⟩
        · exact Or.inl ⟨a,b⟩
        · exact Or.inr ⟨ys,⟨a,by simpa using b⟩,rfl⟩

theorem cons_nodup (x : K) {ls : List (List K)} (h : ls.Nodup) :
    (ls.map (x :: ·)).Nodup := by
  induction ls with
  | nil => simp
  | cons l ls ih =>
    have k := List.nodup_cons.mp h
    rw [List.map_cons, List.nodup_cons]
    exact ⟨by simpa using k.1, ih k.2⟩

theorem choices_nodup {xs : List K} (h : xs.Nodup) (s : Nat) :
    (choices xs s).Nodup := by
  induction xs generalizing s with
  | nil => cases s <;> simp [choices]
  | cons x xs ih =>
    have n := List.nodup_cons.mp h
    cases s with
    | zero => simp [choices]
    | succ s =>
      rw [choices,List.nodup_append]
      refine ⟨ih n.2 _,cons_nodup x (ih n.2 _),?_⟩
      intro l hl r hr e
      obtain ⟨ys,_,ey⟩ := List.mem_map.mp hr
      have u := (mem_choices.mp hl).1.subset
      exact n.1 (u (by rw [e,← ey]; simp))

theorem choose_nonempty (xs : List K) {s : Nat} (h : s ≤ xs.length) :
    choices xs s ≠ [] := by
  have a : xs.take s ∈ choices xs s := mem_choices.mpr
    ⟨List.take_sublist _ _, by rw [List.length_take]; omega⟩
  intro e
  simp [e] at a

theorem count_join (xs ys : List X) (f : X → Rat) :
    Mass.count (xs ++ ys) f = Mass.count xs f + Mass.count ys f := by
  induction xs with
  | nil => simp only [List.nil_append, Mass.count_nil]; grind
  | cons x xs ih => simp only [List.cons_append,Mass.count_cons,ih]; grind

theorem count_map (xs : List X) (g : X → Y) (f : Y → Rat) :
    Mass.count (xs.map g) f = Mass.count xs (fun x ↦ f (g x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, Mass.count_cons,ih]

theorem size_choices (xs : List K) (s : Nat) :
    Mass.size (choices xs s) = ways xs.length s := by
  unfold Mass.size
  induction xs generalizing s with
  | nil => cases s <;> simp only [choices,Mass.count_cons,Mass.count_nil,
      List.length_nil,ways] <;> grind
  | cons x xs ih =>
    cases s <;> simp only [choices,Mass.count_cons,Mass.count_nil,
      List.length_cons,ways,count_join,count_map,ih] <;> grind

end Branching.Program.Sample

namespace Branching.Program.Sample

open TraceBias TraceBias.Cube
open scoped Classical

variable {K X : Type} {s n : Nat}

theorem count_agree (xs : List X) (f g : X → Rat)
    (h : ∀ i ∈ xs, f i = g i) : Mass.count xs f = Mass.count xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [Mass.count_cons, h a (List.mem_cons_self ..),
      ih (fun i k ↦ h i (List.mem_cons_of_mem _ k))]

theorem count_le (xs : List X) (f g : X → Rat)
    (h : ∀ i ∈ xs, f i ≤ g i) : Mass.count xs f ≤ Mass.count xs g := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons a xs ih =>
    simp only [Mass.count_cons]
    exact sum_mono (h a (by simp)) (ih (fun i k ↦ h i (List.mem_cons_of_mem _ k)))

theorem reciprocal {a b : Rat} (ha : 0 < a) (h : a ≤ b) : b⁻¹ ≤ a⁻¹ := by
  have hb : 0 < b := by grind
  have hi := Rat.le_of_lt (Rat.inv_pos.mpr ha)
  have hj := Rat.le_of_lt (Rat.inv_pos.mpr hb)
  have r := Rat.mul_le_mul_of_nonneg_left h hi
  rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt ha)] at r
  have z := Rat.mul_le_mul_of_nonneg_right r hj
  rw [Rat.mul_assoc, Rat.mul_inv_cancel _ (Rat.ne_of_gt hb)] at z
  grind

noncomputable def clear (seen l : List K) : Bool :=
  decide (∀ i ∈ seen, i ∉ l)

theorem clear_cons (seen xs : List K) (x : K) :
    clear seen (x::xs) = (decide (x ∉ seen) && clear seen xs) := by
  apply Bool.eq_iff_iff.mpr
  simp only [clear, decide_eq_true_eq, Bool.and_eq_true]
  simp only [List.mem_cons]
  grind

theorem count_avoiding (xs seen : List K) (s : Nat) :
    (Mass.count (choices xs s) fun l ↦ Leaf.bit (clear seen l)) =
      ways (Parts.free xs seen).length s := by
  induction xs generalizing s with
  | nil =>
    cases s <;> simp [choices,Parts.free,clear,Leaf.bit,Mass.count_cons,Mass.count_nil,ways] <;> grind
  | cons x xs ih =>
    cases s with
    | zero => simp [choices,clear,Leaf.bit,Mass.count_cons,Mass.count_nil,ways] <;> grind
    | succ s =>
      simp only [choices,count_join,count_map,clear_cons,ih]
      by_cases e : x ∈ seen
      · have z : (Mass.count (choices xs s) fun l ↦
            Leaf.bit (decide (x ∉ seen) && clear seen l)) = 0 := by
          simp [e,Leaf.bit,Mass.zero]
        rw [z]
        simp [Parts.free,e] <;> grind
      · have u : (Mass.count (choices xs s) fun l ↦
            Leaf.bit (decide (x ∉ seen) && clear seen l)) = ways (Parts.free xs seen).length s := by
          simpa [e] using ih s
        rw [u]
        simp [Parts.free,e,ways]

def chance (n s h : Nat) : Rat := (ways n s)⁻¹ * ways h s

theorem chance_mono (hn : s ≤ n) {h h' : Nat} (hh : h ≤ h') :
    chance n s h ≤ chance n s h' :=
  Rat.mul_le_mul_of_nonneg_left (ways_mono s hh)
    (Rat.le_of_lt (Rat.inv_pos.mpr (ways_pos hn)))

theorem chance_pos (hn : s ≤ n) {h : Nat} (hh : s ≤ h) :
    0 < chance n s h :=
  Rat.mul_pos (Rat.inv_pos.mpr (ways_pos hn)) (ways_pos hh)

def draw (xs : List K) (s : Nat) (h : s ≤ xs.length) : Mass (List K) :=
  Mass.uniform (choices xs s) (choose_nonempty xs h)

theorem draw_avg (xs : List K) (h : s ≤ xs.length) : IsAverage (draw xs s h) :=
  Mass.uniform_avg _ _

theorem prob (xs seen : List K) (h : s ≤ xs.length) :
    (draw xs s h fun l ↦ Leaf.bit (clear seen l)) =
      chance xs.length s (Parts.free xs seen).length := by
  simp only [draw,Mass.uniform_eval,size_choices,count_avoiding,chance]

theorem draw_agree (xs : List K) (h : s ≤ xs.length) {f g : List K → Rat}
    (e : ∀ i ∈ choices xs s, f i = g i) :
    draw xs s h f = draw xs s h g := by
  simp only [draw,Mass.uniform_eval,count_agree _ _ _ e]

variable (P : Parts K)

/-- Total map into the type of allowed masks, only used on sublists of u. -/
noncomputable def dir (l : List K) : P.Dir :=
  if a : l.Sublist P.u then ⟨l,a⟩ else ⟨[],List.nil_sublist _⟩

theorem dir_val (l : List K) (e : l.Sublist P.u) : (dir P l).val = l := by
  simp [dir,e]

noncomputable def rows (s : Nat) (h : s ≤ P.u.length) : Mass P.Dir :=
  push (draw P.u s h) (dir P)

theorem rows_avg (h : s ≤ P.u.length) : IsAverage (rows P s h) :=
  push_avg (draw_avg _ _) _

theorem rows_mass (seen : List K) (h : s ≤ P.u.length) :
    P.mass (rows P s h) seen = chance P.u.length s (Parts.free P.u seen).length := by
  rw [← prob _ _ h]
  change (draw P.u s h fun l ↦ Leaf.bit (P.avoids seen (dir P l))) = _
  apply draw_agree
  intro i hi
  simp only [Parts.avoids,dir_val P i (mem_choices.mp hi).1,clear]

theorem rows_lower (seen : List K) (h : s ≤ P.u.length)
    {u : Nat} (su : s ≤ u) (hu : u ≤ (Parts.free P.u seen).length) :
    0 < P.mass (rows P s h) seen ∧
      (P.mass (rows P s h) seen)⁻¹ ≤ (chance P.u.length s u)⁻¹ := by
  rw [rows_mass]
  exact ⟨chance_pos h (Nat.le_trans su hu),
    reciprocal (chance_pos h su) (chance_mono h hu)⟩

end Branching.Program.Sample

namespace Branching.Program.Sample

open TraceBias TraceBias.Cube
open scoped Classical

variable {K X : Type} {s : Nat}

theorem delta_iff (xs ys : List K) (a : K) (hx : xs.Nodup) (hy : ys.Nodup) :
    a ∈ Pole.delta xs ys ↔ ¬(a ∈ xs ↔ a ∈ ys) := by
  induction xs with
  | nil => simp [Pole.delta]
  | cons x xs ih =>
    have n := List.nodup_cons.mp hx
    have k := ih n.2
    have h := Pole.delta_nodup xs ys hy
    rw [Pole.delta]
    unfold Pole.toggle
    by_cases e : x ∈ Pole.delta xs ys
    · rw [ite_eq_left e,h.mem_erase_iff,List.mem_cons]
      grind
    · rw [ite_eq_right e,List.mem_cons,List.mem_cons]
      grind

theorem recover (l xs : List K) (h : l.Sublist xs) (nd : xs.Nodup) :
    xs.filter (fun x ↦ decide (x ∈ l)) = l := by
  induction h with
  | slnil => rfl
  | @cons a b i h ih =>
    have n := List.nodup_cons.mp nd
    have hn : i ∉ a := fun t ↦ n.1 (h.subset t)
    simp only [List.filter_cons, hn, decide_false, Bool.false_eq_true,
      ↓reduceIte, ih n.2]
  | @cons_cons a b i h ih =>
    have n := List.nodup_cons.mp nd
    have e : b.filter (fun x ↦ decide (x ∈ i::a)) =
        b.filter (fun x ↦ decide (x ∈ a)) := by
      apply List.filter_congr
      intro j hj
      have ne : j ≠ i := fun k ↦ n.1 (k ▸ hj)
      simp [ne]
    rw [List.filter_cons,e,ih n.2]
    simp

variable (P : Parts K)

theorem dir_ext (a b : P.Dir) (h : ∀ i, i ∈ a.val ↔ i ∈ b.val) : a = b := by
  apply Subtype.ext
  have e : P.u.filter (fun i ↦ decide (i ∈ a.val)) =
      P.u.filter (fun i ↦ decide (i ∈ b.val)) := by
    apply List.filter_congr
    intro i _
    simp [h i]
  simpa only [recover _ _ a.property P.hu,recover _ _ b.property P.hu] using e

theorem dir_eq (a b : P.Dir) (h : Pole.delta a.val b.val = []) : a = b := by
  apply dir_ext
  intro i
  have e := delta_iff a.val b.val i (a.property.nodup P.hu) (b.property.nodup P.hu)
  simpa [h] using e

/-- Given three directions the third degeneracy fixes at most one fourth. -/
theorem last_unique (a b c d d' : P.Dir)
    (h : Pole.delta (Pole.delta a.val d.val) (Pole.delta b.val c.val) = [])
    (h' : Pole.delta (Pole.delta a.val d'.val) (Pole.delta b.val c.val) = []) :
    d = d' := by
  apply dir_ext
  intro i
  have n (x : P.Dir) := x.property.nodup P.hu
  have q (x : P.Dir) := delta_iff (Pole.delta a.val x.val) (Pole.delta b.val c.val) i
    (Pole.delta_nodup _ _ (n x)) (Pole.delta_nodup _ _ (n c))
  have z := q d
  have z' := q d'
  rw [h] at z
  rw [h'] at z'
  have y := delta_iff a.val d.val i (n a) (n d)
  have y' := delta_iff a.val d'.val i (n a) (n d')
  simp at z z'
  grind

theorem rows_supported (h : s ≤ P.u.length) (f g : P.Dir → Rat)
    (e : ∀ d, d.val.length = s → f d ≤ g d) : rows P s h f ≤ rows P s h g := by
  change (draw P.u s h fun l ↦ f (dir P l)) ≤ (draw P.u s h fun l ↦ g (dir P l))
  simp only [draw,Mass.uniform_eval,size_choices]
  refine Rat.mul_le_mul_of_nonneg_left (count_le _ _ _ ?_)
    (Rat.le_of_lt (Rat.inv_pos.mpr (ways_pos h)))
  intro l hl
  have k := mem_choices.mp hl
  exact e _ (by rw [dir_val _ _ k.1]; exact k.2)

/-- A Boolean test true on at most one sampled set has at most one atom of mass. -/
theorem atom (h : s ≤ P.u.length) (test : P.Dir → Bool)
    (one : ∀ a b, test a = true → test b = true → a = b) :
    (rows P s h fun d ↦ Leaf.bit (test d)) ≤ (ways P.u.length s)⁻¹ := by
  let f (l : List K) := Leaf.bit (test (dir P l))
  change draw P.u s h f ≤ _
  have upper : Mass.count (choices P.u s) f ≤ 1 := by
    by_cases yes : ∃ l ∈ choices P.u s, test (dir P l) = true
    · obtain ⟨l,hl,t⟩ := yes
      rw [← Control.count_one (choices P.u s) l 1 hl (choices_nodup P.hu s)]
      apply count_le
      intro i hi
      have eq : test (dir P i) = true → i = l := by
        intro a
        have z := congrArg Subtype.val (one _ _ a t)
        simpa only [dir_val _ _ (mem_choices.mp hi).1,
          dir_val _ _ (mem_choices.mp hl).1] using z
      unfold f Leaf.bit
      split <;> split <;> grind
    · have zero (i : List K) (hi : i ∈ choices P.u s) : f i = 0 := by
        have n : ¬test (dir P i) = true := fun t ↦ yes ⟨i,hi,t⟩
        simp [f,Leaf.bit,n]
      rw [Control.count_zero _ _ zero]
      grind
  have u := Rat.mul_le_mul_of_nonneg_left upper
    (Rat.le_of_lt (Rat.inv_pos.mpr (ways_pos h)))
  simpa only [draw,Mass.uniform_eval,size_choices,Rat.mul_one] using u

end Branching.Program.Sample

namespace Branching.Program.Sample

open TraceBias TraceBias.Cube
open scoped Classical

variable {K : Type} (P : Parts K) {s : Nat}

def sized (s : Nat) (t : P.Four) : Prop :=
  t.1.1.val.length = s ∧ t.1.2.val.length = s ∧
    t.2.1.val.length = s ∧ t.2.2.val.length = s

noncomputable def bad (s : Nat) (t : P.Four) : Bool :=
  decide (¬(P.Good t ∧ sized P s t))

theorem safe (t : P.Four) (e : bad P s t = false) : P.Good t ∧ sized P s t := by
  simpa [bad] using e

theorem eq_atom (h : s ≤ P.u.length) (a : P.Dir) :
    (rows P s h fun b ↦ Leaf.bit (decide (a = b))) ≤ (ways P.u.length s)⁻¹ := by
  apply atom
  simp

theorem delta_atom (h : s ≤ P.u.length) (a b c : P.Dir) :
    (rows P s h fun d ↦ Leaf.bit (decide (Pole.delta (Pole.delta a.val d.val)
      (Pole.delta b.val c.val) = []))) ≤ (ways P.u.length s)⁻¹ := by
  apply atom
  intro i j hi hj
  exact last_unique P a b c i j (of_decide_eq_true hi) (of_decide_eq_true hj)

theorem bad_union (t : P.Four) (u : sized P s t) :
    Leaf.bit (bad P s t) ≤ Leaf.bit (decide (t.1.1 = t.1.2)) +
      (Leaf.bit (decide (t.2.1 = t.2.2)) +
        Leaf.bit (decide (Pole.delta (P.dx t) (P.dy t) = []))) := by
  have g : P.dx t = [] → t.2.1 = t.2.2 := dir_eq P _ _
  have g' : P.dy t = [] → t.1.1 = t.1.2 := dir_eq P _ _
  simp only [bad, Leaf.bit, decide_eq_true_eq, u, and_true, Parts.Good]
  split <;> split <;> split <;> split <;> grind

/-- Two equal-pair tests and one collision of symmetric differences. -/
theorem rare (h : s ≤ P.u.length) :
    (Record.directions (rows P s h) (rows P s h)
       fun t ↦ Leaf.bit (bad P s t)) ≤ 3 * (ways P.u.length s)⁻¹ := by
  let A := rows P s h
  have av : IsAverage A := rows_avg P h
  let c := (ways P.u.length s)⁻¹
  let R (b e a d : P.Dir) :=
    Leaf.bit (decide (b = e)) + (Leaf.bit (decide (a = d)) +
      Leaf.bit (decide (Pole.delta (Pole.delta a.val d.val)
        (Pole.delta b.val e.val) = [])))
  refine Rat.le_trans (b := A fun b ↦ A fun e ↦ A fun a ↦ A fun d ↦ R b e a d) ?_ ?_
  · simp only [Record.directions, Mass.pair_eval]
    exact rows_supported P h _ _ fun b hb ↦ rows_supported P h _ _ fun e he ↦
      rows_supported P h _ _ fun a ha ↦ rows_supported P h _ _ fun d hd ↦
      bad_union P ((b,e),(a,d)) ⟨hb,he,ha,hd⟩
  · apply av.bound
    intro b
    have k (e a : P.Dir) :
        (A fun d ↦ R b e a d) ≤ Leaf.bit (decide (b = e)) + (c+c) := by
      simp only [R,A,Mass.add,(rows_avg P h).const]
      exact sum_mono Rat.le_refl (sum_mono (eq_atom P h a) (delta_atom P h a b e))
    refine Rat.le_trans (A.mono _ _ fun e ↦ av.bound (k e)) ?_
    rw [A.add, av.const]
    have t : (A fun e ↦ Leaf.bit (decide (b = e))) ≤ c := eq_atom P h b
    change _ ≤ 3 * c
    grind

end Branching.Program.Sample

namespace Branching.Program.Sample

open TraceBias TraceBias.Cube
open scoped Classical

variable {K : Type}

abbrev Trial (K : Type) := List K × List K

/-- Two sizes for the probes and three guaranteed lower bounds on
the numbers of distinct coordinates missed by the indicated color. -/
structure Sizes (P : Parts K) where
  s : Nat
  r : Nat
  u : Nat
  y : Nat
  z : Nat
  su : s ≤ u
  ry : r ≤ y
  rz : r ≤ z
  hu : u ≤ P.u.length
  hy : y ≤ P.y.length
  hz : z ≤ P.z.length

namespace Sizes

variable {P : Parts K} (L : Sizes P)

theorem row_len : L.s ≤ P.u.length := Nat.le_trans L.su L.hu
theorem y_len : L.r ≤ P.y.length := Nat.le_trans L.ry L.hy
theorem z_len : L.r ≤ P.z.length := Nat.le_trans L.rz L.hz

def probY := chance P.y.length L.r
def probZ := chance P.z.length L.r
def redCost := (chance P.u.length L.s L.u)⁻¹
def blueCost := (L.probY L.y * L.probZ L.z)⁻¹
def bound4 := sq (sq L.blueCost)
def rareCost := 3 * (ways P.u.length L.s)⁻¹
def tightCost (w : Nat) := L.probY (w + 8*L.s) + L.probZ w

noncomputable def A := rows P L.s L.row_len
def V := (draw P.y L.r L.y_len).pair (draw P.z L.r L.z_len)

theorem av : IsAverage L.V := (draw_avg _ _).pair (draw_avg _ _)

theorem chance_nonneg {s n h : Nat} (hs : s ≤ n) : 0 ≤ chance n s h :=
  Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr (ways_pos hs))) (ways_nonneg h s)

theorem red_pos : 0 < L.redCost := Rat.inv_pos.mpr (chance_pos L.row_len L.su)

theorem blue_pos : 0 < L.blueCost :=
  Rat.inv_pos.mpr (Rat.mul_pos (chance_pos L.y_len L.ry) (chance_pos L.z_len L.rz))

theorem tight_nonneg (w : Nat) : 0 ≤ L.tightCost w := by
  have a : 0 ≤ L.probY (w + 8*L.s) := chance_nonneg L.y_len
  have b : 0 ≤ L.probZ w := chance_nonneg L.z_len
  unfold tightCost
  grind

noncomputable def hit (seen : List K) := L.probY (Parts.free P.y seen).length *
    L.probZ (Parts.free P.z seen).length

def enough (seen : List K) : Prop :=
  L.y ≤ (Parts.free P.y seen).length ∧ L.z ≤ (Parts.free P.z seen).length

theorem lower (seen : List K) (h : L.enough seen) :
    0 < L.hit seen ∧ (L.hit seen)⁻¹ ≤ L.blueCost := by
  have y := chance_pos L.y_len L.ry
  have z := chance_pos L.z_len L.rz
  have y' := chance_pos L.y_len (Nat.le_trans L.ry h.1)
  have z' := chance_pos L.z_len (Nat.le_trans L.rz h.2)
  exact ⟨Rat.mul_pos y' z', reciprocal (Rat.mul_pos y z)
    (product_mono (Rat.le_of_lt y) (Rat.le_of_lt z')
      (chance_mono L.y_len h.1) (chance_mono L.z_len h.2))⟩

noncomputable def avoid (seen : List K) (j : Trial K) : Rat :=
  Leaf.bit (clear seen j.1) * Leaf.bit (clear seen j.2)

theorem V_avoid (seen : List K) : L.V (avoid seen) = L.hit seen := by
  simp only [V, Mass.pair_eval, avoid, Mass.scale, Mass.right, prob, hit, probY, probZ]

variable (bp : List K × Bool → Bool)

noncomputable def weight (v : List K × Bool) (j : Trial K) : Rat :=
  if bp v then (L.hit v.1)⁻¹ * avoid v.1 j else 0

theorem V_weight (good : ∀ v, bp v = true → L.enough v.1)
    (v : List K × Bool) : L.V (L.weight bp v) = Leaf.bit (bp v) := by
  unfold weight
  by_cases h : bp v = true
  · have u := (L.lower v.1 (good v h)).1
    simp only [h,↓reduceIte,Mass.scale,L.V_avoid,Leaf.bit]
    exact Rat.inv_mul_cancel _ (Rat.ne_of_gt u)
  · simp [h,Leaf.bit,Mass.zero]

theorem weight_cap (good : ∀ v, bp v = true → L.enough v.1)
    (v : List K × Bool) (j : Trial K) :
    0 ≤ L.weight bp v j ∧ L.weight bp v j ≤ L.blueCost := by
  have b := L.blue_pos
  by_cases h : bp v = true
  · have u := L.lower v.1 (good v h)
    have k := Rat.inv_pos.mpr u.1
    simp only [weight,h,↓reduceIte,avoid,Leaf.bit]
    split <;> split <;> grind
  · simp [weight,h] <;> grind

end Sizes
end Branching.Program.Sample

namespace Branching.Program.Sample.Sizes

open TraceBias TraceBias.Cube
open scoped Classical

variable {K : Type} {P : Parts K} (L : Sizes P) (bp : List K × Bool → Bool)
variable (T : Tree K Bool)

theorem mul_bounds {x y a b : Rat} (hx : 0 ≤ x ∧ x ≤ a) (hy : 0 ≤ y ∧ y ≤ b) :
    0 ≤ x * y ∧ x * y ≤ a * b :=
  ⟨Rat.mul_nonneg hx.1 hy.1,
    product_mono hx.1 (Rat.le_trans hy.1 hy.2) hx.2 hy.2⟩

theorem score_cap (good : ∀ v, bp v = true → L.enough v.1)
    (t : P.Four) (x : Bits K) (j : Trial K) :
    0 ≤ P.score T.logged (L.weight bp) t x j ∧
      P.score T.logged (L.weight bp) t x j ≤ L.bound4 := by
  have c (v : List K × Bool) := L.weight_cap bp good v j
  unfold Parts.score Parts.joined bound4 sq
  exact mul_bounds (mul_bounds (c _) (c _)) (mul_bounds (c _) (c _))

theorem clear_join (a b l : List K) :
    clear (a ++ b) l = true ↔ clear a l = true ∧ clear b l = true := by
  simp [clear]
  grind

theorem avoid_of_ne (v : List K × Bool) (j : Trial K) (nz : L.weight bp v j ≠ 0) :
    clear v.1 j.1 = true ∧ clear v.1 j.2 = true := by
  unfold weight avoid Leaf.bit at nz
  split at nz <;> try contradiction
  split at nz <;> split at nz <;> simp_all

theorem both_ne {x y : Rat} (e : x * y ≠ 0) : x ≠ 0 ∧ y ≠ 0 := by
  constructor <;> intro h <;> simp [h] at e

/-- A nonzero product forces the same two trial sets to avoid the
whole log, even for adaptive queries and repeated tests. -/
theorem score_ne (t : P.Four) (x : Bits K) (j : Trial K)
    (nz : P.score T.logged (L.weight bp) t x j ≠ 0) :
    let seen := ((P.joint T.logged t).see x).1
    clear seen j.1 = true ∧ clear seen j.2 = true := by
  simp only [Parts.score, Parts.joined, Parts.joint, Tree.see_both,
    Tree.see_shifted, Tree.see_logged, clear_join] at nz ⊢
  have a := both_ne (both_ne nz).1
  have b := both_ne (both_ne nz).2
  have c := L.avoid_of_ne bp _ _ a.1
  have d := L.avoid_of_ne bp _ _ a.2
  have e := L.avoid_of_ne bp _ _ b.1
  have f := L.avoid_of_ne bp _ _ b.2
  exact ⟨⟨⟨c.1,d.1⟩,⟨e.1,f.1⟩⟩,⟨⟨c.2,d.2⟩,⟨e.2,f.2⟩⟩⟩

theorem shared (good : ∀ v, bp v = true → L.enough v.1)
    (t : P.Four) (x : Bits K) :
    let seen := ((P.joint T.logged t).see x).1
    L.V (P.score T.logged (L.weight bp) t x) ≤ L.bound4 * L.hit seen := by
  dsimp only
  rw [← L.V_avoid, ← L.V.scale]
  apply L.V.mono
  intro j
  by_cases q : P.score T.logged (L.weight bp) t x j = 0
  · rw [q]
    exact Rat.mul_nonneg (sq_nonneg _) (Rat.mul_nonneg (Leaf.bit_pos _) (Leaf.bit_pos _))
  · obtain ⟨a,b⟩ := L.score_ne bp T t x j q
    simp only [avoid, a, b, Leaf.bit, ↓reduceIte, Rat.mul_one]
    exact (L.score_cap bp T good t x j).2

end Branching.Program.Sample.Sizes

namespace Branching.Program.Sample.Sizes

open TraceBias TraceBias.Cube
open scoped Classical

variable {K : Type} {P : Parts K} (L : Sizes P) {w : Nat}

theorem chance_le_one {n r h : Nat} (hr : r ≤ n) (hh : h ≤ n) :
    chance n r h ≤ 1 := by
  refine Rat.le_trans (chance_mono hr hh) ?_
  unfold chance
  rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt (ways_pos hr))]
  exact Rat.le_refl

theorem tight {t : P.Four} {seen : List K} (h : sized P L.s t)
    (hc : ¬P.Room w t seen) : L.hit seen ≤ L.tightCost w := by
  have dx : (P.dx t).length ≤ 2 * L.s := by
    unfold Parts.dx
    refine Nat.le_trans (Pole.delta_length _ _) ?_
    rw [h.2.2.1,h.2.2.2]
    omega
  have dy : (P.dy t).length ≤ 2 * L.s := by
    unfold Parts.dy
    refine Nat.le_trans (Pole.delta_length _ _) ?_
    rw [h.1,h.2.1]
    omega
  have few : (Parts.free P.y seen).length ≤ w + 8 * L.s ∨
      (Parts.free P.z seen).length ≤ w := by
    unfold Parts.Room at hc
    omega
  have y0 : 0 ≤ L.probY (Parts.free P.y seen).length := chance_nonneg L.y_len
  have y1 : L.probY (Parts.free P.y seen).length ≤ 1 :=
    chance_le_one L.y_len (Parts.free_sub P.y seen).length_le
  have z1 : L.probZ (Parts.free P.z seen).length ≤ 1 :=
    chance_le_one L.z_len (Parts.free_sub P.z seen).length_le
  have u : 0 ≤ L.probY (w + 8*L.s) := chance_nonneg L.y_len
  have v : 0 ≤ L.probZ w := chance_nonneg L.z_len
  unfold hit tightCost
  cases few with
  | inl a =>
    have r : L.probY (Parts.free P.y seen).length ≤ L.probY (w + 8*L.s) :=
      chance_mono L.y_len a
    have m := product_mono y0 (show (0 : Rat) ≤ 1 by decide) r z1
    rw [Rat.mul_one] at m
    grind
  | inr a =>
    have r : L.probZ (Parts.free P.z seen).length ≤ L.probZ w :=
      chance_mono L.z_len a
    have m := product_mono y0 v y1 r
    rw [Rat.one_mul] at m
    grind

/-- This is an explicit rational expression in the sample sizes, missed
set thresholds, three block lengths, and algebraic rank parameter. -/
def loss (w : Nat) : Rat :=
  sq L.redCost * sq L.redCost *
    (L.bound4 * (L.rareCost + L.tightCost w + ((2 : Rat)^((w+31)/32))⁻¹))

variable {e : Rat}

/-- All finite sampling assumptions in the general record bound follow from
two threshold checks, one per color, and the numerical budget. -/
noncomputable def trials (R T : Tree K Bool) (rp bp : List K × Bool → Bool)
    (red : ∀ v, rp v = true → L.u ≤ (Parts.free P.u v.1).length)
    (blue : ∀ v, bp v = true → L.enough v.1)
    (budget : L.loss w ≤ sq (sq e)) :
    P.Trials (Trial K) w R rp T.logged bp e where
  A := L.A
  B := L.A
  V := L.V
  avgA := rows_avg P L.row_len
  avgB := rows_avg P L.row_len
  avgV := L.av
  u := L.weight bp
  av := L.V_weight bp blue
  r := L.redCost
  s := L.redCost
  W := L.bound4
  β := L.rareCost
  δ := L.tightCost w
  hr := Rat.le_of_lt L.red_pos
  hs := Rat.le_of_lt L.red_pos
  hW := sq_nonneg _
  hd := L.tight_nonneg w
  redA _ h := rows_lower P _ L.row_len L.su (red _ h)
  redB _ h := rows_lower P _ L.row_len L.su (red _ h)
  bad := bad P L.s
  regular t k := (safe P t k).1
  rare := rare P L.row_len
  weights := L.score_cap bp T blue
  small t x k h := Rat.le_trans (L.shared bp T blue t x)
    (Rat.mul_le_mul_of_nonneg_left
      (L.tight (safe P t k).2 (of_decide_eq_true h)) (sq_nonneg _))
  budget := budget

end Branching.Program.Sample.Sizes

namespace Branching.Program.Sample

open TraceBias TraceBias.Cube
open Machine
open Lean.Grind
open scoped Classical

variable {K Q C : Type} {P : Parts K} {m w : Nat} {e : Rat}

/-- The thresholds can be different on every record, for example as
functions of the total counts advertised by the two sides. -/
def Valid (H : Screening K Q C) (t : Ticket Q C) (L : Sizes P) (w : Nat) (e : Rat) :
    Prop :=
  (∀ seen, H.allow false t seen = true → L.u ≤ (Parts.free P.u seen).length) ∧
  (∀ seen, H.allow true t seen = true → L.enough seen) ∧
  L.loss w ≤ sq (sq e)

variable (D : Machine K Q) (H : Screening K Q C) (p : Plan)

noncomputable def from_sizes (t : Ticket Q C)
    (h : ∃ L : Sizes P, Valid H t L w e) :
    P.Trials (Trial K) w (D.red p t) (accept H false t)
      (D.blue p t) (accept H true t) e := by
  let L := Classical.choose h
  have q : Valid H t L w e := Classical.choose_spec h
  refine L.trials (D.red p t) (D.check true p D.entry t.1)
    (accept H false t) (accept H true t) ?_ ?_ q.2.2
  · intro v hv
    exact q.1 v.1 (Bool.and_eq_true _ _ |>.mp hv).2
  · intro v hv
    exact q.2.1 v.1 (Bool.and_eq_true _ _ |>.mp hv).2

variable [Field K] [IsCharP K 2]

/-- For a fixed coloring only a count of records, failure probability,
and the elementary numerical inequalities remain to be estimated. -/
theorem finite_bound (P : Parts K) (he : 0 ≤ e)
    (period : ∀ x : K, x^(2^m) = x) (lo : 64 * 2^m ≤ w*w) (hi : w ≤ 2^m)
    (xs : List (Ticket Q C)) (nd : xs.Nodup)
    (covers : ∀ x, D.good H p x = true → D.ticket H p x ∈ xs)
    (num : ∀ t ∈ xs, ∃ L : Sizes P, Valid H t L w e) :
    let correlation := law P.all (D.phase p P m)
    let cost := Mass.size xs * e + law P.all (D.failed H p);
    -cost ≤ correlation ∧ correlation ≤ cost :=
  D.global_bound H p P he period lo hi xs nd covers
    (fun t k ↦ from_sizes D H p t (num t k))

theorem finite_error (P : Parts K) (he : 0 ≤ e)
    (period : ∀ x : K, x^(2^m) = x) (lo : 64 * 2^m ≤ w*w) (hi : w ≤ 2^m)
    (xs : List (Ticket Q C)) (nd : xs.Nodup)
    (covers : ∀ x, D.good H p x = true → D.ticket H p x ∈ xs)
    (num : ∀ t ∈ xs, ∃ L : Sizes P, Valid H t L w e)
    (small : Mass.size xs * e + law P.all (D.failed H p) < 1) :
    ∃ x, D.answer p x ≠ P.output m x :=
  D.exists_error H p P he period lo hi xs nd covers
    (fun t k ↦ from_sizes D H p t (num t k)) small

end Branching.Program.Sample
