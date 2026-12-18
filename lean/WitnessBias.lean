import UniformSamples

/-!
# Four-corner upper bound for nondeterministic witnesses

The residual test may be an arbitrary predicate independent of the two
chosen sets of trial columns. In particular it can quantify over all local
paths between specified endpoints. There is no weighting by multiplicity.
-/
namespace Branching.Program.Witness

open TraceBias TraceBias.Cube Sample
open scoped Classical
open Lean.Grind

variable {K I : Type} {m s w : Nat} (P : Parts K)

/-- A residual test has no access to the chosen columns. -/
def Blind (j : List K) (G : Bits K → Bool) : Prop :=
  ∀ x y, (∀ i, i ∉ j → x i = y i) → G x = G y

theorem retained {a b j l : List K} (sub : a.Sublist b) (inc : a ⊆ j) :
    a.length ≤ (Parts.free b (Parts.free l j)).length := by
  have h := sub.filter (fun i ↦ decide (i ∉ Parts.free l j))
  have q : a.filter (fun i ↦ decide (i ∉ Parts.free l j)) = a := by
    apply List.filter_eq_self.mpr
    intro i hi
    exact decide_eq_true (fun z ↦ Parts.free_out z (inc hi))
  rw [q] at h
  exact h.length_le

theorem room {r : P.Four} {y z : List K}
    (hy : y.Sublist P.y) (hz : z.Sublist P.z)
    (sy : w+8*s ≤ y.length) (sz : w ≤ z.length)
    (h : sized P s r) :
    P.Room w r (Parts.free P.all (y ++ z)) := by
  have dy := retained (l:=P.all) hy (j:=y ++ z) (fun _ a ↦ List.mem_append_left z a)
  have dz := retained (l:=P.all) hz (j:=y ++ z) (fun _ a ↦ List.mem_append_right y a)
  have x : (P.dx r).length ≤ 2*s := by
    refine Nat.le_trans (Pole.delta_length _ _) ?_
    rw [h.2.2.1,h.2.2.2]
    omega
  have y' : (P.dy r).length ≤ 2*s := by
    refine Nat.le_trans (Pole.delta_length _ _) ?_
    rw [h.1,h.2.1]
    omega
  exact ⟨by omega, by omega⟩

theorem act_away {j : List K} (p : Pick P.all (Parts.free P.all j))
    (z : Bits K × Bits K) (x : Bits K) (i : K) (ni : i ∉ j) :
    p.act z x i = x i := by
  by_cases h : i ∈ P.all
  · exact p.act_off z x i (List.mem_filter.mpr ⟨h,decide_eq_true ni⟩)
  have r : i ∉ p.rows := fun t ↦ h (p.rowInside i t)
  have c : i ∉ p.cols := fun t ↦ h (p.colInside i t)
  simp only [Pick.act,turnList_off _ _ _ _ r,turnList_off _ _ _ _ c]

theorem fixed {j : List K} {G : Bits K → Bool} (g : Blind j G)
    (p : Pick P.all (Parts.free P.all j)) (z : Bits K × Bits K)
    (x : Bits K) (a b : P.Dir) :
    G (P.shifted a b (p.act z x)) = G (P.shifted a b x) := by
  apply g
  intro i hi
  simp only [Parts.shifted,turnList,act_away P p z x i hi]

noncomputable def gates (G : Bits K → Bool) (r : P.Four) (x : Bits K) : Bool :=
  G (P.shifted r.2.1 r.1.1 x) && G (P.shifted r.2.1 r.1.2 x) &&
  G (P.shifted r.2.2 r.1.1 x) && G (P.shifted r.2.2 r.1.2 x)

variable [Field K] [IsCharP K 2]

noncomputable def kernel (m : Nat) (b : Bool) (G : Bits K → Bool) (x : Bits K)
    (_ : Unit) : Rat := Leaf.bit (G x) * (Polar.sign b * P.amplitude m x)

omit [IsCharP K 2] in
theorem four_eq (b : Bool) (G : Bits K → Bool) (r : P.Four) (x : Bits K) :
    Record.four P.shifted (kernel P m b G) r x () =
      Leaf.bit (gates P G r x) * P.product m r x := by
  have e (v w : Bool) : Leaf.bit (v && w) = Leaf.bit v * Leaf.bit w := by
    cases v <;> cases w <;> simp [Leaf.bit]
  simp only [Record.four,Record.corner,kernel,gates,e,Parts.product]
  cases b <;> simp only [Polar.sign, Bool.false_eq_true, ↓reduceIte] <;> grind

theorem local_cap {j : List K} {G : Bits K → Bool} (g : Blind j G)
    (b : Bool) (r : P.Four)
    (period : ∀ x : K, x^(2^m) = x) (lo : 64*2^m ≤ w*w) (hi : w ≤ 2^m)
    (ok : P.Good r) (enough : P.Room w r (Parts.free P.all j)) :
    (law P.all fun x ↦ Record.four P.shifted (kernel P m b G) r x ()) ≤
      ((2 : Rat)^((w+31)/32))⁻¹ := by
  obtain ⟨p,hp⟩ := P.select r (Parts.free P.all j) period lo hi
  let f (x : Bits K) := Record.four P.shifted (kernel P m b G) r x ()
  have h : (law P.all f) =
      (law P.all fun x ↦ p.moves fun z ↦ f (p.act z x)) := by
    rw [(law_avg _).swap p.moves]
    simp only [p.act_preserves _ f]
    exact (p.moves_avg.const _).symm
  rw [show (law P.all fun x ↦ Record.four P.shifted (kernel P m b G) r x ()) =
    law P.all f from rfl, h]
  apply (law_avg _).bound
  intro x
  have eq (z) : gates P G r (p.act z x) = gates P G r x := by
    simp only [gates, fixed P g p z x]
  simp only [f, four_eq, eq, p.moves.scale]
  cases gates P G r x
  · simpa [Leaf.bit] using (Rat.le_of_lt (Rat.inv_pos.mpr
      (Rat.pow_pos (n:=(w+31)/32) (show (0:Rat) < 2 by decide))))
  · simpa [Leaf.bit] using hp ok enough x

theorem gate_bound {j : List K} {G : Bits K → Bool} (g : Blind j G)
    (b : Bool) (r : P.Four) (period : ∀ x : K, x^(2^m) = x)
    (lo : 64*2^m ≤ w*w) (hi : w ≤ 2^m)
    (enough : sized P s r → P.Room w r (Parts.free P.all j)) :
    (law P.all fun x ↦ Record.four P.shifted (kernel P m b G) r x ()) ≤
      Leaf.bit (bad P s r) + ((2 : Rat)^((w+31)/32))⁻¹ := by
  cases h : bad P s r
  · have k := safe P r h
    simpa only [Leaf.bit, Bool.false_eq_true, ↓reduceIte, Rat.zero_add] using
      local_cap P g b r period lo hi k.1 (enough k.2)
  · have e : (0:Rat) ≤ ((2:Rat)^((w+31)/32))⁻¹ :=
      Rat.le_of_lt (Rat.inv_pos.mpr (Rat.pow_pos (by decide)))
    apply (law_avg _).bound
    intro x
    rw [four_eq]
    have z : P.product m r x ≤ 1 := P.prod_cap r x
    cases gates P G r x <;> simp [Leaf.bit] <;> grind

omit [Field K] [IsCharP K 2] in
theorem bit_second (A : Mass I) (v : IsAverage A) (u : I → Bool) :
    sq (A fun i ↦ sq (Leaf.bit (u i))) ≤ 1 := by
  have h : (A fun i ↦ sq (Leaf.bit (u i))) ≤ 1 :=
    v.bound (fun i ↦ by cases u i <;> simp [Leaf.bit,sq] <;> grind)
  have z := sq_mono (A.nonneg fun i ↦ sq_nonneg (Leaf.bit (u i))) h
  exact Rat.le_trans z (show sq 1 ≤ 1 by decide +kernel)

omit [Field K] [IsCharP K 2] in
theorem bounded_box (A : Mass I) (v : IsAverage A) (r : I → Bool) (f : I → I → Rat) :
    sq (sq (A.mixed A (fun i ↦ Leaf.bit (r i)) (fun i ↦ Leaf.bit (r i)) f)) ≤
      A.box A f := by
  have b := bit_second A v r
  have t := Mass.box_nonneg A A f
  apply Rat.le_trans (Mass.box_cauchy v A _ _ _)
  have h := Rat.mul_le_mul_of_nonneg_right b t
  have e := Rat.mul_le_mul_of_nonneg_right b
    (Rat.mul_nonneg (sq_nonneg (A fun i ↦ sq (Leaf.bit (r i)))) t)
  simp only [Rat.one_mul] at e h
  exact Rat.le_trans e h

/-- The red test is evaluated on the base point and separately on each half. -/
noncomputable def signed (m : Nat) (b : Bool) (A : Mass P.Dir)
    (R : Bits K → P.Dir → Bool) (G : Bits K → Bool) : Rat :=
  law P.all fun x ↦ A.mixed A (fun a ↦ Leaf.bit (R x a)) (fun a ↦ Leaf.bit (R x a))
    (Record.corner P.shifted (kernel P m b G) x ())

theorem signed_bound {y z : List K} (hy : y.Sublist P.y) (hz : z.Sublist P.z)
    (sy : w+8*s ≤ y.length) (sz : w ≤ z.length)
    (period : ∀ x : K, x^(2^m) = x) (lo : 64*2^m ≤ w*w) (hi : w ≤ 2^m)
    (hs : s ≤ P.u.length) (b : Bool) (R : Bits K → P.Dir → Bool)
    {G : Bits K → Bool} (g : Blind (y ++ z) G) :
    sq (sq (signed P m b (rows P s hs) R G)) ≤
      3 * (ways P.u.length s)⁻¹ + ((2:Rat)^((w+31)/32))⁻¹ := by
  let A := rows P s hs
  let D := Record.directions A A
  let T := kernel P m b G
  let u (x : Bits K) (a : P.Dir) := Leaf.bit (R x a)
  have v := rows_avg P hs
  have d : IsAverage D := (v.pair v).pair (v.pair v)
  refine Rat.le_trans ((law_avg P.all).fourth (fun x ↦
    A.mixed A (u x) (u x) (Record.corner P.shifted T x ()))) ?_
  calc
    _ ≤ (law P.all fun x ↦ A.box A (Record.corner P.shifted T x ())) :=
        (law P.all).mono _ _ fun x ↦ bounded_box A v (R x) _
    _ = (D fun r ↦ law P.all fun x ↦ Record.four P.shifted T r x ()) := by
      rw [← (law_avg P.all).swap D]
      exact (law P.all).congr (fun _ ↦ Mass.box_expand _ _ _)
    _ ≤ D (fun r ↦ Leaf.bit (bad P s r) + ((2:Rat)^((w+31)/32))⁻¹) :=
        D.mono _ _ (fun r ↦ gate_bound P g b r period lo hi (room P hy hz sy sz))
    _ ≤ _ := by
      rw [D.add,d.const]
      exact sum_mono (rare P hs) Rat.le_refl

end Branching.Program.Witness
