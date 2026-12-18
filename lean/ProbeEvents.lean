import ProbeSplit

/-!
# The probe of an unqueried position

The three blocks are probed at the same independently sampled grid addresses.
There is no independence assumption between the three events.
-/
namespace Branching.Program.Three.Probe
open TraceBias TraceBias.Cube Finite Color Tint Sample Branching.Program.Dyadic
open scoped Classical

variable {K Q F X : Type} {u : Nat}

theorem hits_agree (f g : X → Bool) (l : List X) (h : ∀ x ∈ l, f x = g x) :
    hits f l = hits g l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [hits,hits,h a (List.mem_cons_self ..),ih (fun x hx ↦ h _ (List.mem_cons_of_mem _ hx))]

noncomputable def freeSlot (D : Machine K Q) (ns : List Nat) (x : Bits K)
    (cs : List Tint) (j k : Tint) (f : X → K) (i : X) :=
  decide (f i ∉ ((real D x ns cs D.entry j).1 ++ (real D x ns cs D.entry k).1))

variable (A : Machine K Q) (ns : List Nat) (x : Bits K) (cs : List Tint)

theorem same_slot {s : List K} {y : Bits K} (h : sheet A s ns A.entry x = sheet A s ns A.entry y)
    (i j k : Tint) (hi : i ≠ shared) (hp : ∀ t, (pick j t = true ∨ pick k t = true) ↔ t ≠ i)
    (f : X → K) (z : X) (hz : f z ∈ s) :
    freeSlot A ns x cs j k f z = freeSlot A ns y cs j k f z := by
  apply decide_eq_decide.mpr
  apply not_congr
  rw [paired A i j k hi hp, paired A i j k hi hp]
  exact same_seen s h _ _ hz

variable (D : Deck F) (L : Layout K F) (B : Nat)

def addresses (l : List (F × F)) := l.map L.u ++ l.map L.v ++ l.map L.w

theorem addresses_length (l : List (F × F)) :
    (addresses L l).length = 3*l.length := by
  simp only [addresses,List.length_append,List.length_map]
  omega

noncomputable def gate (l : List (F × F)) (cs : List Tint) :=
  accept B (freeSlot A ns x cs b c L.u) l &&
  accept B (freeSlot A ns x cs c a L.v) l &&
  accept B (freeSlot A ns x cs a b L.w) l

theorem same_gate (l : List (F × F)) {y : Bits K}
    (h : sheet A (addresses L l) ns A.entry x = sheet A (addresses L l) ns A.entry y) :
    gate A ns x L B l = gate A ns y L B l := by
  funext r
  have f := hits_agree (freeSlot A ns x r b c L.u) (freeSlot A ns y r b c L.u) l
    (fun z hz ↦ same_slot A ns x r h a b c (by decide) (by intro t; cases t <;> decide)
      _ z (by simp [addresses,List.mem_map_of_mem hz]))
  have g := hits_agree (freeSlot A ns x r c a L.v) (freeSlot A ns y r c a L.v) l
    (fun z hz ↦ same_slot A ns x r h b c a (by decide) (by intro t; cases t <;> decide)
      _ z (by simp [addresses,List.mem_map_of_mem hz]))
  have j := hits_agree (freeSlot A ns x r a b L.w) (freeSlot A ns y r a b L.w) l
    (fun z hz ↦ same_slot A ns x r h c a b (by decide) (by intro t; cases t <;> decide)
      _ z (by simp [addresses,List.mem_map_of_mem hz]))
  simp only [gate, accept, f, g, j]

theorem probability (j k : Tint) (f : F × F → K) (t : Nat) :
    (D.arm f t).prob (real A x ns cs A.entry j) (real A x ns cs A.entry k) =
      (rate D.cell (freeSlot A ns x cs j k f))^t := by
  let ys := (real A x ns cs A.entry j).1 ++ (real A x ns cs A.entry k).1
  unfold Deck.arm Deck.cell
  rw [motion_prob]
  have h : Mass.count D.grid (fun i ↦ Leaf.bit (decide (f i ∉ ys))) =
      ((Parts.free (D.grid.map f) ys).length : Rat) := by
    rw [← avoid_count,count_map]
  unfold rate freeSlot
  rw [Mass.uniform_eval,size_cast]
  rw [show (Mass.count D.grid (fun i ↦ Leaf.bit (decide (f i ∉ ys)))) = _ from h]

theorem error_arm (j k : Tint) (f : F × F → K) (t : Nat) :
    (draws D.cell (length u B) fun l ↦
      loss ((D.arm f 1).pass (tiny u) (real A x ns cs A.entry j) (real A x ns cs A.entry k))
        (accept B (freeSlot A ns x cs j k f) l)
        ((D.arm f t).pass (tiny ((u+6)*t)) (real A x ns cs A.entry j)
          (real A x ns cs A.entry k))) ≤ tiny B := by
  apply one_loss D.cell_avg
  · simp only [Move.pass,probability,decide_eq_true_eq,Rat.pow_succ,Rat.pow_zero,Rat.one_mul]
    exact fun z ↦ z
  · simp only [Move.pass,probability,decide_eq_false_iff_not]
    intro bad
    apply Classical.byContradiction
    intro contra
    rw [← power_tiny] at bad
    exact bad (pow_mon t (tiny_nn _) (by grind))

noncomputable def passes (u t : Nat) :=
  valid A (D.arm L.u t) (D.arm L.v t) (D.arm L.w t) (tiny (u*t)) x ns A.entry

theorem error_test (t : Nat) :
    (draws D.cell (length u B) fun l ↦
      loss (passes A ns x D L u 1 cs) (gate A ns x L B l cs)
        (passes A ns x D L (u+6) t cs)) ≤ 3 * tiny B := by
  have r := sum_mono (sum_mono (error_arm (u:=u) A ns x cs D B b c L.u t)
    (error_arm (u:=u) A ns x cs D B c a L.v t)) (error_arm (u:=u) A ns x cs D B a b L.w t)
  rw [← Mass.add,← Mass.add] at r
  have h := real_true A x ns cs A.entry a (by decide)
  have i := real_true A x ns cs A.entry b (by decide)
  have j := real_true A x ns cs A.entry c (by decide)
  simp only [passes,valid,tests,h,i,j,Bool.true_and,Nat.mul_one,gate]
  rw [show 3*tiny B = tiny B+tiny B+tiny B by grind]
  exact Rat.le_trans ((draws _ _).mono _ _ (fun _ ↦ three ..)) r

end Branching.Program.Three.Probe
