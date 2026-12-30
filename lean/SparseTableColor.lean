import SparseTableBudget

/-!
# A majority of all colorings meet the three adaptive high thresholds
-/
open Lean.Grind
namespace Branching.Program.Quartic.SparseTable
open TraceBias TraceBias.Cube Finite Color Sample Three.Probe Branching.Program.Dyadic
open Branching.Program.Quartic.Probe
open scoped Classical

variable {K Q : Type} {P : Parts K} {l k n T M : Nat}
  (D : Machine K Q) (ns : List Nat)

theorem all_high (hy : P.y.length = n) (hz : P.z.length = n) (hu : 3*n ≤ P.u.length)
    (H : Window n l k 4 M) (ht : 2*ns.sum + 3*k*n ≤ 6*l*n)
    (hm : ∀ j ∈ ns, j ≤ M) (x : Bits K) :
    1/2 ≤ rate (shade ns.length) (fun cs ↦ high D ns x cs P (policy D ns P n x)) := by
  let ls := logs D x ns D.entry
  have a : visits P.u ls + visits P.y ls + visits P.z ls ≤ ns.sum := actual_counts D P x ns D.entry
  let A := visits P.u ls
  let B := visits P.y ls
  let C := visits P.z ls
  have r := aggregate (a:=A) (b:=B) (z:=C) (l:=l) (k:=k) H.pos
    (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 a) _) ht)
  have u := Classical.choice (H.red (a:=A) hu (by omega))
  have y : Tail true P.y.length M B (threshold P.y.length (blueExp n B)) (tiny 4) := by
    rw [hy]; exact Classical.choice (H.blue (by omega))
  have w : Tail true P.z.length M C (threshold P.z.length (blueExp n C)) (tiny 4) := by
    rw [hz]; exact Classical.choice (H.blue (by omega))
  have bound := log_cap D x ns hm D.entry
  have z := sum_mono (sum_mono
    (concentration P.u false ls u P.hu bound (Nat.le_refl _))
    (concentration P.y true ls y P.hy bound (Nat.le_refl _)))
    (concentration P.z true ls w P.hz bound (Nat.le_refl _))
  rw [← Mass.add,← Mass.add,show ls.length = ns.length from log_size ..] at z
  let f := fun cs ↦ Leaf.bit (high D ns x cs P (policy D ns P n x))
  have b : 1 - shade ns.length f ≤ tiny 4 + tiny 4 + tiny 4 := by
    rw [← (shade_avg ns.length).const 1, ← Mass.sub]
    refine Rat.le_trans ((shade _).mono _ _ ?_) z
    intro cs
    simp only [full_loss]
    exact bitdef ..
  rw [show tiny 4 = 1/16 by decide +kernel] at b
  change 1/2 ≤ shade ns.length f
  grind

theorem power_table (P : Parts K) (hy : P.y.length = n) (hz : P.z.length = n)
    (hr : 3*n ≤ P.u.length) (H : Window n l k 4 M) (hk : 96 ≤ k)
    (time : 2*T + 3*k*n ≤ 6*l*n) :
    ∃ L : Counts → Sizes P,
      (∀ a, (L a).loss (width n l) ≤ sq (sq (tiny (128*unitSize n l)))) ∧
      (∀ a, allowed T a → fits (L a) (rates n a)) := by
  let r (a : Counts) := if allowed T a then a else (0,0,0)
  have h (a : Counts) : allowed T (r a) := by
    unfold r
    split
    · assumption
    · exact Nat.zero_le _
  have z (a : Counts) := discounted P hy hz hr H hk time (r a) (h a)
  refine ⟨fun a ↦ (z a).choose,fun a ↦ (z a).choose_spec.2,?_⟩
  intro a ha
  have hh (d d' : Counts) (L : Sizes P) (e : d = d') (u : fits L (rates n d)) :
      fits L (rates n d') := by rw [←e]; exact u
  exact hh (r a) a (z a).choose (ite_eq_left ha) (z a).choose_spec.1

end Branching.Program.Quartic.SparseTable
