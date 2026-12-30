import SparseTableEntry

/-!
# Separate checks for the two counts on a proposed record
-/
open Lean.Grind
namespace Branching.Program.Quartic.SparseTable
open TraceBias TraceBias.Cube Finite Color Sample Three.Probe Branching.Program.Dyadic
open Branching.Program.Quartic.Probe
open scoped Classical

variable {K Q : Type} {P : Parts K} {m w : Nat} {e : Rat}
  (D : Machine K Q) (s : List K) (ns : List Nat) (cs : List Bool)
  (L : Sizes P)

noncomputable def goodU (a : Counts) (v : List K × Bool) :=
  (v.2 && decide (a = summary P v.1)) && decide (L.u ≤ (Parts.free P.u v.1).length)

noncomputable def goodV (a : Counts) (v : List K × Bool) :=
  (v.2 && decide (a = summary P v.1)) && decide (L.enough v.1)

variable [Field K] [IsCharP K 2]

noncomputable def piece (m : Nat) (j : Token Q) (x : Bits K) :=
  Polar.sign (D.report (j.1.1.getLastD D.entry)) *
    P.term m (replay D s false ns cs D.entry j.1.1 j.1.2) (goodU L j.2.1)
      (replay D s true ns cs D.entry j.1.1 j.1.2).logged (goodV L j.2.2) x

omit [IsCharP K 2] in
theorem value (m : Nat) (j : Token Q) (x : Bits K) :
    piece D s ns cs L m j x =
      if j = token D s ns cs P x then
        (if pass D ns L x cs then Polar.sign (answer D ns.sum x ^^ P.output m x) else 0)
      else 0 := by
  obtain ⟨⟨u,f⟩,r,b⟩ := j
  have a := replay_iff D s x ns cs D.entry u f
  simp only [piece,Parts.term,Tree.see_logged,token,Prod.mk.injEq]
  by_cases h : (u,f) = key D s ns cs x
  · have j := a.mpr ((Prod.mk.injEq ..).mp h)
    simp only [key, Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    simp only [goodU,goodV,j.1,j.2,replay_reads,Bool.true_and,pass,answer,
      loc,D.stops_last,plan_time,Parts.amplitude,Leaf.bit,Polar.sign_mul,
      Bool.and_eq_true,decide_eq_true_eq,true_and]
    split <;> split <;> split <;> grind
  · have j := mt a.mp (by simpa only [key,Prod.mk.injEq] using h)
    have e : ¬(u = (key D s ns cs x).1 ∧ f = (key D s ns cs x).2) := mt (Prod.mk.injEq ..).mpr h
    by_cases y : ((replay D s false ns cs D.entry u f).see x).2 = true
    · have t : ((replay D s true ns cs D.entry u f).see x).2 = false :=
        Bool.eq_false_iff.mpr (fun p ↦ j ⟨y,p⟩)
      simp [goodV,t,Leaf.bit,e]
    · simp [goodU,Bool.eq_false_iff.mpr y,Leaf.bit,e]

theorem piece_bound (j : Token Q)
    (period : ∀ x : K, x^(2^m) = x) (lo : 64 * 2^m ≤ w*w) (hi : w ≤ 2^m)
    (he : 0 ≤ e) (budget : L.loss w ≤ sq (sq e)) :
    -e ≤ law P.all (piece D s ns cs L m j) ∧
    law P.all (piece D s ns cs L m j) ≤ e := by
  let a := L.trials (replay D s false ns cs D.entry j.1.1 j.1.2)
    (replay D s true ns cs D.entry j.1.1 j.1.2)
    (goodU L j.2.1) (goodV L j.2.2)
    (fun _ h ↦ of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h).2)
    (fun _ h ↦ of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h).2) budget
  unfold piece
  rw [Mass.scale]
  exact Control.sign_interval _ (a.bound_term period lo hi he)

end Branching.Program.Quartic.SparseTable
