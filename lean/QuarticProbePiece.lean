import QuarticProbeRecord

/-!
# Bounding one signed record for the three-block quartic
-/
open Lean.Grind
namespace Branching.Program.Quartic.Probe
open TraceBias TraceBias.Cube Finite Color Sample Three.Probe Branching.Program.Dyadic
open scoped Classical
variable {K Q : Type} {P : Parts K} {m w : Nat} {e : Rat}
  (D : Machine K Q) (s : List K) (ns : List Nat) (cs : List Bool)

noncomputable abbrev key (x : Bits K) :=
  (D.stops x (plan ns cs) D.entry, sheet D s ns D.entry x)

theorem key_mem (x : Bits K) (qs : List Q) (hq : ∀ q, q ∈ qs) :
    key D s ns cs x ∈ menu qs s.length ns.length := by
  apply (unique_mem ..).mpr
  apply (mem_cross ..).mpr
  have h := words_mem qs hq (D.stops x (plan ns cs) D.entry)
  rw [D.stops_length,plan_length] at h
  exact ⟨h, sheet_mem ..⟩

variable (L : Sizes P)

noncomputable def Uok (v : List K × Bool) :=
  v.2 && decide (L.u ≤ (Parts.free P.u v.1).length)

noncomputable def Vok (v : List K × Bool) :=
  v.2 && decide (L.enough v.1)

noncomputable def pass (x : Bits K) (cs : List Bool) :=
  decide (L.u ≤ (Parts.free P.u (seen false (logs D x ns D.entry) cs)).length) &&
  decide (L.enough (seen true (logs D x ns D.entry) cs))

variable [Field K] [IsCharP K 2]

noncomputable def part (m : Nat) (u : List Q) (f : Card) :=
  P.term m (replay D s false ns cs D.entry u f) (Uok L)
    (replay D s true ns cs D.entry u f).logged (Vok L)

noncomputable def signed (m : Nat) (u : List Q) (f : Card) (x : Bits K) :=
  Polar.sign (D.report (u.getLastD D.entry)) * part D s ns cs L m u f x

omit [IsCharP K 2] in
theorem signed_eq (m : Nat) (u : List Q) (f : Card) (x : Bits K) :
    signed D s ns cs L m u f x =
      if (u,f) = key D s ns cs x then
        (if pass D ns L x cs then Polar.sign (answer D ns.sum x ^^ P.output m x) else 0)
      else 0 := by
  have a := replay_iff D s x ns cs D.entry u f
  unfold signed part Parts.term
  rw [Tree.see_logged]
  by_cases h : (u,f) = key D s ns cs x
  · rw [ite_eq_left h]
    have j := a.mpr ((Prod.mk.injEq ..).mp h)
    simp only [key, Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    simp only [Uok,Vok,j.1,j.2,replay_reads,Bool.true_and,pass,answer,
      D.stops_last,plan_time,Parts.amplitude,Leaf.bit,Polar.sign_mul]
    split <;> split <;> split <;> grind
  · rw [ite_eq_right h]
    have j := mt a.mp (by simpa only [key,Prod.mk.injEq] using h)
    by_cases r : ((replay D s false ns cs D.entry u f).see x).2 = true
    · have t : ((replay D s true ns cs D.entry u f).see x).2 = false :=
        Bool.eq_false_iff.mpr (fun p ↦ j ⟨r,p⟩)
      simp [Vok,t,Leaf.bit]
    · simp [Uok, Bool.eq_false_iff.mpr r,Leaf.bit]

omit [IsCharP K 2] in
theorem sign_bounds (m : Nat) (x : Bits K) :
    -1 ≤ Polar.sign (answer D ns.sum x ^^ P.output m x) ∧
    Polar.sign (answer D ns.sum x ^^ P.output m x) ≤ 1 := by
  cases answer D ns.sum x ^^ P.output m x <;> decide

theorem signed_bound (u : List Q) (f : Card)
    (period : ∀ x : K, x^(2^m) = x) (lo : 64 * 2^m ≤ w*w) (hi : w ≤ 2^m)
    (he : 0 ≤ e) (budget : L.loss w ≤ sq (sq e)) :
    -e ≤ law P.all (signed D s ns cs L m u f) ∧
    law P.all (signed D s ns cs L m u f) ≤ e := by
  let a := L.trials (replay D s false ns cs D.entry u f)
    (replay D s true ns cs D.entry u f) (Uok L) (Vok L)
    (fun _ h ↦ of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h).2)
    (fun _ h ↦ of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h).2) budget
  unfold signed
  rw [Mass.scale]
  exact Control.sign_interval _ (a.bound_term period lo hi he)

end Branching.Program.Quartic.Probe
