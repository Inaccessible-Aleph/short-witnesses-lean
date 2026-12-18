import ProbeEvents
import ProbeWeight
import ProbeMean

/-!
# A coloring schedule whose length is independent of the required error
-/
namespace Branching.Program.Three.Probe
open Branching.Program.Dyadic Color TraceBias TraceBias.Cube
open scoped Classical

variable {K Q F : Type} {k t B S M : Nat} {e : Rat} {U : Mass (Bits K)} {χ : Bits K → Rat}
  (D : Deck F) (L : Layout K F) (A : Machine K Q) (ns : List Nat)

theorem enough (hn : 2^(2*k+2) ≤ D.grid.length)
    (cap : ∀ j ∈ ns, j ≤ M)
    (tail : Tail false D.grid.length M ns.sum (threshold D.grid.length (2*k)) (tiny 4))
    (x : Bits K) : 1/2 ≤ rate (colorings ns.length) (passes A ns x D L (2*k+3) 1) := by
  let μ := colorings ns.length
  let H := passes A ns x D L (2*k+3) 1
  let V := invalid A (D.arm L.u 1) (D.arm L.v 1) (D.arm L.w 1)
    (cutoff k 1) x ns A.entry
  have a : μ V ≤ 3 * tiny 4 :=
    invalid_bound A (grid_safe D L.u L.iu _ _ hn) (grid_safe D L.v L.iv _ _ hn)
      (grid_safe D L.w L.iw _ _ hn) x ns A.entry cap (List.length_map ..)
      (List.length_map ..) (List.length_map ..) tail
  have ok : μ V + rate μ H = 1 := by
    rw [rate,← μ.add, ← (colorings_avg ns.length).const 1]
    apply μ.congr
    intro cs
    unfold V invalid H passes cutoff
    split <;> simp_all only [Leaf.bit,↓reduceIte] <;> grind
  rw [show tiny 4 = 1/16 by decide +kernel] at a
  change 1/2 ≤ rate μ H
  grind

theorem boost (hn : 2^(2*k+2) ≤ D.grid.length)
    (cap : ∀ j ∈ ns, j ≤ M)
    (tail : Tail false D.grid.length M ns.sum (threshold D.grid.length (2*k)) (tiny 4))
    (bias : Bias U (D.arm L.u t) (D.arm L.v t) (D.arm L.w t)
      (tiny ((2*k+3+6)*t)) e χ)
    (qs : List Q) (hq : ∀ q, q ∈ qs) (size : qs.length ≤ 2^S) (B : Nat) :
    let z := U (target A χ ns)
    let r := big ((S+3*length (2*k+3) B)*ns.length)*(2*e) + 2*(3*tiny B);
    -r ≤ z ∧ z ≤ r := by
  let H := fun x ↦ passes A ns x D L (2*k+3) 1
  let V := fun x ↦ passes A ns x D L (2*k+3+6) t
  let G := fun x ↦ gate A ns x L B
  let μ := colorings ns.length
  have ts : ∀ x, -1 ≤ target A χ ns x ∧ target A χ ns x ≤ 1 :=
    fun x ↦ Control.sign_interval _ (bias.sign x)
  apply regain (r:=big ((S+3*length (2*k+3) B)*ns.length)*(2*e))
    (m:=length (2*k+3) B) (e:=3*tiny B) bias.avg (colorings_avg ns.length)
      D.cell_avg H V G (target A χ ns) ts (enough D L A ns hn cap tail)
      (fun x cs ↦ error_test A ns x cs D L B t)
  intro l hl cs
  let f := fun x ↦ wt μ (G x l) cs
  have s : ∀ x y, sheet A (addresses L l) ns A.entry x = sheet A (addresses L l) ns A.entry y →
      f x = f y := by
    intro x y eq
    unfold f G
    rw [same_gate A ns x L B l eq]
  have w := weighted A (addresses L l) ns cs bias qs hq size f (fun _ ↦ wt_range ..) s
  rw [addresses_length,hl] at w
  exact w

end Branching.Program.Three.Probe
