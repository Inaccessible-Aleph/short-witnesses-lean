import QuarticProbePiece

/-!
# Averaging records weighted by the public sample
-/
open Lean.Grind
namespace Branching.Program.Quartic.Probe
open TraceBias TraceBias.Cube Finite Color Sample Three.Probe Branching.Program.Dyadic
open scoped Classical
variable {K Q : Type} {P : Parts K} {m w S : Nat} {e : Rat}
  (D : Machine K Q) (s : List K) (ns : List Nat) (cs : List Bool)
  (L : Sizes P)
variable [Field K] [IsCharP K 2]

theorem weighted_bound (period : ∀ x : K, x^(2^m) = x) (lo : 64 * 2^m ≤ w*w) (hi : w ≤ 2^m)
    (he : 0 ≤ e) (budget : L.loss w ≤ sq (sq e))
    (qs : List Q) (hq : ∀ q, q ∈ qs) (size : qs.length ≤ 2^S)
    (f : Bits K → Rat) (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 2)
    (hf : ∀ x y, sheet D s ns D.entry x = sheet D s ns D.entry y → f x = f y) :
    let z := law P.all fun x ↦ f x *
      (if pass D ns L x cs then Polar.sign (answer D ns.sum x ^^ P.output m x) else 0)
    let r := big ((S+s.length)*ns.length)*(2*e);
    -r ≤ z ∧ z ≤ r := by
  let U := law P.all
  let g := sheet D s ns D.entry
  let ys := menu qs s.length ns.length
  let val := fun (x : Bits K) (y : List Q × Card) ↦
    representative f g y.2 * signed D s ns cs L m y.1 y.2 x
  have v := menu_bounds qs s.length ns.length size
  have hm : ∀ y ∈ ys, -(2*e) ≤ (U fun x ↦ val x y) ∧ (U fun x ↦ val x y) ≤ 2*e := by
    intro y _
    unfold val
    rw [U.scale]
    exact charge (rep_bounds f g hb _) he (signed_bound D s ns cs L _ _ period lo hi he budget)
  have h := Control.total ys _ (2*e) hm
  rw [← Mass.commute_count] at h
  have a (x : Bits K) : Mass.count ys (val x) =
      f x * (if pass D ns L x cs then Polar.sign (answer D ns.sum x ^^ P.output m x) else 0) := by
    rw [← Control.count_one ys (key D s ns cs x)
      (f x * (if pass D ns L x cs then Polar.sign (answer D ns.sum x ^^ P.output m x) else 0)) (key_mem D s ns cs x qs hq) v.1]
    apply Mass.congr
    rintro ⟨w,t⟩
    dsimp only [val,key]
    rw [signed_eq]
    split
    · rename_i hh
      have hh' := (Prod.mk.injEq ..).mp hh
      rw [hh'.2,rep_eq f g hf]
    · rw [Rat.mul_zero]
  have t := Rat.mul_le_mul_of_nonneg_right v.2
    (Rat.mul_nonneg (by decide : (0:Rat) ≤ 2) he)
  simp only [a] at h
  change Mass.size ys * (2*e) ≤ _ at t
  dsimp only
  unfold U at h
  grind

end Branching.Program.Quartic.Probe
