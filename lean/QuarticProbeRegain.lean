import QuarticProbeShade
import ProbeMean

/-!
# Recover the original quartic correlation with additive precision cost
-/
open Lean.Grind
namespace Branching.Program.Quartic.Probe
open TraceBias TraceBias.Cube Finite Color Sample Three.Probe Branching.Program.Dyadic
open scoped Classical
variable {K Q : Type} [Field K] [IsCharP K 2] {P : Parts K}
  {n k M m w S : Nat} {e : Rat} (D : Machine K Q) (ns : List Nat)
  (L : Sizes P)

theorem restore (hn : 2^(2*k+2) ≤ n) (hu : 3*n ≤ P.u.length)
    (hy : n ≤ P.y.length) (hz : n ≤ P.z.length)
    (ht : ns.sum ≤ 3*k*n) (cap : 2^(2*k+6)*4*M ≤ n) (hm : ∀ j ∈ ns, j ≤ M)
    (lu : L.u = threshold P.u.length (2*k+7))
    (ly : L.y = threshold P.y.length (2*k+7))
    (lz : L.z = threshold P.z.length (2*k+7))
    (period : ∀ x : K, x^(2^m) = x) (lo : 64 * 2^m ≤ w*w) (hi : w ≤ 2^m)
    (he : 0 ≤ e) (budget : L.loss w ≤ sq (sq e))
    (qs : List Q) (hq : ∀ q, q ∈ qs) (size : qs.length ≤ 2^S) (B : Nat) :
    let z := bias D P m ns.sum
    let r := big ((S+3*length (2*k+3) B)*ns.length)*(2*e) + 2*(3*tiny B);
    -r ≤ z ∧ z ≤ r := by
  have nn := Nat.lt_of_lt_of_le (p2 _) hn
  have ne (l : List K) (a : n ≤ l.length) : l ≠ [] := by
    intro h
    rw [h,List.length_nil] at a
    omega
  let H : Pool P := ⟨ne _ (by omega),ne _ hy,ne _ hz⟩
  let μ := shade ns.length
  let G := fun x l cs ↦ test D ns x cs B l
  let T := fun x ↦ Polar.sign (answer D ns.sum x ^^ P.output m x)
  apply regain (r:=big ((S+3*length (2*k+3) B)*ns.length)*(2*e))
    (m:=length (2*k+3) B) (e:=3*tiny B)
    (law_avg P.all) (shade_avg ns.length) (avg_trials H)
    (fun x cs ↦ check D ns x cs P (2*k)) (pass D ns L) G T (sign_bounds D ns (P:=P) m)
    (many D ns nn hu hy hz ht cap hm)
  · intro x cs
    rw [← eq_pass D ns x cs L _ lu ly lz]
    exact error D ns x cs H B (Nat.le_trans hn (by omega)) (Nat.le_trans hn hy) (Nat.le_trans hn hz)
  intro l hl cs
  let f := fun x ↦ wt μ (G x l) cs
  have h : ∀ x y, sheet D (sites l) ns D.entry x = sheet D (sites l) ns D.entry y →
      f x = f y := by
    intro x y a
    have g : G x l = G y l := funext fun i ↦ same_test D ns x i l a B
    unfold f
    rw [g]
  have a := weighted_bound D (sites l) ns cs L period lo hi he budget qs hq size f
    (fun _ ↦ wt_range ..) h
  rw [sites_length,hl] at a
  exact a

end Branching.Program.Quartic.Probe
