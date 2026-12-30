import SparseTablePiece

/-!
# Charge only the sparse profiles for a fixed coloring
-/
open Lean.Grind
namespace Branching.Program.Quartic.SparseTable
open TraceBias TraceBias.Cube Finite Color Sample Three.Probe Branching.Program.Dyadic
open Branching.Program.Quartic.Probe
open scoped Classical

variable {K Q : Type} {P : Parts K} {m w v h : Nat} {e : Rat}
  (D : Machine K Q) (s : List K) (ns : List Nat) (cs : List Bool)
  (L : Counts → Sizes P)
noncomputable def valid (x : Bits K) (cs : List Bool) :=
  pass D ns (L (totals P (logs D x ns D.entry))) x cs

variable [Field K] [IsCharP K 2]

theorem charge_sheet (period : ∀ x : K, x^(2^m) = x)
    (lo : 64 * 2^m ≤ w*w) (hi : w ≤ 2^m)
    (he : 0 ≤ e) (budget : ∀ a, (L a).loss w ≤ sq (sq e))
    (qs : List Q) (hq : ∀ q, q ∈ qs) (hp : ns.length = 2^v)
    (f : Bits K → Rat) (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 2)
    (hf : ∀ x y, token D s ns cs P x = token D s ns cs P y → f x = f y)
    (off : ∀ x, ¬ energy (sheet D s ns D.entry x) ≤ h → f x = 0) :
    let z := law P.all fun x ↦ f x *
      (if valid D ns L x cs then Polar.sign (answer D ns.sum x ^^ P.output m x) else 0)
    let r := Mass.size (pool qs s.length v h ns.sum)*(2*e);
    -r ≤ z ∧ z ≤ r := by
  let U := law P.all
  let g := token D s ns cs P
  let ys := pool qs s.length v h ns.sum
  let val := fun (x : Bits K) (j : Token Q) ↦
    representative f g j * piece D s ns cs (L (both j)) m j x
  have nd : ys.Nodup := (unique_data _).1
  have hm : ∀ y ∈ ys, -(2*e) ≤ (U fun x ↦ val x y) ∧ (U fun x ↦ val x y) ≤ 2*e := by
    intro y _
    unfold val
    rw [U.scale]
    exact charge (rep_bounds f g hb _) he (piece_bound D s ns cs _ _ period lo hi he (budget _))
  have a (x : Bits K) : Mass.count ys (val x) =
      f x * (if valid D ns L x cs then Polar.sign (answer D ns.sum x ^^ P.output m x) else 0) := by
    let z := f x * (if valid D ns L x cs then Polar.sign (answer D ns.sum x ^^ P.output m x) else 0)
    have eq : Mass.count ys (fun j ↦ if j = g x then z else 0) = z := by
      by_cases good : energy (sheet D s ns D.entry x) ≤ h
      · exact Control.count_one ys (g x) z (token_mem D s ns cs x qs hq hp good) nd
      · have zz : z = 0 := by unfold z; rw [off x good,Rat.zero_mul]
        rw [zz]
        exact Control.count_zero _ _ (fun _ _ ↦ by simp)
    refine Eq.trans (b:=Mass.count ys (fun j ↦ if j = g x then z else 0)) ?_ eq
    apply Mass.congr
    intro j
    unfold val
    rw [value]
    by_cases y : j = g x
    · subst j
      rw [ite_eq_left rfl,rep_eq f g hf]
      unfold g
      rw [ite_eq_left rfl,both_token]
      rfl
    · rw [ite_eq_right y,ite_eq_right y,Rat.mul_zero]
  have k := Control.total ys _ (2*e) hm
  rw [← Mass.commute_count] at k
  simp only [a] at k
  exact k

end Branching.Program.Quartic.SparseTable
