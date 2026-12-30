import SparseTableCost

/-!
# An exponential moment for the three sampled blocks
-/
open Lean.Grind
namespace Branching.Program.Quartic.SparseTable
open TraceBias TraceBias.Cube Finite Color Sample Three.Probe Branching.Program.Dyadic
open Branching.Program.Quartic.Probe
open scoped Classical

variable {K : Type} {ls : List (List K)} {v l n : Nat} {P : Parts K}

noncomputable def bill (ls : List (List K)) (i : Point K) :=
  degree i.1 ls + (degree i.2.1 ls + degree i.2.2 ls)

noncomputable def paid (ls : List (List K)) : List (Point K) → Nat
  | [] => 0
  | i::t => bill ls i + paid ls t

theorem joint {X Y : Type} (μ : Mass X) (ν : Mass Y) (f : X → Rat) (g : Y → Rat) :
    (μ.pair ν fun i ↦ f i.1 * g i.2) = μ f * ν g := by
  rw [Mass.pair_eval]
  simp only [Mass.scale,Mass.right]

theorem price_pair (H : Pool P) (ls : List (List K)) (v : Nat) :
    (trials H fun i ↦ growth v ^ bill ls i) =
    Mass.uniform P.u H.u (spend v ls) *
      (Mass.uniform P.y H.y (spend v ls) * Mass.uniform P.z H.z (spend v ls)) := by
  simp only [trials,bill,Semiring.pow_add]
  rw [← joint,← joint]
  rfl

theorem pay_three (H : Pool P)
    (hu : n ≤ P.u.length) (hy : n ≤ P.y.length) (hz : n ≤ P.z.length)
    (hb : visits P.u ls + visits P.y ls + visits P.z ls ≤ 3*l*n)
    (hv : 2 ≤ v) (hp : ls.length = 2^v) :
    (trials H fun i ↦ growth v ^ bill ls i) ≤ growth v ^ (18*l) := by
  rw [price_pair,show 18*l = 6*l+(6*l+6*l) by omega,
    Semiring.pow_add,Semiring.pow_add]
  have a := one_cost (ls:=ls) P.u H.u P.hu (Nat.le_trans (by omega) (Nat.mul_le_mul_left (3*l) hu)) hv hp
  have b := one_cost (ls:=ls) P.y H.y P.hy (Nat.le_trans (by omega) (Nat.mul_le_mul_left (3*l) hy)) hv hp
  have c := one_cost (ls:=ls) P.z H.z P.hz (Nat.le_trans (by omega) (Nat.mul_le_mul_left (3*l) hz)) hv hp
  have pos (xs : List K) (h : xs ≠ []) : 0 ≤ Mass.uniform xs h (spend v ls) :=
    (Mass.uniform xs h).nonneg (fun _ ↦ Rat.pow_nonneg (base_nn v))
  have nn := Rat.pow_nonneg (n:=6*l) (base_nn v)
  exact product_mono (pos _ _) (Rat.mul_nonneg nn nn) a (product_mono (pos _ _) nn b c)

end Branching.Program.Quartic.SparseTable
