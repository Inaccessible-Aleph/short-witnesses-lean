import SparseTableTriple

/-!
# A uniform cutoff on the number of ones in the sample matrix
-/
open Lean.Grind
namespace Branching.Program.Quartic.SparseTable
open TraceBias TraceBias.Cube Finite Color Sample Three.Probe Branching.Program.Dyadic
open Branching.Program.Quartic.Probe
open scoped Classical

variable {K : Type} {P : Parts K} {ls : List (List K)} {n l v : Nat}

def limit (v l B : Nat) := (18*l+16)*(2^v*B)

noncomputable def tooMuch (l v B : Nat) (ls : List (List K)) (t : List (Point K)) : Rat :=
  if paid ls t ≤ limit v l B then 0 else 1

theorem pay_tail (l v B : Nat) (ls : List (List K)) (t : List (Point K)) :
    growth v ^ (18*l*(2^v*B)) * (big B * tooMuch l v B ls t) ≤ growth v ^ paid ls t := by
  unfold tooMuch
  split
  · rw [Rat.mul_zero,Rat.mul_zero]
    exact Rat.pow_nonneg (base_nn _)
  · rename_i h
    have p := pow_mon B (show (0:Rat) ≤ 2 by decide) (tail_step v)
    rw [pow_pow] at p
    rw [Rat.mul_one]
    refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_left p
      (Rat.pow_nonneg (base_nn v))) ?_
    rw [← Semiring.pow_add]
    apply extend_pow (positive v)
    have e : 18*l*(2^v*B)+16*2^v*B = limit v l B := by unfold limit; grind
    omega

theorem rare (H : Pool P)
    (hu : n ≤ P.u.length) (hy : n ≤ P.y.length) (hz : n ≤ P.z.length)
    (hb : visits P.u ls + visits P.y ls + visits P.z ls ≤ 3*l*n)
    (hv : 2 ≤ v) (hp : ls.length = 2^v) (B : Nat) :
    Three.draws (trials H) (2^v*B) (tooMuch l v B ls) ≤ tiny B := by
  let g := fun i ↦ growth v ^ bill ls i
  let f := fun t ↦ growth v ^ paid ls t
  let μ := Three.draws (trials H) (2^v*B)
  have mf : μ f ≤ growth v ^ (18*l*(2^v*B)) := by
    unfold μ
    rw [Three.draws_product _ _ f g (by
      intro i t
      simp only [f,g,paid,Semiring.pow_add])]
    have z : f [] = 1 := Rat.pow_zero _
    rw [z,Rat.mul_one,← pow_pow (growth v) (18*l)]
    apply pow_mon
    · exact (trials H).nonneg (fun _ ↦ Rat.pow_nonneg (base_nn v))
    exact pay_three H hu hy hz hb hv hp
  have b := Rat.le_trans (μ.mono _ _ (pay_tail l v B ls)) mf
  rw [Mass.scale,Mass.scale] at b
  apply le_tiny
  apply Rat.le_of_mul_le_mul_left _ (Rat.pow_pos (n:=18*l*(2^v*B))
    (show 0 < growth v by have := positive v; grind))
  rw [Rat.mul_one]
  exact b

end Branching.Program.Quartic.SparseTable
