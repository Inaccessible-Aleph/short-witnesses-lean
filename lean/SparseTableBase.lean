import QuarticProbeReadout

/-!
# An exponential weight for the number of recorded probes
-/
open Lean.Grind
namespace Branching.Program.Quartic.SparseTable
open TraceBias TraceBias.Cube Finite Color Sample Three.Probe Branching.Program.Dyadic
open Branching.Program.Quartic.Probe
open scoped Classical

variable {v p c : Nat}

/-- The power parameter v encodes a segment count of 2^v. -/
def coinage (v : Nat) := tiny (v+4)
def growth (v : Nat) := 1 + coinage v

theorem positive (v : Nat) : 1 ≤ growth v := by
  have := tiny_nn (v+4)
  unfold growth coinage
  grind

theorem base_nn (v : Nat) : 0 ≤ growth v := by have := positive v; grind

theorem cheap {v : Nat} (hv : 2 ≤ v) : growth v ^ (2^v) ≤ 2 := by
  have h := times_four (u:=v-2) (p:=coinage v)
    (by unfold coinage; apply tiny_anti; omega) (tiny_nn _)
  rw [show v-2+2=v by omega] at h
  refine Rat.le_trans (pow_mon _ (base_nn v) ?_) h
  have : 0 ≤ coinage v := tiny_nn _
  unfold growth
  grind

theorem extend_pow {x : Rat} (hx : 1 ≤ x) {i j : Nat} (h : i ≤ j) :
    x^i ≤ x^j := by
  induction h with
  | refl => exact Rat.le_refl
  | @step m h ih =>
    refine Rat.le_trans ih ?_
    rw [Rat.pow_succ]
    have a := Rat.pow_nonneg (n:=m) (show 0 ≤ x by grind)
    have hh := Rat.mul_le_mul_of_nonneg_left hx a
    rw [Rat.mul_one] at hh
    exact hh

theorem rise (v j : Nat) :
    1 + (j:Rat) * coinage v ≤ growth v ^ j := by
  cases j with
  | zero => simp [Rat.pow_zero] <;> grind
  | succ j =>
    have h := (slope j (show (0:Rat) ≤ 1 by decide) (positive v)).1
    rw [unity,unity] at h
    simp only [Rat.natCast_add]
    have e : growth v - 1 = coinage v := by unfold growth; grind
    rw [e] at h
    grind

theorem slow (hv : 2 ≤ v) (hc : c ≤ 2^v) :
    growth v ^ c ≤ 1 + 2*coinage v*(c:Rat) := by
  cases c with
  | zero => simp [Rat.pow_zero] <;> grind
  | succ c =>
    have h := (slope c (show (0:Rat) ≤ 1 by decide) (positive v)).2
    rw [unity] at h
    have a := Rat.le_trans (extend_pow (positive v) (show c ≤ 2^v by omega)) (cheap hv)
    have r : 0 ≤ coinage v := tiny_nn _
    have e : growth v - 1 = coinage v := by unfold growth; grind
    rw [e] at h
    have b := Rat.mul_le_mul_of_nonneg_left a
      (Rat.mul_nonneg (show (0:Rat) ≤ (c:Rat)+1 by grind) r)
    simp only [Rat.natCast_add]
    grind

theorem tail_step (v : Nat) : 2 ≤ growth v ^ (16*2^v) := by
  refine Rat.le_trans ?_ (rise v _)
  unfold coinage
  rw [show 16*2^v=2^(v+4) by rw [Nat.pow_add,Nat.mul_comm],← big_cast,two_one]
  decide +kernel

end Branching.Program.Quartic.SparseTable
