import QuarticProbeGate

/-!
# A common time cap is enough for all three block tails
-/
namespace Branching.Program.Quartic.Probe
open TraceBias TraceBias.Cube Finite Color Sample Three.Probe Branching.Program.Dyadic
open scoped Classical
variable {K Q : Type} {P : Parts K} {n k M T : Nat}

def biasRuns (c : Bool) (k : Nat) := if c then 3*k else k

theorem each_color (c : Bool) (k : Nat) : tiny (2*k) ≤ keep c ^ (biasRuns c k) := by
  rw [← power_tiny]
  cases c
  · exact pow_mon k (tiny_nn _) (by decide +kernel : tiny 2 ≤ keep false)
  · change tiny 2 ^ k ≤ keep true ^ (3*k)
    rw [← pow_pow]
    exact pow_mon k (tiny_nn _) (by decide +kernel : tiny 2 ≤ keep true ^ 3)

def reserve (c : Bool) (t : Nat) (nn : 0 < n) (big : (if c then n else 3*n) ≤ t)
    (ht : T ≤ 3*k*n) (cap : 2^(2*k+6)*4*M ≤ n) :
    Tail c t M T (threshold t (2*k)) (tiny 4) := by
  have h : n ≤ t := by split at big <;> omega
  refine tail c t T M (biasRuns c k) (2*k) 4 (by omega)
    (Nat.le_trans ht ?_) (each_color c k) (Nat.le_trans cap h)
  cases c
  · have a : 3*n ≤ t := big
    have b := Nat.mul_le_mul_right k a
    change 3*k*n ≤ t*k
    grind
  · rw [Nat.mul_comm]
    exact Nat.mul_le_mul_right (3*k) h

theorem full_loss (xs : List K) (c : Bool) (ls : List (List K)) (r : Nat) (b : List Bool) :
    Color.loss xs c ls (threshold xs.length r) b =
      1 - Leaf.bit (full xs (seen c ls b) r) := by
  simp only [Color.loss,Leaf.bit,full,decide_eq_true_eq]
  split <;> split <;> grind

theorem bitdef (a b c : Bool) :
    1 - Leaf.bit (a && b && c) ≤ (1-Leaf.bit a)+(1-Leaf.bit b)+(1-Leaf.bit c) := by
  cases a <;> cases b <;> cases c <;> decide +kernel

variable (D : Machine K Q) (ns : List Nat)

theorem many (nn : 0 < n) (hu : 3*n ≤ P.u.length) (hy : n ≤ P.y.length) (hz : n ≤ P.z.length)
    (ht : ns.sum ≤ 3*k*n) (cap : 2^(2*k+6)*4*M ≤ n) (hm : ∀ j ∈ ns, j ≤ M)
    (x : Bits K) :
    1/2 ≤ rate (shade ns.length) (fun cs ↦ check D ns x cs P (2*k)) := by
  let ls := logs D x ns D.entry
  have a : visits P.u ls + visits P.y ls + visits P.z ls ≤ ns.sum :=
    actual_counts D P x ns D.entry
  have bound := log_cap D x ns hm D.entry
  have z := sum_mono (sum_mono
    (concentration P.u false ls (reserve false _ nn hu ht cap) P.hu bound (by omega))
    (concentration P.y true ls (reserve true _ nn hy ht cap) P.hy bound (by omega)))
    (concentration P.z true ls (reserve true _ nn hz ht cap) P.hz bound (by omega))
  rw [← Mass.add,← Mass.add,show ls.length = ns.length from log_size ..] at z
  let f := fun cs ↦ Leaf.bit (check D ns x cs P (2*k))
  have b : 1 - shade ns.length f ≤ tiny 4 + tiny 4 + tiny 4 := by
    rw [← (shade_avg ns.length).const 1, ← Mass.sub]
    refine Rat.le_trans ((shade _).mono _ _ ?_) z
    intro cs
    simp only [full_loss]
    exact bitdef ..
  rw [show tiny 4 = 1/16 by decide +kernel] at b
  change 1/2 ≤ shade ns.length f
  grind

end Branching.Program.Quartic.Probe
