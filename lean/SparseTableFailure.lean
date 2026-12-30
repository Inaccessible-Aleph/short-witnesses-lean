import SparseTableBudget

/-!
# The cost cutoff adds a single further error term
-/
open Lean.Grind
namespace Branching.Program.Quartic.SparseTable
open TraceBias TraceBias.Cube Finite Color Sample Three.Probe Branching.Program.Dyadic
open Branching.Program.Quartic.Probe
open scoped Classical

variable {K Q : Type} {P : Parts K} {l k n M : Nat}
  (D : Machine K Q) (ns : List Nat)

theorem fits_pass (x : Bits K) (cs : List Bool) (r : Counts) (L : Sizes P) (f : fits L r) :
    high D ns x cs P (offset r) = pass D ns L x cs := by
  apply Bool.eq_iff_iff.mpr
  simp only [high,pass,loc,full,offset,Sizes.enough,f.1,f.2.1,f.2.2,
    Bool.and_eq_true,decide_eq_true_eq]
  grind

theorem cut_add (r s t : Bool) (i j : Nat) :
    Three.Probe.loss r (decide (i ≤ j) && s) t ≤
      Three.Probe.loss r s t + (if i ≤ j then 0 else 1) := by
  cases r <;> cases s <;> cases t <;> by_cases h : i ≤ j <;>
    simp [Three.Probe.loss,h] <;> grind

theorem failure (A : Pool P) (hy : P.y.length = n) (hz : P.z.length = n)
    (hu : 3*n ≤ P.u.length) (H : Window n l k 4 M)
    (ht : 2*ns.sum + 3*k*n ≤ 6*l*n) (hp : ns.length = 2^(2*l))
    (L : Counts → Sizes P) (ok : ∀ a, allowed ns.sum a → fits (L a) (rates n a))
    (B : Nat) (x : Bits K) (cs : List Bool) :
    (Three.draws (trials A) (2^(2*l)*B) fun t ↦
      Three.Probe.loss (high D ns x cs P (policy D ns P n x))
        (select D ns P n (limit (2*l) l B) B x t cs) (valid D ns L x cs)) ≤ 4*tiny B := by
  let ls := logs D x ns D.entry
  let r := policy D ns P n x
  have a : allowed ns.sum (totals P ls) := actual_counts D P x ns D.entry
  have hr : indices l k r := legal H.pos a ht
  unfold indices at hr
  have b := H.slack
  have z := three_errors D ns A x cs B r
    (Nat.le_trans (H.high_enough (by omega)) (show n ≤ P.u.length by omega))
    (Nat.le_trans (H.high_enough (by omega)) (Nat.le_of_eq hy.symm))
    (Nat.le_trans (H.high_enough (by omega)) (Nat.le_of_eq hz.symm))
    (by omega : r.1+5 ≤ 2*l) (by omega) (by omega)
  have ts : ns.sum ≤ 3*l*n := by grind
  have h := discard A (show n ≤ P.u.length by omega) (Nat.le_of_eq hy.symm) (Nat.le_of_eq hz.symm)
    (Nat.le_trans (actual_counts D P x ns D.entry) ts)
    (by have := H.large; omega : 2 ≤ 2*l) ((log_size ..).trans hp) B
  have data := sum_mono z h
  rw [← Mass.add,show 3*tiny B+tiny B = 4*tiny B by grind] at data
  have f : high D ns x cs P (offset r) = valid D ns L x cs := fits_pass D ns x cs r _ (ok _ a)
  rw [← f]
  exact Rat.le_trans ((Three.draws _ _).mono _ _ (fun _ ↦ cut_add ..)) data

end Branching.Program.Quartic.SparseTable
