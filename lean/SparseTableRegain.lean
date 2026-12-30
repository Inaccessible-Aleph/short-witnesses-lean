import SparseTableColor
import SparseTableFailure

/-!
# Recover the quartic correlation using only sparse records
-/
open Lean.Grind
namespace Branching.Program.Quartic.SparseTable
open TraceBias TraceBias.Cube Finite Color Sample Three.Probe Branching.Program.Dyadic
open Branching.Program.Quartic.Probe
open scoped Classical

variable {K Q : Type} [Field K] [IsCharP K 2] {P : Parts K}
  {l k n M m : Nat} (D : Machine K Q) (ns : List Nat)

theorem recover (hy : P.y.length = n) (hz : P.z.length = n) (hu : 3*n ≤ P.u.length)
    (H : Window n l k 4 M) (hk : 96 ≤ k)
    (ht : 2*ns.sum + 3*k*n ≤ 6*l*n) (hp : ns.length = 2^(2*l))
    (hm : ∀ j ∈ ns, j ≤ M)
    (period : ∀ x : K, x^(2^m) = x) (lo : n ≤ 2^m) (hi : 2^m ≤ 16*n)
    (qs : List Q) (hq : ∀ q, q ∈ qs) (B : Nat) :
    let z := bias D P m ns.sum
    let r := Mass.size (pool qs (3*(2^(2*l)*B)) (2*l) (limit (2*l) l B) ns.sum)*
      (2*tiny (128*unitSize n l)) + 2*(4*tiny B);
    -r ≤ z ∧ z ≤ r := by
  have hn := H.pos
  have ne (a : List K) (h : n ≤ a.length) : a ≠ [] := by
    intro e
    rw [e,List.length_nil] at h
    omega
  let A : Pool P := ⟨ne _ (by omega),ne _ (by omega),ne _ (by omega)⟩
  obtain ⟨L,budget,ok⟩ := power_table P hy hz hu H hk ht
  have wd := field_width H.large H.base lo hi
  let μ := shade ns.length
  let h := limit (2*l) l B
  let G := select D ns P n h B
  let T := fun x ↦ Polar.sign (answer D ns.sum x ^^ P.output m x)
  apply regain (r:=Mass.size (pool qs (3*(2^(2*l)*B)) (2*l) h ns.sum)*
      (2*tiny (128*unitSize n l))) (m:=2^(2*l)*B) (e:=4*tiny B)
    (law_avg P.all) (shade_avg ns.length) (avg_trials A)
    (fun x cs ↦ high D ns x cs P (policy D ns P n x))
    (valid D ns L) G T (sign_bounds D ns (P:=P) m)
    (all_high D ns hy hz hu H ht hm) (failure D ns A hy hz hu H ht hp L ok B)
  intro t len cs
  let f := fun x ↦ wt μ (G x t) cs
  have eq : ∀ x y, token D (sites t) ns cs P x = token D (sites t) ns cs P y → f x = f y := by
    intro x y e
    have g : G x t = G y t := SparseTable.same_test D ns t n h B cs e
    unfold f
    rw [g]
  have off : ∀ x, ¬ energy (sheet D (sites t) ns D.entry x) ≤ h → f x = 0 := by
    intro x e
    have z : G x t cs = false := by simp [G,select,e]
    unfold f wt
    rw [z]
    simp [Leaf.bit]
  have u := charge_sheet D (sites t) ns cs L period wd.1 wd.2 (tiny_nn _) budget qs hq hp f
    (fun _ ↦ wt_range ..) eq off
  rw [sites_length,len] at u
  exact u

end Branching.Program.Quartic.SparseTable
