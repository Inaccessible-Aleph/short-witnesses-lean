import SparseTablePrefix
import SparseTableCharge

/-!
# Adaptive sample lengths selected by the three uncolored read counts
-/
open Lean.Grind
namespace Branching.Program.Quartic.SparseTable
open TraceBias TraceBias.Cube Finite Color Sample Three.Probe Branching.Program.Dyadic
open Branching.Program.Quartic.Probe
open scoped Classical

variable {K Q : Type} {P : Parts K} {v n l : Nat}
  (D : Machine K Q) (ns : List Nat)

def rates (n : Nat) (a : Counts) : Counts :=
  (redExp n a.1,blueExp n a.2.1,blueExp n a.2.2)

noncomputable def policy (P : Parts K) (n : Nat) (x : Bits K) :=
  rates n (totals P (logs D x ns D.entry))

noncomputable def high (x : Bits K) (cs : List Bool) (P : Parts K) (a : Counts) :=
  (full P.u (loc D ns x cs false) a.1 &&
    full P.y (loc D ns x cs true) a.2.1) &&
    full P.z (loc D ns x cs true) a.2.2

def offset (a : Counts) : Counts :=
  (a.1+7,a.2.1+7,a.2.2+7)

noncomputable def publicTest (x : Bits K) (cs : List Bool) (B : Nat) (a : Counts)
    (t : List (Point K)) :=
  (before a.1 B (gap (loc D ns x cs false) Prod.fst) t &&
    before a.2.1 B (gap (loc D ns x cs true) (fun i ↦ i.2.1)) t) &&
    before a.2.2 B (gap (loc D ns x cs true) (fun i ↦ i.2.2)) t

noncomputable def select (P : Parts K) (n h B : Nat) (x : Bits K)
    (t : List (Point K)) (cs : List Bool) :=
  decide (energy (sheet D (sites t) ns D.entry x) ≤ h) &&
    publicTest D ns x cs B (policy D ns P n x) t

theorem same_test (t : List (Point K)) {x y : Bits K} (n h B : Nat)
    (cs : List Bool)
    (eq : token D (sites t) ns cs P x = token D (sites t) ns cs P y) :
    select D ns P n h B x t = select D ns P n h B y t := by
  have z := congrArg both eq
  rw [both_token,both_token] at z
  have e : sheet D (sites t) ns D.entry x = sheet D (sites t) ns D.entry y :=
    congrArg (fun j : Token Q ↦ j.1.2) eq
  funext c
  have u := same_before D ns t e c false Prod.fst (by intro i hi; simp [sites,List.mem_map_of_mem hi])
  have v := same_before D ns t e c true (fun i ↦ i.2.1) (by intro i hi; simp [sites,List.mem_map_of_mem hi])
  have w := same_before D ns t e c true (fun i ↦ i.2.2) (by intro i hi; simp [sites,List.mem_map_of_mem hi])
  simp only [select,publicTest,policy,z,e,u,v,w]

theorem three_errors (H : Pool P) (x : Bits K) (cs : List Bool) (B : Nat)
    (a : Counts) (hu : 2^(a.1+2) ≤ P.u.length) (hy : 2^(a.2.1+2) ≤ P.y.length)
    (hz : 2^(a.2.2+2) ≤ P.z.length)
    (au : a.1+5 ≤ v) (ay : a.2.1+5 ≤ v) (az : a.2.2+5 ≤ v) :
    (Three.draws (trials H) (2^v*B) fun t ↦
     loss (high D ns x cs P a) (publicTest D ns x cs B a t)
       (high D ns x cs P (offset a))) ≤ 3 * tiny B := by
  have k := sum_mono (sum_mono
      (prefix_loss H _ _ _ (prob_u H (loc D ns x cs false)) _ hu au B)
      (prefix_loss H _ _ _ (prob_y H (loc D ns x cs true)) _ hy ay B))
    (prefix_loss H _ _ _ (prob_z H (loc D ns x cs true)) _ hz az B)
  rw [← Mass.add,← Mass.add] at k
  rw [show 3*tiny B = tiny B+tiny B+tiny B by grind]
  exact Rat.le_trans ((Three.draws _ _).mono _ _ (fun _ ↦ three ..)) k

end Branching.Program.Quartic.SparseTable
