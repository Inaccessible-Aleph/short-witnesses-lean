import SparseTableTail
import SparseTableTally

/-!
# The full sheet and the independent address costs agree
-/
open Lean.Grind
namespace Branching.Program.Quartic.SparseTable
open TraceBias TraceBias.Cube Finite Color Sample Three.Probe Branching.Program.Dyadic
open Branching.Program.Quartic.Probe
open scoped Classical

variable {K : Type} {P : Parts K} {n l v : Nat}

theorem measured (t : List (Point K)) (ls : List (List K)) :
    energy (profile (sites t) ls) = paid ls t := by
  induction t with
  | nil =>
    simp only [paid,sites,List.map_nil,List.append_nil]
    induction ls with
    | nil => rfl
    | cons a ls ih =>
      simp only [energy,profile,note,List.map_cons,List.map_nil,total] at *
      omega
  | cons i t ih =>
    simp only [sites,List.map_cons,join_profile,row_cost,paid,bill] at *
    omega

noncomputable def heavy (s : List K) (ls : List (List K)) (h : Nat) : Rat :=
  if energy (profile s ls) ≤ h then 0 else 1

theorem discard {ls : List (List K)} (H : Pool P)
    (hu : n ≤ P.u.length) (hy : n ≤ P.y.length) (hz : n ≤ P.z.length)
    (hb : visits P.u ls + visits P.y ls + visits P.z ls ≤ 3*l*n)
    (hv : 2 ≤ v) (hp : ls.length = 2^v) (B : Nat) :
    (Three.draws (trials H) (2^v*B) fun t ↦ heavy (sites t) ls (limit v l B)) ≤ tiny B := by
  simp only [heavy,measured]
  exact rare H hu hy hz hb hv hp B

end Branching.Program.Quartic.SparseTable
