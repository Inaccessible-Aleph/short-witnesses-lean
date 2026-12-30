import SparseTableZip

/-!
# Each block can use its own prefix of the common sample
-/
open Lean.Grind
namespace Branching.Program.Quartic.SparseTable
open TraceBias TraceBias.Cube Finite Color Sample Three.Probe Branching.Program.Dyadic
open Branching.Program.Quartic.Probe
open scoped Classical

variable {X K Q : Type} {P : Parts K} {s t v : Nat}

theorem front {μ : Mass X} (av : IsAverage μ) (h : s ≤ t) (f : List X → Rat) :
    (Three.draws μ t fun l ↦ f (l.take s)) = Three.draws μ s f := by
  induction s generalizing t f with
  | zero =>
    simp only [List.take_zero]
    exact (Three.draws_avg av _).const _
  | succ s ih =>
    cases t with
    | zero => omega
    | succ t =>
      rw [Three.draws_step,Three.draws_step]
      apply μ.congr
      intro i
      simp only [List.take_succ_cons]
      exact ih (show s ≤ t by omega) (fun u ↦ f (i::u))

def before (r B : Nat) (f : X → Bool) (t : List X) :=
  accept B f (t.take (length (r+3) B))

theorem prefix_loss (H : Pool P) (xs a : List K) (f : Point K → K)
    (eq : rate (trials H) (gap a f) = Probe.prob xs a)
    (r : Nat) (hn : 2^(r+2) ≤ xs.length) (hv : r+5 ≤ v) (B : Nat) :
    (Three.draws (trials H) (2^v*B) fun l ↦
      loss (full xs a r) (before r B (gap a f) l) (full xs a (r+7))) ≤ tiny B := by
  have p : length (r+3) B ≤ 2^v*B := Nat.mul_le_mul_right B (p2_le hv)
  have k := front (avg_trials H) p (fun l ↦
    loss (full xs a r) (accept B (gap a f) l) (full xs a (r+7)))
  unfold before
  rw [k]
  exact one_arm H xs a f eq hn B

theorem same_before (D : Machine K Q) (ns : List Nat) (t : List (Point K))
    {x y : Bits K} (h : sheet D (sites t) ns D.entry x = sheet D (sites t) ns D.entry y)
    (cs : List Bool) (c : Bool) (f : Point K → K) (hf : ∀ i ∈ t, f i ∈ sites t)
    (r B : Nat) :
    before r B (gap (loc D ns x cs c) f) t =
      before r B (gap (loc D ns y cs c) f) t := by
  unfold before accept
  have z : hits (gap (loc D ns x cs c) f) (t.take (length (r+3) B)) =
      hits (gap (loc D ns y cs c) f) (t.take (length (r+3) B)) := by
    apply hits_agree
    intro i hi
    exact decide_eq_decide.mpr (not_congr (same_seen (sites t) h c cs
      (hf i (List.mem_of_mem_take hi))))
  rw [z]

end Branching.Program.Quartic.SparseTable
