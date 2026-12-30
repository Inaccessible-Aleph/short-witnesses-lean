import SparseRecordCount

/-!
# Two color counts and the light sheets form a finite menu
-/
open Lean.Grind
namespace Branching.Program.Quartic.SparseTable
open TraceBias TraceBias.Cube Finite Color Sample Three.Probe Branching.Program.Dyadic
open Branching.Program.Quartic.Probe
open scoped Classical

variable {K Q : Type} {P : Parts K} {S v h : Nat}
  (D : Machine K Q) (s : List K) (ns : List Nat) (cs : List Bool)

abbrev Token (Q : Type) := (List Q × Card) × Counts × Counts

noncomputable def token (P : Parts K) (x : Bits K) : Token Q :=
  (key D s ns cs x,summary P (loc D ns x cs false),summary P (loc D ns x cs true))

def both (f : Token Q) := addCounts f.2.1 f.2.2

theorem both_token (x : Bits K) :
    both (token D s ns cs P x) = totals P (logs D x ns D.entry) :=
  same_counts P _ _

noncomputable def pool (qs : List Q) (n v h T : Nat) :=
  uniqueList (cross (cross (words qs (2^v)) (listBudget n v h)) (cross (boxes T) (boxes T)))

theorem pool_size (qs : List Q) (n T h : Nat) (hv : 2 ≤ v) (states : qs.length ≤ 2^S) :
    (pool qs n v h T).Nodup ∧
    (pool qs n v h T).length ≤ 2^(S*2^v + (n+(v+4)*h))*((T+1)^3*(T+1)^3) := by
  have a := unique_data (cross (cross (words qs (2^v)) (listBudget n v h))
    (cross (boxes T) (boxes T)))
  rw [cross_length,cross_length,cross_length,words_length,boxes_size] at a
  rw [Nat.pow_add 2 (S*2^v),Nat.pow_mul 2 S]
  exact ⟨a.1,Nat.le_trans a.2 (Nat.mul_le_mul_right _
    (Nat.mul_le_mul (Nat.pow_le_pow_left states _) (sparse _ _ hv)))⟩

theorem token_mem (x : Bits K) (qs : List Q) (all : ∀ q, q ∈ qs) (hp : ns.length = 2^v)
    (keep : energy (sheet D s ns D.entry x) ≤ h) :
    token D s ns cs P x ∈ pool qs s.length v h ns.sum := by
  refine (unique_mem ..).mpr ((mem_cross ..).mpr ⟨?_,(mem_cross ..).mpr ?_⟩)
  · have m := words_mem qs all (D.stops x (plan ns cs) D.entry)
    rw [D.stops_length,plan_length,hp] at m
    have y := sheet_mem D s ns D.entry x
    rw [hp] at y
    exact (mem_cross ..).mpr ⟨m,List.mem_filter.mpr ⟨y,decide_eq_true keep⟩⟩
  · have cap (c : Bool) : (loc D ns x cs c).length ≤ ns.sum := by
      have r := D.reads_cap x (plan ns cs) D.entry
      rw [logs_match,logs_match,plan_time] at r
      unfold loc
      cases c <;> omega
    exact ⟨summary_mem P (cap _),summary_mem P (cap _)⟩

end Branching.Program.Quartic.SparseTable
