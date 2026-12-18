import ShortGraph
import SemanticEdges

/-!
# Exponential size from one short accepting walk per positive input

The full graph controls false positives, including arbitrarily long
walks. Positive mass is credited only to inputs with a short witness.
The count of witnesses on such an input plays no role.
-/
namespace Branching.Program.Information

open TraceBias TraceBias.Cube Certificate Logarithm Sample Color Branching.Program.Dyadic
open Witness Witness.Graph
open scoped Classical

variable {p m n S d b t L N : Nat}

theorem short_factor (p : Nat) : 16*p+64 ≤ reserve p := by
  have h := Nat.mul_le_mul_right (p+7+1) (p2_le (show 8 ≤ p+7+1 by omega))
  apply Nat.le_trans _ (reserve_space p)
  unfold spacing
  omega

theorem short_exponent (pos : 0 < L) (len : N ≤ 5*n+4)
    (h : reserve p*reserve p ≤ n →
      n/reserve p < 16*(2+(L.log2+1)*p+1)+16) :
    2^(N/(5*(reserve p*reserve p))) ≤ L := by
  rw [←Nat.div_div_eq_div_mul]
  have cost := Nat.div_le_div_right (c:=reserve p*reserve p) (show N/5 ≤ n by omega)
  apply Nat.le_trans (p2_le cost)
  apply Nat.le_trans _ (Nat.log2_self_le (Nat.ne_of_gt pos))
  apply p2_le
  by_cases v : reserve p*reserve p ≤ n
  · rw [←Nat.div_div_eq_div_mul]
    have z := Nat.mul_le_mul_left (L.log2+1) (short_factor p)
    rw [Nat.mul_add,←Nat.mul_assoc,Nat.mul_comm (L.log2+1) 16,Nat.mul_assoc] at z
    have a := h v
    have e : n/reserve p < reserve p*(L.log2+1) := by
      rw [Nat.mul_comm]
      omega
    exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul e)
  rw [Nat.div_eq_of_lt (Nat.lt_of_not_ge v)]
  exact Nat.zero_le _

def ratio (t : Nat) := 262144*(t+1)

theorem fit_slots (plan : Schedule p b) (ht : ratio t ≤ plan.A)
    (huge : reserve p*reserve p ≤ n) (len : N ≤ 5*n+4) :
    ∃ a, t*N ≤ p*a ∧ 8192*(b*a) ≤ n := by
  have l := plan.len
  have hp := plan.positive
  have bp : 0 < b := by
    apply Nat.pos_of_ne_zero
    intro e
    have z := congrArg (fun q ↦ plan.A*q) e
    rw [Nat.mul_zero] at z
    omega
  have bn := Nat.mul_le_mul_right b ht
  unfold ratio at bn
  have a₀ : 262144*b ≤ p := by
    have h := Nat.le_mul_of_pos_right 262144 (Nat.succ_pos t)
    exact Nat.le_trans (Nat.mul_le_mul_right b h) (Nat.le_trans bn (Nat.le_of_eq l.symm))
  have min := Nat.le_trans (reserve_L huge) (Nat.div_le_self n (reserve p))
  have q := short_factor p
  let f := 8192*b
  have fp : 0 < f := by unfold f; omega
  have fn : f ≤ n := by unfold f; omega
  let a := n/f
  have pre : 1 ≤ a := (Nat.le_div_iff_mul_le fp).mpr (by rw [Nat.one_mul]; exact fn)
  have z := Nat.div_add_mod n f
  have e := Nat.mod_lt n fp
  have u := Nat.le_mul_of_pos_right f pre
  have r : N ≤ 18*(f*a) := by unfold a at u ⊢; omega
  have c := Nat.mul_le_mul_left t r
  have c₁ := Nat.mul_le_mul_right a bn
  refine ⟨a,?_,?_⟩
  · have e₀ : t*(18*(f*a)) ≤ 262144*(t+1)*b*a := by
      have w := Nat.mul_le_mul_right (b*a) (show 147456*t ≤ 262144*(t+1) by omega)
      unfold f
      grind
    exact Nat.le_trans c (Nat.le_trans e₀ (by rw [l]; exact c₁))
  rw [←Nat.mul_assoc]
  exact Nat.mul_div_le n f

open Lean.Grind

variable {K Q : Type} [Field K] [IsCharP K 2] {P : Parts K} (G : Graph K Q)

theorem short_tradeoff
    (data : Quartic.Data P m n 1) (nd : P.all.Nodup) (sub : P.u.Sublist P.all)
    (len : P.all.length ≤ 5*n+4) (ok : G.Legal P)
    (qs : List Q) (all : ∀ q, q ∈ qs) (size : qs.length ≤ 2^S)
    (plan : Schedule p b) (ht : ratio t ≤ plan.A) (huge : reserve p*reserve p ≤ n)
    (large : tiny d ≤ mass P (G.Short (t*P.all.length))) (value : Bool)
    (err : wrong P G m value ≤ tiny (7*(2^height p*(n/reserve p))+2)) :
    n/reserve p < 16*(d+S*p+1)+16 := by
  have width := Nat.le_trans (reserve_space p) (reserve_L huge)
  have low := Nat.lt_of_lt_of_le (reserve_pos p) (reserve_L huge)
  obtain ⟨w,lw,price⟩ := short_interval p low
  obtain ⟨a,tm,cap⟩ := fit_slots plan ht huge len
  have y := data.left
  have z := data.right
  have u := data.rows
  have h := data.lo
  have v := col_budget p n
  have row := row_budget p n
  rw [←lw] at v row err
  have short (x : Bits K) (hx : G.Short (t*P.all.length) x) : G.Short (p*a) x := by
    obtain ⟨word,path,sat,l⟩ := hx
    exact ⟨word,path,sat,Nat.le_trans l tm⟩
  exact short_window P G nd sub ok plan qs all size _ short large (by omega) price width
    (by omega) data.period (Nat.le_trans row (by omega)) (rank_budget huge data.hi)
    (by omega) (by omega) (by omega) (by omega) (by omega) value err

omit [IsCharP K 2] in
def Brief (P : Parts K) (t : Nat) : Prop :=
  ∀ x, (∀ i, i ∉ P.all → x i=false) → G.Accepts x → G.Short (t*P.all.length) x

theorem short_vertices
    (data : Quartic.Data P m n 1) (nd : P.all.Nodup) (sub : P.u.Sublist P.all)
    (len : P.all.length ≤ 5*n+4) (ok : G.Legal P)
    (qs : List Q) (all : ∀ q, q ∈ qs) {value : Bool} (ex : ExactOn G P m value)
    (br : Brief G P t) (plan : Schedule p b) (ht : ratio t ≤ plan.A) :
    2^(P.all.length/(5*(reserve p*reserve p))) ≤ qs.length := by
  have ne := List.length_pos_iff.mpr (List.ne_nil_of_mem (all G.source))
  apply short_exponent ne len
  intro huge
  have large := atom_lower data (reserve_size huge) value
  have e : mass P (G.Short (t*P.all.length)) = mass P (fun x ↦ P.output m x = value) := by
    apply whole_mass
    intro x hx
    rw [←ex x hx]
    exact ⟨fun ⟨w,h,f,_⟩ ↦ ⟨w,h,f⟩,br x hx⟩
  rw [←e] at large
  exact short_tradeoff G data nd sub len ok qs all (Nat.le_of_lt Nat.lt_log2_self)
    plan ht huge large value (by rw [no_error G ex]; exact tiny_nn _)
