import SemanticScale

/-!
# A finite exponential vertex lower bound for semantic read twice

The graph may contain arbitrary compatible paths and incompatible paths.
It is sufficient to specify its behavior on actual Boolean inputs, with
the other coordinates set to false.
-/
namespace Branching.Program.Information

open TraceBias TraceBias.Cube Certificate Sample Color Branching.Program.Dyadic
open Witness Witness.Graph Logarithm
open scoped Classical

variable {K Q : Type} {p m n S d : Nat} {P : Parts K} (G : Graph K Q)

theorem reserve_factor (p : Nat) : 2*(132+p)+10 ≤ reserve p := by
  have h := Nat.mul_le_mul_right (p+7+1) (p2_le (show 8 ≤ p+7+1 by omega))
  apply Nat.le_trans _ (reserve_space p)
  unfold spacing
  omega

theorem whole_mass {E F : Bits K → Prop}
    (e : ∀ x : Bits K, (∀ i, i ∉ P.all → x i = false) → (E x ↔ F x)) :
    mass P E = mass P F := by
  have b := count_agree (cubeList P.all) (fun x ↦ ind (E x)) (fun x ↦ ind (F x))
    (fun x hx ↦ congrArg ind (propext (e x (off_list hx))))
  rw [cube_total,cube_total] at b
  have h : big P.all.length * mass P E = big P.all.length * mass P F := b
  have u := congrArg (fun z ↦ tiny P.all.length * z) h
  simp only [←Rat.mul_assoc,Rat.mul_comm (tiny _) (big _),two_one,Rat.one_mul] at u
  exact u

theorem exponent_from_scale {L N : Nat} (pos : 0 < L) (len : N ≤ 5*n+4)
    (h : reserve p*reserve p ≤ n →
      n/reserve p < 2*(2+(L.log2+1)*(132+p)+1)+4) :
    2^(N/(5*(reserve p*reserve p))) ≤ L := by
  rw [←Nat.div_div_eq_div_mul]
  have cost := Nat.div_le_div_right (c:=reserve p*reserve p) (show N/5 ≤ n by omega)
  apply Nat.le_trans (p2_le cost)
  apply Nat.le_trans _ (Nat.log2_self_le (Nat.ne_of_gt pos))
  apply p2_le
  by_cases v : reserve p*reserve p ≤ n
  · rw [←Nat.div_div_eq_div_mul]
    have b := Nat.mul_le_mul_left (L.log2+1) (reserve_factor p)
    rw [Nat.mul_add,←Nat.mul_assoc,Nat.mul_comm (L.log2+1) 2,Nat.mul_assoc] at b
    have a := h v
    have z : n/reserve p < reserve p*(L.log2+1) := by
      rw [Nat.mul_comm]
      omega
    exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul z)
  rw [Nat.div_eq_of_lt (Nat.lt_of_not_ge v)]
  exact Nat.zero_le _

open Lean.Grind

variable [Field K] [IsCharP K 2]

omit [IsCharP K 2] in
def ExactOn (P : Parts K) (m : Nat) (value : Bool) : Prop :=
  ∀ x : Bits K, (∀ i, i ∉ P.all → x i = false) → (G.Accepts x ↔ P.output m x=value)

/-- The finite density/space tradeoff. Here the mass is on the whole
input cube, including both positives and false positives. -/
theorem semantic_tradeoff
    (data : Quartic.Data P m n 1) (nd : P.all.Nodup) (sub : P.u.Sublist P.all)
    (len : P.all.length ≤ 5*n+4) (ok : G.Legal P) (sem : SemanticTwo G)
    (qs : List Q) (all : ∀ q, q ∈ qs) (size : qs.length ≤ 2^S)
    (hp : 30000000 ≤ p) (huge : reserve p*reserve p ≤ n)
    (large : tiny d ≤ mass P G.Accepts) (value : Bool)
    (err : wrong P G m value ≤ tiny (7*(2^height p*(n/reserve p))+2)) :
    n/reserve p < 2*(d+S*(132+p)+1)+4 := by
  have width := Nat.le_trans (reserve_space p) (reserve_L huge)
  have low := Nat.lt_of_lt_of_le (reserve_pos p) (reserve_L huge)
  obtain ⟨w,lw,price⟩ := choose_interval p low
  obtain ⟨tm,cap⟩ := blue_budget (reserve_size huge) len hp
  have y := data.left
  have z := data.right
  have u := data.rows
  have h := data.lo
  have v := col_budget p n
  have row := row_budget p n
  rw [←lw] at v row err
  exact semantic_window P G nd sub ok sem qs all size G.Accepts (fun _ h ↦ h)
    large tm (Nat.le_refl _) (scale_resolution p) (scale_cost p) price width
    (by omega) data.period (Nat.le_trans row (by omega)) (rank_budget huge data.hi)
    (by omega) (by omega) (by omega) (by omega) (by omega) value err

omit [IsCharP K 2] in
theorem no_error {value : Bool} (ex : ExactOn G P m value) : wrong P G m value = 0 := by
  have h : wrong P G m value = mass P (fun _ ↦ False) := by
    apply whole_mass
    intro x hx
    exact iff_false_intro fun a ↦ a.2 ((ex x hx).mp a.1)
  rw [h,mass,← (law P.all).zero]
  apply (law P.all).congr
  exact fun _ ↦ ind_off (by decide : ¬False)

/-- This is a lower bound on the actual number of listed states, for an
arbitrary (not necessarily layered or deterministic) graph. -/
theorem semantic_vertices
    (data : Quartic.Data P m n 1) (nd : P.all.Nodup) (sub : P.u.Sublist P.all)
    (len : P.all.length ≤ 5*n+4) (ok : G.Legal P) (sem : SemanticTwo G)
    (qs : List Q) (all : ∀ q, q ∈ qs) {value : Bool} (ex : ExactOn G P m value)
    (hp : 30000000 ≤ p) :
    2^(P.all.length/(5*(reserve p*reserve p))) ≤ qs.length := by
  have ne := List.length_pos_iff.mpr (List.ne_nil_of_mem (all G.source))
  apply exponent_from_scale ne len
  intro huge
  have large := atom_lower data (reserve_size huge) value
  rw [← whole_mass ex] at large
  exact semantic_tradeoff G data nd sub len ok sem qs all
    (Nat.le_of_lt Nat.lt_log2_self) hp huge large value
    (by rw [no_error G ex]; exact tiny_nn _)

end Branching.Program.Information
