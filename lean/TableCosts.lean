import SamplingTables
import QuarticPrediction

/-!
# The unsampled, dense and sparse estimates on the original input cube

The first estimate has a variable dyadic tail exponent and uses no address
samples. The second uses every table. Neither uses the sparse table bound.
-/
open Lean.Grind
namespace Branching.Program.Quartic.SparseTable.Menu
open TraceBias TraceBias.Cube Branching.Program.Finite Color Sample Three.Probe Branching.Program.Dyadic
open Branching.Program.Quartic.Probe
open scoped Classical

variable {K Q : Type} {P : Parts K} {n l k S B T d m : Nat}

/-- The exact room left after the record count, keeping the extra B bits. -/
theorem record_cost (hn : 2^(10*l) ≤ n) (ht : T ≤ 3*l*n)
    (cost : 2^(10*l)*(S+B) ≤ n) {q : Nat} (size : q ≤ 2^S) :
    volume q (2^(2*l)) T * tiny (128*unitSize n l) ≤ tiny (67*unitSize n l+B) := by
  let b := unitSize n l
  have cap := p_state cost
  rw [Nat.add_mul] at cap
  have spare : B ≤ B*2^(2*l) := Nat.le_mul_of_pos_right _ (p2 _)
  have z := Nat.pow_le_pow_left size (2^(2*l))
  rw [← Nat.pow_mul] at z
  have y := Nat.pow_le_pow_left (time_log hn ht) 6
  rw [← Nat.pow_mul] at y
  have e := Nat.mul_le_mul z y
  rw [← Nat.pow_add] at e
  have a : volume q (2^(2*l)) T ≤ big (S*2^(2*l)+10*b*6) := by
    rw [volume,big_cast]
    exact Rat.natCast_le_natCast.mpr e
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right a (tiny_nn _))
    (shift_small (show S*2^(2*l)+10*b*6+(67*b+B) ≤ 128*b by unfold b; omega))

theorem full_cost (cost : 2^(12*l)*(S+4*B) ≤ n) :
    S*2^(2*l) + 3*(2^(2*l)*B)*2^(2*l)+B ≤ unitSize n l := by
  have a : 2^(10*l)*((S+4*B)*2^(2*l)) ≤ n := by
    rw [Nat.mul_comm (S+4*B),← Nat.mul_assoc,← Nat.pow_add,
      show 10*l+2*l=12*l by omega]
    exact cost
  have b := p_state a
  have c : S ≤ S*2^(2*l) := Nat.le_mul_of_pos_right _ (p2 _)
  have d : B ≤ B*2^(2*l) := Nat.le_mul_of_pos_right _ (p2 _)
  have e := Nat.le_trans d (Nat.le_mul_of_pos_right _ (p2 (2*l)))
  have f := Nat.mul_le_mul_right (2^(2*l)) c
  grind

variable [Lean.Grind.Field K] [IsCharP K 2]

/-- A quantitative no-table proof using the direct colored-segment inequality. -/
theorem unsampled (hu : 3*n ≤ P.u.length) (hy : P.y.length = n) (hz : P.z.length = n)
    (period : ∀ x : K, x^(2^m) = x) (lo : n ≤ 2^m) (hi : 2^m ≤ 16*n)
    (hk : 96 ≤ k) (hr : k ≤ 2*l) (hd : 2^26*l*d ≤ 2^k)
    (hb : 0 < B) (cost : 2^(10*l)*(S+B) ≤ n)
    (D : Machine K Q) (qs : List Q) (hq : ∀ q, q ∈ qs) (size : qs.length ≤ 2^S)
    (ht : 2*T+3*k*n ≤ 6*l*n) :
    bias D P m T ≤ tiny (67*unitSize n l+B) + 3*tiny d := by
  have hn := Nat.le_trans (Nat.le_mul_of_pos_right _ (by omega : 0 < S+B)) cost
  have tm : T ≤ 3*l*n := by grind
  have H := make_window (by omega : 32 ≤ l) (by omega : 64 ≤ k) hr tm hn hd
  obtain ⟨ns,np,nt,nc⟩ := schedule T _ (p2 (2*l))
  have F := feasible P hy hz hu H (show 2*ns.sum+3*k*n ≤ 6*l*n by rw [nt]; exact ht)
  have wd := field_width H.large hn lo hi
  have u := time_space D qs hq ns nc (tiny_nn _) F period wd.1 wd.2
  rw [np,nt] at u
  exact Rat.le_trans u.2 (Rat.add_le_add_right.mpr (record_cost hn tm cost size))

/-- All tables fit in the record, including all repetitions in the sample. -/
theorem dense (hu : 3*n ≤ P.u.length) (hy : P.y.length = n) (hz : P.z.length = n)
    (period : ∀ x : K, x^(2^m) = x) (lo : n ≤ 2^m) (hi : 2^m ≤ 16*n)
    (hk : 96 ≤ k) (hr : k ≤ 2*l) (hd : 2^28*l ≤ 2^k)
    (hb : 0 < B) (cost : 2^(12*l)*(S+4*B) ≤ n)
    (D : Machine K Q) (qs : List Q) (hq : ∀ q, q ∈ qs) (size : qs.length ≤ 2^S)
    (ht : 2*T+3*k*n ≤ 6*l*n) :
    bias D P m T ≤ 10*tiny B := by
  have hn := Nat.le_trans (p2_le (show 10*l ≤ 12*l by omega))
    (Nat.le_trans (Nat.le_mul_of_pos_right _ (by omega : 0 < S+4*B)) cost)
  have tm : T ≤ 3*l*n := by grind
  have H := make_window (by omega : 32 ≤ l) (by omega : 64 ≤ k) hr tm hn
    (by omega : 2^26*l*4 ≤ 2^k)
  obtain ⟨ns,np,nt,nc⟩ := schedule T _ (p2 (2*l))
  have ne (a : List K) (h : n ≤ a.length) : a ≠ [] := by
    have := H.pos
    intro e
    rw [e,List.length_nil] at h
    omega
  let A : Pool P := ⟨ne _ (by omega),ne _ (by omega),ne _ (by omega)⟩
  let all : Menu K := fun t ↦ cards (sites t).length (2^(2*l))
  have bound (t : List (Point K)) (len : t.length = 2^(2*l)*B) :
      (all t).length ≤ 2^(3*(2^(2*l)*B)*2^(2*l)) := by
    unfold all
    rw [cards_length,sites_length,len]
  have rare : tail D ns P A l B all := by
    intro x
    refine (Three.draws_avg (avg_trials A) _).bound ?_
    intro t
    have y := sheet_mem D (sites t) ns D.entry x
    rw [np] at y
    rw [ite_eq_left (show sheet D (sites t) ns D.entry x ∈ all t from y)]
    exact tiny_nn _
  have u := normalize D ns hy hz hu H hk (by rw [nt]; exact ht) np nc period lo hi
    qs hq B size A all _ bound (full_cost cost) rare
  rw [nt] at u
  exact u.2

end Branching.Program.Quartic.SparseTable.Menu

namespace Branching.Program
open TraceBias TraceBias.Cube Family Branching.Program.Dyadic Readout Rename
open Quartic Quartic.SparseTable.Menu
open scoped Classical

variable {N S T k l B d : Nat} {Q : Type} [Fintype Q]
attribute [local instance] Canonical.irr Canonical.charTwo

theorem unsampled_bias (hk : 96 ≤ k) (hr : k ≤ 2*l) (hd : 2^26*l*d ≤ 2^k)
    (hb : 0 < B) (cost : 2^(10*l)*(S+B) ≤ N/5)
    (D : Machine (Fin N) Q) (size : Fintype.card Q ≤ 2^S)
    (ht : 2*T+3*k*(N/5) ≤ 6*l*(N/5)) :
    stateBias D (Canonical.quartic N) T Finset.univ.toList ≤
      tiny (67*unitSize (N/5) l+B) + 3*tiny d := by
  have hn : 5 ≤ N := by
    have := Nat.lt_of_lt_of_le (Nat.mul_pos (p2 _) (by omega)) cost
    omega
  let : Finite (Canonical.K N) :=
    Finite.of_injective (Canonical.ordered N).equivFun (Canonical.ordered N).equivFun.injective
  let := Fintype.ofFinite (Canonical.K N)
  let C := Canonical.table N
  have per (x : Canonical.K N) : x^(2^degree N) = x := by
    rw [←Canonical.order_field N,Nat.card_eq_fintype_card]
    exact FiniteField.pow_card x
  have u : 3*(N/5) ≤ C.parts.u.length := by rw [C.row_count]; omega
  let qs := (Finset.univ : Finset Q).toList
  rw [Canonical.formula hn,optimal D _ T _ (by simp)]
  let A := setReport D (best D C.bit T)
  have a := unsampled u C.left_count C.right_count per
    (Nat.le_trans (Nat.div_le_self N 5) (needed N)) (room hn) hk hr hd hb cost
    (machine C.point A) qs (by simp [qs]) (by simpa [qs] using size) ht
  rw [bias_success,machine_success (f:=C.point) (fun h ↦ C.inj h) C.parts (List.finRange N) rfl] at a
  exact a

theorem dense_bias (hk : 96 ≤ k) (hr : k ≤ 2*l) (hd : 2^28*l ≤ 2^k)
    (hb : 0 < B) (cost : 2^(12*l)*(S+4*B) ≤ N/5)
    (D : Machine (Fin N) Q) (size : Fintype.card Q ≤ 2^S)
    (ht : 2*T+3*k*(N/5) ≤ 6*l*(N/5)) :
    stateBias D (Canonical.quartic N) T Finset.univ.toList ≤
      10*tiny B := by
  have hn : 5 ≤ N := by
    have := Nat.lt_of_lt_of_le (Nat.mul_pos (p2 _) (by omega)) cost
    omega
  let : Finite (Canonical.K N) :=
    Finite.of_injective (Canonical.ordered N).equivFun (Canonical.ordered N).equivFun.injective
  let := Fintype.ofFinite (Canonical.K N)
  let C := Canonical.table N
  have per (x : Canonical.K N) : x^(2^degree N) = x := by
    rw [←Canonical.order_field N,Nat.card_eq_fintype_card]
    exact FiniteField.pow_card x
  have u : 3*(N/5) ≤ C.parts.u.length := by rw [C.row_count]; omega
  let qs := (Finset.univ : Finset Q).toList
  rw [Canonical.formula hn,optimal D _ T _ (by simp)]
  let A := setReport D (best D C.bit T)
  have a := dense u C.left_count C.right_count per
    (Nat.le_trans (Nat.div_le_self N 5) (needed N)) (room hn) hk hr hd hb cost
    (machine C.point A) qs (by simp [qs]) (by simpa [qs] using size) ht
  rw [bias_success,machine_success (f:=C.point) (fun h ↦ C.inj h) C.parts (List.finRange N) rfl] at a
  exact a

/-- Fixed scale with the actual sparse surcharge, without the abstract precision predicate. -/
theorem sparse_bias (hk : 96 ≤ k) (hr : k ≤ 2*l) (hd : 2^28*l ≤ 2^k)
    (hb : 0 < B) (cost : 2^(10*l)*(S+SparseTable.surcharge l*B) ≤ N/5)
    (D : Machine (Fin N) Q) (size : Fintype.card Q ≤ 2^S)
    (ht : 2*T+3*k*(N/5) ≤ 6*l*(N/5)) :
    stateBias D (Canonical.quartic N) T Finset.univ.toList ≤ 10*tiny B := by
  have h : Sharp (Canonical.quartic N) := by
    rw [← Family.Uniform.output_eq]
    exact Family.Uniform.sharp_precision N
  exact h.observe hk hr hd hb cost D _ (by simp) (by simpa using size) ht

end Branching.Program
