import PaperScales
import PaperRounding

/-!
# Density and two alternative choices of scale

A constant-output machine proves the fiber estimate independently of the degree
argument. For the time alternatives we state explicit finite losses in log bits.
-/

namespace Branching.Program.Paper
open TraceBias TraceBias.Cube Family Family.Canonical Readout Quartic
open Branching.Program.Dyadic
open scoped Classical

private def constantMachine (N : ℕ) (b : Bool) : Machine (Fin N) Unit :=
  ⟨(),fun _ ↦ none,fun _ ↦ b⟩

set_option exponentiation.threshold 512 in
theorem fiber_density {N : ℕ} (b : Bool) (h : 2^(10*48)*(0+Thin.surcharge 48*4) ≤ N/5) :
    (2:ℝ)^N / 16 ≤ ((events (fun x ↦ quartic N x = b)).card : ℝ) := by
  have tr : Sharp (quartic N) := by
    rw [← Family.Uniform.output_eq]
    exact Family.Uniform.sharp_precision N
  let D := constantMachine N b
  have low := (tr (k:=96) (T:=0) (B:=4) (S:=0) (l:=48) (by decide) (by decide) (by decide) (by decide)
      h D [()] (by simp) (by decide) (by rw [Nat.mul_zero,Nat.zero_add])).1
  have eq : successRate D (quartic N) 0 =
      law (List.finRange N) (fun x ↦ Witness.Graph.ind (quartic N x = b)) := by
    unfold successRate Rename.accuracy
    apply Mass.congr
    intro x
    change (if b = quartic N x then (1:Rat) else 0) = _
    by_cases v : quartic N x = b <;> simp [Witness.Graph.ind,Leaf.bit,eq_comm,v]
  rw [eq,show tiny 4 = 1/16 by decide +kernel] at low
  have t : (1:Rat)/16 ≤ law (List.finRange N)
      (fun x ↦ Witness.Graph.ind (quartic N x = b)) := by grind
  have r := (Rat.cast_le (K:=ℝ)).mpr t
  push_cast at r
  rw [event_real,div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left r (by positivity)

variable {N S B T L : ℕ} {Q : Type} [Fintype Q]

private theorem budget (hb : 0 < B) (eq : L = (N/(S+B)).log2) (pos : 0 < L) :
    2^L * (S+B) ≤ N := by
  have ne : N/(S+B) ≠ 0 := by
    intro e
    rw [eq,e] at pos
    exact (Nat.lt_irrefl 0) pos
  rw [eq]
  exact (Nat.le_div_iff_mul_le (by omega)).mp (Nat.log2_self_le ne)

/-- The dense table alone gives leading coefficient 3/60 at every precision. -/
theorem dense_time (hn : 0 < N) (hb : 0 < B) (D : Machine (Fin N) Q)
    (size : Fintype.card Q ≤ 2^S)
    (adv : 10*tiny B < stateBias D (quartic N) T Finset.univ.toList) :
    let L := (N/(S+B)).log2
    3*N*L < 60*T + 3*N*(640+6*L.log2) := by
  intro L
  by_contra! bad
  have a : 640+6*L.log2 ≤ L := Nat.le_of_mul_le_mul_left
    (Nat.le_trans (Nat.le_add_left _ _) bad) (by omega : 0 < 3*N)
  let l := (L-6)/12
  let k := 96+L.log2
  have lo : 96 ≤ k := by unfold k; omega
  have hi : k ≤ 2*l := by unfold k l; omega
  have u : l ≤ 2^(L.log2+1) := by
    have := Nat.lt_log2_self (n:=L)
    unfold l
    omega
  have hd := Nat.mul_le_mul_left (2^28) u
  rw [← Nat.pow_add] at hd
  have d := Nat.le_trans hd (p2_le (show 28+(L.log2+1) ≤ k by unfold k; omega))
  have cost : 2^(12*l)*(S+4*B) ≤ N/5 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 5)).mpr
    have r := budget hb (rfl : L = _) (by omega)
    have e := p2_le (show 12*l+6 ≤ L by unfold l; omega)
    rw [Nat.pow_add] at e
    have w := Nat.mul_le_mul_right (S+B) e
    have b := Nat.mul_le_mul_left (2^(12*l)) (show 5*(S+4*B) ≤ 64*(S+B) by omega)
    exact Nat.le_trans (by grind) (Nat.le_trans w r)
  have ht : 2*T+3*k*(N/5) ≤ 6*l*(N/5) := by
    let n := N/5
    have b : L ≤ N := Nat.le_trans (Nat.log2_le_self _) (Nat.div_le_self _ _)
    have c : L ≤ 9*n := by unfold n; omega
    have m := Nat.mul_le_mul_right L (show N ≤ 5*n+4 by unfold n; omega)
    have w := Nat.mul_le_mul_right (640+6*L.log2) (show 5*n ≤ N from Nat.mul_div_le N 5)
    have e := Nat.mul_le_mul_right n (show L ≤ 12*l+17 by unfold l; omega)
    change 2*T+3*k*n ≤ 6*l*n
    unfold k
    grind
  exact (not_lt.mpr (dense_bias lo hi d hb cost D size ht)) adv

/-- No sampled addresses. The explicit loss contains an additional log₂ B. -/
theorem unsampled_time (hn : 0 < N) (hb : 0 < B) (D : Machine (Fin N) Q)
    (size : Fintype.card Q ≤ 2^S)
    (adv : 10*tiny B < stateBias D (quartic N) T Finset.univ.toList) :
    let L := (N/(S+B)).log2
    3*N*L < 50*T + 3*N*(540+5*L.log2+5*B.log2) := by
  intro L
  by_contra! bad
  have a : 540+5*L.log2+5*B.log2 ≤ L := Nat.le_of_mul_le_mul_left
    (Nat.le_trans (Nat.le_add_left _ _) bad) (by omega : 0 < 3*N)
  let l := (L-3)/10
  let k := 97+L.log2+B.log2
  have lo : 96 ≤ k := by unfold k; omega
  have hi : k ≤ 2*l := by unfold k l; omega
  have u : l ≤ 2^(L.log2+1) := by
    have := Nat.lt_log2_self (n:=L)
    unfold l
    omega
  have hd := Nat.mul_le_mul (Nat.mul_le_mul_left (2^26) u)
    (Nat.le_of_lt (Nat.lt_log2_self (n:=B)))
  rw [← Nat.pow_add,← Nat.pow_add] at hd
  have d := Nat.le_trans hd (p2_le (show 26+(L.log2+1)+(B.log2+1) ≤ k by unfold k; omega))
  have cost : 2^(10*l)*(S+B) ≤ N/5 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 5)).mpr
    have r := budget hb (rfl : L = _) (by omega)
    have e := p2_le (show 10*l+3 ≤ L by unfold l; omega)
    rw [Nat.pow_add] at e
    have w := Nat.mul_le_mul_right (S+B) e
    exact Nat.le_trans (by grind) (Nat.le_trans w r)
  have ht : 2*T+3*k*(N/5) ≤ 6*l*(N/5) := by
    let n := N/5
    have b : L ≤ N := Nat.le_trans (Nat.log2_le_self _) (Nat.div_le_self _ _)
    have c : L ≤ 9*n := by unfold n; omega
    have m := Nat.mul_le_mul_right L (show N ≤ 5*n+4 by unfold n; omega)
    have w := Nat.mul_le_mul_right (540+5*L.log2+5*B.log2)
      (show 5*n ≤ N from Nat.mul_div_le N 5)
    have e := Nat.mul_le_mul_right n (show L ≤ 10*l+12 by unfold l; omega)
    change 2*T+3*k*n ≤ 6*l*n
    unfold k
    grind
  have z := unsampled_bias lo hi d hb cost D size ht
  have v := tiny_anti (show B ≤ 67*unitSize (N/5) l+B by omega)
  have := tiny_nn B
  grind

end Branching.Program.Paper
