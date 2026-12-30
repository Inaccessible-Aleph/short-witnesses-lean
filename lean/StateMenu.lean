import TableCosts
import LogarithmicPrecision

/-! Proposition 3 with the state advantage and the logarithm of the menu size. -/
noncomputable section
namespace Branching.Program
open TraceBias TraceBias.Cube Family Rename Readout Branching.Program.Dyadic
open Branching.Program.Finite Three.Probe Quartic.Probe Quartic.SparseTable.Menu Real
open scoped Classical

variable {N k l B S : ℕ} {K Q : Type}

theorem same_logs (A D : Machine K Q) (h : A.ask = D.ask)
    (ns : List ℕ) (q : Q) (x : Bits K) :
    logs A x ns q = logs D x ns q := by
  have step (n : ℕ) (a : Q) : A.unroll n a = D.unroll n a := by
    induction n generalizing a with
    | zero => rfl
    | succ n ih =>
      rw [Machine.unroll,Machine.unroll,h]
      cases D.ask a with
      | none => rfl
      | some v => simp only [ih]
  induction ns generalizing q with
  | nil => rfl
  | cons n ns ih =>
    rw [logs,logs,← A.actual,← D.actual,step,ih]

theorem capacity_log {b v D : ℕ} (h : (v:ℝ)+logb 2 D ≤ b) :
    ∃ a : ℕ, D ≤ 2^a ∧ v+a ≤ b := by
  by_cases z : D = 0
  · subst D
    simp only [Nat.cast_zero,logb_zero,add_zero] at h
    exact ⟨0,Nat.zero_le _,by simpa using (Nat.cast_le.mp h)⟩
  have h1 : (1:ℝ) ≤ D := by exact_mod_cast Nat.pos_of_ne_zero z
  have nn := logb_nonneg (by norm_num : (1:ℝ)<2) h1
  have vb : v ≤ b := by exact_mod_cast (show (v:ℝ) ≤ b by linarith)
  have a : logb 2 D ≤ ((b-v:ℕ):ℝ) := by rw [Nat.cast_sub vb]; linarith
  have c := (logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2)
    (by linarith : (0:ℝ)<D)).mp a
  rw [rpow_natCast] at c
  exact ⟨b-v, by exact_mod_cast c, by omega⟩

attribute [local instance] Canonical.irr Canonical.charTwo

/-- The menu may depend on the entire public sample. Its rejection probability
is measured before any output table is chosen. -/
theorem menu_state [Fintype Q] (D : Machine (Fin N) Q) (ns : List ℕ)
    (hk : 96 ≤ k) (hr : k ≤ 2*l) (hd : 2^28*l ≤ 2^k)
    (hb : 0 < B) (cost : 2^(2*l)*(S+B) ≤ unitSize (N/5) l)
    (ht : 2*ns.sum+3*k*(N/5) ≤ 6*l*(N/5))
    (np : ns.length = 2^(2*l)) (nc : ∀ j ∈ ns, j ≤ ns.sum/2^(2*l)+1)
    (size : Fintype.card Q ≤ 2^S)
    (menu : Menu (Canonical.K N)) (Dstar : ℕ)
    (cap : ∀ t : List (Point (Canonical.K N)), t.length = 2^(2*l)*B → (menu t).length ≤ Dstar)
    (price : (2:ℝ)^(2*l)*S + logb 2 Dstar + B ≤ unitSize (N/5) l)
    (rare : ∀ A : Pool (Canonical.table N).parts,
      tail (machine (Canonical.table N).point D) ns (Canonical.table N).parts A l B menu) :
    stateBias D (Canonical.quartic N) ns.sum Finset.univ.toList ≤ 10*tiny B := by
  let n := N/5
  have hn : 2^(10*l) ≤ n := by
    rw [show 10*l=2*l+8*l by omega,Nat.pow_add]
    exact (Nat.le_div_iff_mul_le (p2 _)).mp
      ((Nat.le_mul_of_pos_right _ (by omega : 0 < S+B)).trans cost)
  have hN : 5 ≤ N := by have := lt_of_lt_of_le (p2 _) hn; unfold n at *; omega
  have H := make_window (by omega : 32 ≤ l) (by omega : 64 ≤ k) hr
    (show ns.sum ≤ 3*l*n by unfold n; grind) hn (by omega : 2^26*l*4 ≤ 2^k)
  let C := Canonical.table N
  let : Finite (Canonical.K N) :=
    Finite.of_injective (Canonical.ordered N).equivFun (Canonical.ordered N).equivFun.injective
  let := Fintype.ofFinite (Canonical.K N)
  have per (x : Canonical.K N) : x^(2^degree N) = x := by
    rw [←Canonical.order_field N,Nat.card_eq_fintype_card]
    exact FiniteField.pow_card x
  have u : 3*n ≤ C.parts.u.length := by rw [C.row_count]; unfold n; omega
  have ne (a : List (Canonical.K N)) (h : n ≤ a.length) : a ≠ [] := by
    have := H.pos
    intro e
    rw [e,List.length_nil] at h
    omega
  let A : Pool C.parts := ⟨ne _ (by omega),ne _ C.left_count.ge,ne _ C.right_count.ge⟩
  obtain ⟨a,b,c⟩ := capacity_log (b:=unitSize n l) (v:=S*2^(2*l)+B) (D:=Dstar)
    (by push_cast; unfold n; linarith)
  let qs := (Finset.univ : Finset Q).toList
  rw [Canonical.formula hN,optimal D _ ns.sum _ (by simp)]
  let F := machine C.point (setReport D (best D C.bit ns.sum))
  have r : tail F ns C.parts A l B menu := by
    intro x
    unfold sheet
    simp_rw [same_logs F (machine C.point D) rfl]
    exact rare A x
  have z := normalize F ns C.left_count C.right_count u H hk ht np nc per
    (Nat.le_trans (Nat.div_le_self N 5) (needed N)) (room hN)
    qs (by simp [qs]) B (by simpa [qs] using size : qs.length ≤ 2^S)
    A menu a (fun t h ↦ (cap t h).trans b) (by unfold n at c; omega) r
  unfold F at z
  rw [bias_success,machine_success (f:=C.point) (fun h ↦ C.inj h)
    C.parts (List.finRange N) rfl] at z
  exact z.2

end Branching.Program
