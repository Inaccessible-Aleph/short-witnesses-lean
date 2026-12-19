import PaperGrowth
import Mathlib.Data.Fintype.Prod

/-! Time-dependent transitions, including terminals in intermediate layers. -/
noncomputable section
namespace Branching.Program.Paper
open Family Family.Canonical MeasureTheory Filter Real
open scoped Topology Classical

structure Layers (n t w : ℕ) where
  start : Fin w
  query : Fin t → Fin w → Option (Fin n × Fin w × Fin w)
  output : Fin (t+1) → Fin w → Bool

namespace Layers
variable {n t w : ℕ} (A : Layers n t w)

def tagged : Machine (Fin n) (Fin (t+1) × Fin w) where
  entry := (0,A.start)
  ask u :=
    if h : u.1.val < t then
      (A.query ⟨u.1.val,h⟩ u.2).map fun a ↦
        (a.1,(⟨u.1.val+1,by omega⟩,a.2.1),(⟨u.1.val+1,by omega⟩,a.2.2))
    else none
  report u := A.output u.1 u.2

def play (x : Fin n → Bool) : ℕ → Fin (t+1) → Fin w → Fin (t+1) × Fin w
  | 0, i, q => (i,q)
  | r+1, i, q =>
    if h : i.val < t then
      match A.query ⟨i.val,h⟩ q with
      | none => (i,q)
      | some (k,u,v) => play x r ⟨i.val+1,by omega⟩ (if x k then v else u)
    else (i,q)

theorem simulation (x : Fin n → Bool) (r : ℕ) (i : Fin (t+1)) (q : Fin w) :
    A.tagged.run x r (i,q) = A.play x r i q := by
  induction r generalizing i q with
  | zero => rfl
  | succ r ih =>
    rw [play]
    by_cases h : i.val < t
    · rw [dite_eq_left h]
      cases e : A.query ⟨i.val,h⟩ q with
      | none =>
        exact Machine.halted _ _ _ _ (by simp [tagged,h,e])
      | some z =>
        obtain ⟨k,u,v⟩ := z
        rw [Machine.run]
        cases hx : x k <;> simp only [Machine.step,tagged,h,dite_eq_left,e,Option.map,
          hx,Bool.false_eq_true,ite_true,ite_false] <;> apply ih
    · rw [dite_eq_right h]
      exact Machine.halted _ _ _ _ (by simp [tagged,h])

def space (t w : ℕ) := ⌈logb 2 (((t+1)*w:ℕ):ℝ)⌉₊

theorem capacity (t w : ℕ) :
    Fintype.card (Fin (t+1) × Fin w) ≤ 2^space t w := by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  by_cases h : (t+1)*w = 0
  · rw [h]; exact Nat.zero_le _
  have pos : (0:ℝ) < (((t+1)*w:ℕ):ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  have p := (logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) pos).mp
    (show logb 2 (((t+1)*w:ℕ):ℝ) ≤ (space t w:ℝ) from Nat.le_ceil _)
  rw [Real.rpow_natCast] at p
  exact_mod_cast p

theorem polynomial_space (C : ℕ) (hn : 2 ≤ n) (ht : (t:ℝ) ≤ n*logb 2 n)
    (hw : w ≤ n^C) (wp : 0 < w) :
    (space t w:ℝ) ≤ (C+2:ℝ)*logb 2 n + 2 := by
  have np : (2:ℝ) ≤ n := by exact_mod_cast hn
  have np' : (0:ℝ) < n := by linarith
  have b : logb 2 n ≤ (n:ℝ) := by
    rw [logb_le_iff_le_rpow (by norm_num) np',rpow_natCast]
    exact_mod_cast (Nat.lt_two_pow_self (n:=n)).le
  have u : (t:ℝ)+1 ≤ 2*n^2 := by nlinarith [mul_le_mul_of_nonneg_left b np'.le]
  let x := (((t+1)*w:ℕ):ℝ)
  have lo : 1 ≤ x := by unfold x; exact_mod_cast (show 1 ≤ (t+1)*w from Nat.mul_pos (by omega) wp)
  have hi : x ≤ 2*(n:ℝ)^(C+2) := by
    unfold x
    push_cast
    exact (mul_le_mul u (by exact_mod_cast hw : (w:ℝ) ≤ (n:ℝ)^C)
      (by positivity) (by positivity)).trans (by rw [pow_add]; exact le_of_eq (by ring))
  have g := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by linarith : 0 < x) hi
  rw [logb_mul (by norm_num) (by positivity),logb_pow,logb_self_eq_one (by norm_num)] at g
  push_cast at g
  have ce : (space t w:ℝ) < logb 2 x+1 :=
    Nat.ceil_lt_add_one (logb_nonneg (by norm_num) lo)
  linarith

/-- Polynomial width at fixed advantage, uniformly over all random seeds.
The time cut is discharged inside the proof. -/
theorem polynomial_width (C : ℕ) {δ ε : ℝ} (pos : 0 < δ) (small : δ ≤ 1)
    (he : 0 < ε) :
    ∃ N : ℕ, ∀ {n t w : ℕ} {J : Type} [MeasurableSpace J]
      {ν : Measure J} [IsProbabilityMeasure ν] (D : J → Layers n t w)
      (g : J → Fin (t+1) × Fin w → ℝ),
      (∀ i q, |g i q| ≤ 1) → N ≤ n → w ≤ n^C →
      δ ≤ |∫ i, score (D i).tagged (quartic n) t (g i) ∂ν| →
      (3/50-ε)*n*logb 2 n ≤ t := by
  obtain ⟨a,ha,N,hN⟩ := growth_limit (θ:=0) (by norm_num) (by norm_num) he
  obtain ⟨m,hm⟩ := eventually_atTop.mp
    (tendsto_natCast_atTop_atTop.eventually
      (logarithmic_space ((C:ℝ)+2) (2+logb 2 (2/δ)) ha))
  refine ⟨m+N+2,?_⟩
  intro n t w J ms ν pr D g unit hn hw adv
  by_cases ht : (t:ℝ) ≤ n*logb 2 n
  · have wp : 0 < w := by
      obtain ⟨i⟩ := MeasureTheory.nonempty_of_isProbabilityMeasure ν
      exact Nat.zero_lt_of_lt (D i).start.isLt
    have lim := polynomial_space C (by omega : 2 ≤ n) ht hw wp
    have b := hm n (by omega)
    have h := hN (s:=space t w) (fun i ↦ (D i).tagged) g unit (by omega)
      (fun _ ↦ capacity t w) pos small adv (by rw [zero_add]; linarith)
    simpa using h
  have lg := logb_nonneg (by norm_num : (1:ℝ)<2) (show (1:ℝ) ≤ n by
    exact_mod_cast (show 1 ≤ n by omega))
  nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) lg,
    mul_nonneg he.le (mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) lg)]

end Layers
end Branching.Program.Paper
