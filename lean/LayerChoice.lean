import LayerChain

/-! A single mask size works at every time, before propagating the entropy. -/
noncomputable section
namespace Branching.Program.Paper.ClockProof
open Finset Real
open scoped Classical

theorem log_telescopes {a b : ℕ} (pa : 0 < a) (ab : a ≤ b)
    (f : ℕ → ℝ) (ε : ℝ) (ep : 0 < ε)
    (step : ∀ i, a ≤ i → i < b → ε ≤ i*(f (i+1)-f i)) :
    ε*(log (b:ℝ)-log a) ≤ f b-f a := by
  induction b, ab using Nat.le_induction with
  | base => simp
  | succ i hi ih =>
    have d := ih (fun j l u ↦ step j l (by omega))
    have x := step i hi (Nat.lt_succ_self _)
    have pi : 0 < (i:ℝ) := by exact_mod_cast pa.trans_le hi
    have pp : 0 < ((i+1:ℕ):ℝ) := by positivity
    have z := log_le_sub_one_of_pos (div_pos pp pi)
    rw [log_div pp.ne' pi.ne'] at z
    have a := (le_div_iff₀ pi).mp (show log ((i+1:ℕ):ℝ) - log i + 1 ≤ ((i+1:ℕ):ℝ)/i by linarith)
    have g : (log ((i+1:ℕ):ℝ) - log i)*i ≤ 1 := by push_cast at a ⊢; linarith
    have e : ε*(log ((i+1:ℕ):ℝ) - log i) ≤ f (i+1)-f i := by
      apply (mul_le_mul_iff_left₀ pi).mp
      linarith [mul_le_mul_of_nonneg_left g ep.le]
    linarith

namespace Model
variable {n p : ℕ} (M : Model n p)

theorem common_layer {a b m : ℕ} (s : ℕ → ℝ) (ps : ∀ j, 0 ≤ s j)
    {ε : ℝ} (ep : 0 < ε) (pa : 0 < a) (ab : a ≤ b) (bu : b ≤ M.U.card)
    (wide : (m+1:ℕ) < ε*(log (b:ℝ)-log a)) :
    ∃ i, a < i ∧ i ≤ b ∧ ∀ j ≤ m, M.layerG i (s j) ≤ ε := by
  let f (k : ℕ) := ∑ j ∈ range (m+1), M.layerF k (s j)
  have low : 0 ≤ f a := sum_nonneg (fun j _ ↦ (M.layer_bounds (ps j) pa (ab.trans bu)).1)
  have high : f b ≤ ((m+1:ℕ):ℝ) := by
    simpa using sum_le_card_nsmul (range (m+1)) (fun j ↦ M.layerF b (s j)) 1
      (fun j _ ↦ (M.layer_bounds (ps j) (pa.trans_le ab) bu).2.1)
  by_contra! bad
  have jump (i : ℕ) (l : a ≤ i) (u : i < b) : ε ≤ i*(f (i+1)-f i) := by
    obtain ⟨j,hj,k⟩ := bad (i+1) (by omega) u
    have ne (x) (_ : x ∈ range (m+1)) : 0 ≤ M.layerG (i+1) (s x) :=
      (M.layer_bounds (ps x) (Nat.succ_pos i) (by omega)).2.2
    refine k.le.trans ((single_le_sum ne (show j ∈ range (m+1) from
      mem_range.mpr (Nat.lt_succ_of_le hj))).trans_eq ?_)
    unfold f
    rw [← sum_sub_distrib,mul_sum]
    exact sum_congr rfl (fun x _ ↦ M.layer_identity (by omega) (by omega) _)
  linarith [log_telescopes pa ab f ε ep jump]

end Model
end Branching.Program.Paper.ClockProof
end
