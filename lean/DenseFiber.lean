import PredictionTradeoffs
import PredictionGrowth

/-! Turn the uniform density into a simultaneous bound on the real deficit
of either fiber. No graph, hard input or choice of b precedes the threshold. -/
noncomputable section
namespace Branching.Program
open Filter Real Family.Canonical
open scoped Classical

def fiber (N : ℕ) (b : Bool) := events (fun x ↦ quartic N x = b)

theorem in_fiber {N : ℕ} {b : Bool} {x : Fin N → Bool} :
    x ∈ fiber N b ↔ quartic N x = b := by simp [fiber,events]

theorem dense_fibers : ∀ᶠ N : ℕ in atTop, ∀ b : Bool,
    (fiber N b).Nonempty ∧ deficit N (fiber N b).card ≤ 4 ∧
    (2:ℝ)^N/16 ≤ ((fiber N b).card:ℝ) := by
  let q : ℕ := 2^(10*48)*(0+Quartic.SparseTable.surcharge 48*4)
  filter_upwards [eventually_ge_atTop (5*q)] with N hn
  intro b
  have a : (2:ℝ)^N/16 ≤ (fiber N b).card :=
    fiber_density b ((Nat.le_div_iff_mul_le (by decide : 0 < 5)).mpr
      (show q*5 ≤ N by rw [Nat.mul_comm]; exact hn))
  have pos : 0 < ((fiber N b).card:ℝ) := lt_of_lt_of_le (by positivity) a
  refine ⟨Finset.card_pos.mp (by exact_mod_cast pos),?_,a⟩
  have u := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) a
  rw [show (16:ℝ) = 2^4 by norm_num,logb_div (by positivity) (by positivity),logb_pow,
    logb_pow,logb_self_eq_one (by norm_num : (1:ℝ)<2)] at u
  unfold deficit
  push_cast at u
  linarith

end Branching.Program
