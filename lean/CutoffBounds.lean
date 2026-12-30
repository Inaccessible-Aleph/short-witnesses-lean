import CycleDeletion
import EarlyAcceptance
import PrefixErrorRates

/- Counting early positive inputs at a fixed cutoff.
   No DAG hypothesis or assumption that false witnesses after T are few. -/
noncomputable section
namespace CutoffBounds
open Branching.Program Branching.Program.Witness Branching.Program.Family.Canonical
open Branching.Program Branching.Program.Time Real CutoffEstimates Filter
open scoped Classical
variable {N T : ℕ} {Q : Type} [Fintype Q] {η S : ℝ}

/-- Finite, short-errors-only form. The empty class is allowed. -/
theorem finite_count (hn : 5 ≤ N) (pos : 0 < η)
    (G : Graph (Fin N) Q) (b : Bool) (hs : 0 ≤ S)
    (size : (Fintype.card Q : ℝ) ≤ (2:ℝ)^S)
    (err : ((events (fun x ↦ G.Short T x ∧ quartic N x ≠ b)).card : ℝ) ≤
      (2:ℝ)^((1-η)*N))
    (L : Finset (Fin N → Bool))
    (one : ∀ x ∈ L, quartic N x = b ∧ G.Short T x) :
    (L.card:ℝ) ≤ (2:ℝ)^((N:ℝ) - (N:ℝ)/factor N T η + S + logb 2 ((T:ℝ)+1) + 4) := by
  rcases L.eq_empty_or_nonempty with e | ne
  · rw [e,Finset.card_empty,Nat.cast_zero]
    positivity
  let a := logb 2 ((T:ℝ)+1)
  have na : 0 ≤ a := logb_nonneg (by norm_num) (by simp)
  have sz : (Fintype.card (Q × Fin (T+1)) : ℝ) ≤ (2:ℝ)^(S+a) := by
    rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
      rpow_add (by norm_num : (0:ℝ)<2),show (2:ℝ)^a = (T:ℝ)+1 from
        rpow_logb (by norm_num) (by norm_num) (by positivity)]
    exact mul_le_mul_of_nonneg_right size (by positivity)
  have sound : ((events (fun x ↦ (trim G T).Accepts x ∧ quartic N x ≠ b)).card : ℝ) ≤
      (2:ℝ)^((1-η)*N) := by simpa only [filter_iff] using err
  have h := finite_real hn pos (trim G T) b (add_nonneg hs na) sz sound L ne
    (fun x hx ↦ ⟨(one x hx).1,(filter_short G T x).mpr (one x hx).2⟩)
  have hf : 2 ≤ factor N T η := big_factor
  have hd : (N:ℝ) / factor N T η ≤ S+a+deficit N L.card+4 := by
    apply (div_le_iff₀ (by linarith : 0 < factor N T η)).mpr
    rwa [mul_comm]
  have pc : (0:ℝ) < L.card := by exact_mod_cast Finset.card_pos.mpr ne
  apply (logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) pc).mp
  unfold deficit at hd
  dsimp [a] at hd
  linarith

end CutoffBounds
