import WeightedVolume
import CombinedBounds

noncomputable section
namespace Branching.Program.Paper.Encoded.HarmonicBound.Separation
open Finset Witness TraceBias Real Filter Coding Reconstruction
open scoped Classical Topology

set_option maxHeartbeats 1300000

variable {n q w : ℕ} [Fact q.Prime] {V : Type}
variable (A : Fin n → Fin n → ZMod q) (G : Graph (Fin n × Fin w) V) (T : ℕ)

theorem small_binary (room : q ≤ 2^w) (B : ℕ) (bp : 0 < B) :
    ((small A Prod.fst binary G T B).card:ℝ) ≤ (B:ℝ)*2^(T+n) := by
  obtain ⟨b,fit,fst,_⟩ := profile w q room
  rw [mul_comm,← pow_succ] at fst
  have eq := rpow_logb (by norm_num : (0:ℝ)<2) (by norm_num) (Nat.cast_pos.mpr bp)
  have h := moment_count _ (by norm_num : (0:ℝ) ≤ 1) fst
    (budget fit A G T B eq.ge)
  apply h.trans
  have e : ((n*w:ℕ):ℝ) - 1*(((n*w:ℕ):ℝ)-T) +
      (1*logb 2 B + (↑(1:ℕ):ℝ)*n) = logb 2 B + (↑(T+n:ℕ):ℝ) := by push_cast; ring
  rw [e,rpow_add (by norm_num : (0:ℝ)<2),eq,rpow_natCast]

end Branching.Program.Paper.Encoded.HarmonicBound.Separation
end
