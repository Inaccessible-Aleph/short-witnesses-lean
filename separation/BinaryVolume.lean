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

variable [Nonempty (Fin n)]
theorem binary_both (zero : ∀ i, A i i = 0)
    (mix : ∀ i j, i ≠ j → A i j + A j i ≠ 0) (room : q ≤ 2^w) :
    ((correct A Prod.fst binary G T).card:ℝ) ≤ min
      ((q:ℝ)*2^(T+n) + factor n q * (errors A Prod.fst binary G T).card)
      ((q:ℝ)*2^(T+2*n) + 6 * (errors A Prod.fst binary G T).card) := by
  have qpos := (Fact.out : q.Prime).pos
  apply le_min
  · have r := split_count A Prod.fst binary G T zero mix
    unfold light at r
    rw [ZMod.card,Fintype.card_fin] at r
    exact r.trans (add_le_add_left (small_binary A G T room q qpos) _)
  · have r := six_split A Prod.fst binary G T zero mix
    rw [ZMod.card,Fintype.card_fin] at r
    apply r.trans
    apply add_le_add_left
    apply (small_binary A G T room (cutoff n q) (by unfold cutoff; positivity)).trans
    unfold cutoff
    push_cast
    rw [mul_assoc,← pow_add,show n+(T+n)=T+2*n by omega]

/-- A moment bound for one digit book controls every graph and every short-error set. -/
theorem moment_graph (zero : ∀ i, A i i = 0)
    (mix : ∀ i j, i ≠ j → A i j + A j i ≠ 0) (room : q ≤ 2^w)
    {b : ℕ → ℕ} {s : ℝ} {c : ℕ} (hs : 0 ≤ s) (fit : FitsBits q b)
    (cap : moment w q b s ≤ (2:ℝ)^(w+c)) :
    ((correct A Prod.fst binary G T).card:ℝ) ≤
      (2:ℝ)^(((n*w:ℕ):ℝ) - s*(((n*w:ℕ):ℝ)-T) + (s*(w+n:ℝ)+c*n)) +
      6*(errors A Prod.fst binary G T).card := by
  have r := six_split A Prod.fst binary G T zero mix
  rw [ZMod.card,Fintype.card_fin] at r
  apply r.trans
  apply add_le_add_left
  apply moment_count _ hs cap
  apply budget fit
  rw [rpow_add (by norm_num : (0:ℝ)<2),rpow_natCast,rpow_natCast]
  unfold cutoff
  exact_mod_cast Nat.mul_le_mul_right (2^n) room

end Branching.Program.Paper.Encoded.HarmonicBound.Separation
end
