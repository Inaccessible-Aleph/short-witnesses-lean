import BinaryVolume

noncomputable section
namespace Branching.Program.Paper.Encoded.HarmonicBound.Separation
open Finset Witness TraceBias Real Filter Coding Reconstruction
open scoped Classical Topology

set_option maxHeartbeats 1300000

variable {n q w : ℕ} [Fact q.Prime]

/-- A uniform statement with the real exponent written out, including the denominator. -/
def Ceiling (q n w : ℕ) [Fact q.Prime] (δ η γ cost : ℝ) : Prop :=
  ∀ (V : Type) (G : Graph (Fin n × Fin w) V) (T : ℕ), (T:ℝ) ≤ δ*(n*w:ℕ) →
    ((errors (sylvester q n) Prod.fst binary G T).card:ℝ) ≤ (2:ℝ)^((1-η)*(n*w:ℕ)) →
    0 < (pos (sylvester q n)).card ∧
    ((correct (sylvester q n) Prod.fst binary G T).card:ℝ) / (pos (sylvester q n)).card ≤
      (2:ℝ)^(-γ*(n*w:ℕ) + cost)

theorem normalized {δ η s : ℝ} {b : ℕ → ℕ} {c : ℕ}
    (big : 2 ≤ n) (hq : 2 < q) (width : w = Nat.clog 2 q)
    (hs : 1 ≤ s) (hc : 1 ≤ c) (fit : FitsBits q b)
    (cap : moment w q b s ≤ (2:ℝ)^(w+c)) :
    Ceiling q n w δ η (min (s*(1-δ)) η) (s*(w+n:ℝ)+c*n+w+n+2) := by
  intro V G T low err
  let : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have room : q ≤ 2^w := by rw [width]; exact Nat.le_pow_clog (by decide) _
  have sn := zero_le_one.trans hs
  have g := moment_graph (sylvester q n) G T (by simp [sylvester]) (sylvester_mix hq)
    room sn fit cap
  let κ := 1-s*(1-δ)
  let R := s*(w+n:ℝ)+c*n
  let M := ((n*w:ℕ):ℝ)
  have large : 6 ≤ (2:ℝ)^R := by
    have v := one_le_mul_of_one_le_of_one_le hs (show (1:ℝ) ≤ (w:ℝ)+n by
      linarith [show (2:ℝ) ≤ n by exact_mod_cast big,Nat.cast_nonneg (α:=ℝ) w])
    have z : (3:ℝ) ≤ R := by
      have hn : (2:ℝ) ≤ n := by exact_mod_cast big
      have t : (1:ℝ) ≤ c := by exact_mod_cast hc
      unfold R
      nlinarith
    exact le_trans (show (6:ℝ) ≤ (2:ℝ)^(3:ℝ) by norm_num)
      (rpow_le_rpow_of_exponent_le (by norm_num) z)
  have h := normalizeCounts (κ:=κ) (D:=(2:ℝ)^(κ*M)) (b:=R) (L:=(correct (sylvester q n) Prod.fst binary G T).card)
    (data_bound big hq width) (g.trans (by
      rw [mul_add ((2:ℝ)^R),← rpow_add (by norm_num : (0:ℝ)<2)]
      apply add_le_add _ (mul_le_mul_of_nonneg_right large (Nat.cast_nonneg _))
      apply rpow_le_rpow_of_exponent_le (by norm_num)
      unfold κ R M
      linarith only [mul_le_mul_of_nonneg_left low sn])) err (le_refl _)
  rw [show 1-κ = s*(1-δ) by unfold κ; ring] at h
  exact ⟨h.1,h.2.trans (by apply le_of_eq; congr 1; unfold R; push_cast; ring)⟩

theorem ordinary_rate (δ η : ℝ) (big : 2 ≤ n) (hq : 2 < q) (width : w = Nat.clog 2 q) :
    Ceiling q n w δ η (min (1-δ) η) (2*w+3*n+2) := by
  obtain ⟨b,fit,fst,_⟩ := profile w q (by rw [width]; exact Nat.le_pow_clog (by decide) _)
  rw [mul_comm,← pow_succ] at fst
  have r := normalized (δ:=δ) (η:=η) big hq width (by norm_num : (1:ℝ)≤1)
    (by decide : (1:ℕ)≤1) fit fst
  rw [one_mul,one_mul,Nat.cast_one,one_mul] at r
  rw [show (2:ℝ)*w+3*n+2 = w+(n:ℝ)+n+w+n+2 by ring]
  exact r

theorem edge_rate (δ η : ℝ) (big : 2 ≤ n) (hq : 2 < q) (width : w = Nat.clog 2 q)
    (near : (2:ℝ)^w ≤ (q:ℝ) + 2^((21/40:ℝ)*w)) :
    Ceiling q n w δ η (min ((40/21)*(1-δ)) η) (3*w+7*n+2) := by
  obtain ⟨b,fit,_,higher⟩ := profile w q (by rw [width]; exact Nat.le_pow_clog (by decide) _)
  have h := higher (40/21) _ (by norm_num) (by norm_num) near
  rw [show (40/21:ℝ)*(21/40*w)=w by ring,rpow_natCast] at h
  have cap : moment w q b (40/21) ≤ (2:ℝ)^(w+4) := by
    rw [pow_add]
    linarith [show (0:ℝ) ≤ 2^w by positivity]
  intro V G T low err
  have r := normalized (δ:=δ) (η:=η) big hq width (by norm_num : (1:ℝ)≤40/21)
    (by decide : (1:ℕ)≤4) fit cap V G T low err
  refine ⟨r.1,r.2.trans (rpow_le_rpow_of_exponent_le (by norm_num) ?_)⟩
  push_cast
  linarith [Nat.cast_nonneg (α:=ℝ) w,Nat.cast_nonneg (α:=ℝ) n]

end Branching.Program.Paper.Encoded.HarmonicBound.Separation
end
