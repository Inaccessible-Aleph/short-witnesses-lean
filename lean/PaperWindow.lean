import PaperEnvelope

noncomputable section
namespace Branching.Program.Paper.ClockProof
open Finset Real Ordered History
open scoped Classical

/-! The common retention window and finite-size conditions. -/
open Filter
open scoped Topology

theorem nonnegative {n : ℕ} (X : Cell (Fin n)) (ne : X.Nonempty) :
    0 ≤ (n:ℝ) - bits X := by
  have a : X.card ≤ 2^n := by simpa [Fintype.card_fun] using card_le_univ X
  rw [sub_nonneg,bits,logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2)
    (by exact_mod_cast ne.card_pos),rpow_natCast]
  exact_mod_cast a

theorem window (d : ℕ → ℝ) (u : ℕ → ℕ)
    (small : Tendsto (fun n : ℕ ↦ d n/n) atTop (𝓝 0))
    (good : ∀ᶠ n in atTop, 0 ≤ d n ∧ n ≤ 2*u n) :
    Tendsto (fun n : ℕ ↦ log ((d n + √n)/u n)/4) atTop atBot := by
  have root : Tendsto (fun n : ℕ ↦ √(n:ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have r : Tendsto (fun n : ℕ ↦ √(n:ℝ)/n) atTop (𝓝 0) := by
    refine root.inv_tendsto_atTop.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have a : (0:ℝ)<n := by exact_mod_cast hn
    have e := sqrt_pos.mpr a
    dsimp
    field_simp
    nlinarith [Real.sq_sqrt a.le]
  have high : Tendsto (fun n : ℕ ↦ 2*(d n + √n)/n) atTop (𝓝 0) := by
    simpa only [mul_div_assoc,add_div,add_zero,mul_zero] using ((small.add r).const_mul 2)
  have t : Tendsto (fun n : ℕ ↦ (d n + √n)/u n) atTop (𝓝[>] 0) := by
    have e : ∀ᶠ n : ℕ in atTop, 0 < (d n + √n)/u n ∧
        (d n + √n)/u n ≤ 2*(d n + √n)/n := by
      filter_upwards [good,eventually_gt_atTop 0] with n g hn
      have a : (0:ℝ)<n := by exact_mod_cast hn
      have h : (n:ℝ) ≤ 2*u n := by exact_mod_cast g.2
      have b : (0:ℝ)<u n := by linarith
      have y := g.1
      have z : 0 < d n + √n := by positivity
      refine ⟨by positivity,(div_le_div_iff₀ b a).mpr ?_⟩
      linarith [mul_le_mul_of_nonneg_left h z.le]
    exact tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds high
       (e.mono fun _ h ↦ h.1.le) (e.mono fun _ h ↦ h.2),e.mono fun _ h ↦ h.1⟩
  simp only [div_eq_mul_inv] at t ⊢
  exact (tendsto_log_nhdsGT_zero.comp t).atBot_mul_const (by norm_num)

variable {K δ : ℝ} (P : Plan K δ)
open Model
theorem Plan.wp : 0 < P.w := exp_pos _
theorem Plan.rp : 0 < rate P.w := by
  have := P.wp
  have := log_pos (by norm_num : (1:ℝ)<2)
  unfold rate
  positivity
theorem Plan.lp : 0 < lower P.w := by
  have := P.rp
  unfold lower
  positivity

def Plan.q (b : ℝ) := √((P.grid.card:ℝ)/(-b))

structure Ready (P : Plan K δ) (n p : ℕ) (b : ℝ) : Prop where
  neg : b < 0
  tiny : exp b ≤ 1/8
  alpha : P.q b ≤ 1/2
  small : (2+32/log 2)*P.q b ≤ P.w/8
  many : 16 ≤ δ^2*p*P.w
  large : 8 ≤ √(n:ℝ)*P.w
  big : 4 ≤ rate P.w*√(n:ℝ)

theorem ready (hd : 0 < δ) {p : ℕ → ℕ} (many : Tendsto p atTop atTop)
    {b : ℕ → ℝ} (neg : Tendsto b atTop atBot) :
    ∀ᶠ n in atTop, Ready P n (p n) (b n) := by
  have q0 : Tendsto (fun n ↦ P.q (b n)) atTop (𝓝 0) := by
    have h : Tendsto (fun n ↦ -b n) atTop atTop := tendsto_neg_atBot_atTop.comp neg
    have g : Tendsto (fun n ↦ (P.grid.card:ℝ)/(-b n)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop h
    simpa [Plan.q] using g.sqrt
  have e0 : Tendsto (fun n ↦ (2+32/log 2)*P.q (b n)) atTop (𝓝 0) := by
    simpa using q0.const_mul (2+32/log 2)
  have root : Tendsto (fun n : ℕ ↦ √(n:ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have mp : Tendsto (fun n ↦ (p n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp many
  have mt := (mp.const_mul_atTop (sq_pos_of_pos hd)).atTop_mul_const P.wp
  have ep : 0 < P.w/8 := by have := P.wp; positivity
  filter_upwards [neg.eventually (eventually_lt_atBot 0),
    (tendsto_exp_atBot.comp neg).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/8)),
    q0.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    e0.eventually (gt_mem_nhds ep),mt.eventually (eventually_ge_atTop 16),
    (root.atTop_mul_const P.wp).eventually (eventually_ge_atTop 8),
    (root.const_mul_atTop P.rp).eventually (eventually_ge_atTop 4)]
    with n h1 h2 h3 h4 h5 h6 h7
  exact ⟨h1,le_of_lt h2,le_of_lt h3,le_of_lt h4,h5,h6,h7⟩

end Branching.Program.Paper.ClockProof
