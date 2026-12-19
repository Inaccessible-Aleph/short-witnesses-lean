import PaperWindow

noncomputable section
namespace Branching.Program.Paper.ClockProof
open Finset Real Ordered History
open scoped Classical

namespace Model
variable {K δ : ℝ} (P : Plan K δ) {n p : ℕ} (M : Model n p)

def edge := log ((M.delta + √n)/M.U.card) / 4

theorem window_bounds (pos : 0 < n) (u : 0 < M.U.card) {x : ℝ} (hb : M.edge < 0)
    (hx : x ∈ Set.Ioo (2*M.edge) M.edge) :
    M.delta + √n ≤ M.size (exp x)*exp M.edge ∧
    M.size (exp x) ≤ (n:ℝ)*exp M.edge := by
  have d : 0 ≤ M.delta := nonnegative M.X M.ne
  have hu : (0:ℝ)<M.U.card := by exact_mod_cast u
  have r : 0 < (M.delta + √n)/M.U.card := by positivity
  have pow : (M.delta + √n)/M.U.card = exp (4*M.edge) := by
    unfold edge
    rw [mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0),Real.exp_log r]
  have e : (M.delta + √n)/M.U.card ≤ exp x * exp M.edge := by
    rw [pow,← exp_add,exp_le_exp]
    linarith [hx.1]
  constructor
  · rw [size,mul_assoc,mul_comm]
    exact (div_le_iff₀ hu).mp e
  have z : M.U.card ≤ n := by simpa using card_le_univ M.U
  exact mul_le_mul (Nat.cast_le.mpr z) (exp_le_exp.mpr hx.2.le) (exp_pos _).le
    (Nat.cast_nonneg _)

theorem obtain_layer (hd : 0 < δ) (pos : 0 < n) (u : 0 < M.U.card)
    (bu : M.Budget K) (v : Ready P n p M.edge) :
    ∃ (B : List (Fin p)) (j : ℕ), (B.toFinset.card:ℝ) ≤ δ*p ∧
      0 < j ∧ j ≤ M.U.card ∧ (j:ℝ) ≤ 2*n*exp M.edge ∧
      (M.delta + √n)*lower P.w ≤ j*exp M.edge ∧
      exp (-(4/rate P.w)*j) ≤ M.probability B j := by
  have b := v.neg
  have nb : 0 < -M.edge := neg_pos.mpr b
  have q : 0 < P.q M.edge := by
    have c : 0 < P.grid.card := by simp [Plan.grid]
    unfold Plan.q
    exact sqrt_pos.mpr (div_pos (by exact_mod_cast c) nb)
  obtain ⟨x,hx,g⟩ := M.select P u (by linarith : 2*M.edge < M.edge) b.le
  have ht := exp_pos x
  have tu := exp_le_one_iff.mpr (hx.2.le.trans b.le)
  have m : 0 < M.size (exp x) := by unfold size; positivity
  obtain ⟨d,e⟩ := M.window_bounds pos u b hx
  have a := mul_le_mul_of_nonneg_left v.tiny m.le
  have dn : 0 ≤ M.delta := nonnegative M.X M.ne
  have initial : 8*M.delta ≤ M.size (exp x) := by linarith [sqrt_nonneg (n:ℝ)]
  have root : √(n:ℝ) ≤ M.size (exp x) := by linarith
  have ent := M.envelope P ht tu u q v.alpha v.small bu initial (by
    intro i hi
    rw [Plan.q,sq_sqrt (div_nonneg (Nat.cast_nonneg _) nb.le)]
    simpa only [show M.edge - 2*M.edge = -M.edge by ring] using g i hi)
  obtain ⟨B,j,hB,ju,jl,jh,h⟩ := M.extraction (P.pos P.m).le ht.le tu hd m P.wp
    (v.large.trans (mul_le_mul_of_nonneg_right root P.wp.le))
    (v.big.trans (mul_le_mul_of_nonneg_left root P.rp.le)) v.many P.last ent
  have jp : 0 < (j:ℝ) := lt_of_lt_of_le (mul_pos P.lp m) jl
  refine ⟨B,j,hB,by exact_mod_cast jp,ju,by linarith,?_,h⟩
  linarith [mul_le_mul_of_nonneg_right d P.lp.le,
    mul_le_mul_of_nonneg_right jl (exp_pos M.edge).le]

end Model
end Branching.Program.Paper.ClockProof
