import PaperExtraction

noncomputable section
namespace Branching.Program.Paper.ClockProof
open Finset Real Ordered History
open scoped Classical

/-! The grid has no dependence on the instance. -/
open Clock

structure Plan (K δ : ℝ) where
  s : ℝ
  y : ℝ
  m : ℕ
  hs : 0 < s
  hy : 0 < y
  initial : 3*s*K ≤ 1/4
  half : exp (-y) ≤ 1/2
  budget : 8*(3/log 2) ≤ exp y
  last : 2*exp (-time s y m) ≤ δ

theorem prepare {K δ : ℝ} (hk : 1 ≤ K) (hd : 0 < δ) : Nonempty (Plan K δ) := by
  let s := 1/(20*K)
  let y := 2 + 8*(3/log 2)
  have kp : 0 < K := by linarith
  have lp := log_pos (by norm_num : (1:ℝ)<2)
  have hs : 0 < s := by unfold s; positivity
  have hy : 0 < y := by unfold y; positivity
  obtain ⟨m,v⟩ := stop hs hy hd
  have e := add_one_le_exp y
  refine ⟨s,y,m,hs,hy,?_,?_,?_,v⟩
  · unfold s; field_simp; norm_num
  · rw [exp_neg,inv_eq_one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    have : 0 ≤ 8*(3/log 2) := by positivity
    unfold y at *
    linarith
  · unfold y at *
    linarith

variable {n p : ℕ} {K δ : ℝ} (P : Plan K δ)

def Plan.w := exp (-(P.y+P.m))
def Plan.grid := range (P.m+1)

theorem Plan.pos (i : ℕ) : 0 < time P.s P.y i := by
  have a := P.hs
  have b := P.hy
  induction i with
  | zero => exact a
  | succ i ih => rw [time]; positivity

theorem errs {g q : ℝ} (hq : 0 < q) (qu : q ≤ 1/2) (hs : g ≤ q^2) :
    (1/8 + (1-q)/(1-(1-q)))*g + 2*(16/log 2*(1-(1-q))) ≤
      (2+32/log 2)*q := by
  rw [show 1-(1-q) = q by ring]
  have a : 0 ≤ 1/8 + (1-q)/q := by
    have : 0 ≤ 1-q := by linarith
    positivity
  have h := mul_le_mul_of_nonneg_left hs a
  have e : (1-q)/q*q^2 = (1-q)*q := by field_simp
  have l : 32/log 2 = 2*(16/log 2) := by ring
  rw [l]
  nlinarith

namespace Model
variable (M : Model n p) {t q : ℝ}

theorem advance (ht : 0 < t) (tu : t ≤ 1) (u : 0 < M.U.card)
    (hq : 0 < q) (qu : q ≤ 1/2) (small : (2+32/log 2)*q ≤ P.w/8)
    (i : ℕ) (hi : i < P.m) (g : M.G (time P.s P.y i) t ≤ q^2) :
    7/8*M.F (time P.s P.y i) t - (3/log 2)*exp (-2*(P.y+i)) - exp (-(P.y+i))/8 ≤
      M.F (time P.s P.y (i+1)) t := by
  let s := time P.s P.y i
  let y := P.y+i
  let h := s/(64*y)
  let r := 4*y/s
  have ps : 0 < s := P.pos i
  have py : 0 < y := by unfold y; exact add_pos_of_pos_of_nonneg P.hy (by positivity)
  have ph : 0 ≤ h := by unfold h; positivity
  have pr : 0 ≤ r := by unfold r; positivity
  have e := M.step ps.le pr ph (show 1/2 ≤ 1-q by linarith) (by linarith) ht tu u
  have a : 2*(h*r) = 1/8 := by unfold h r; field_simp; ring
  have b : -(s*r)/2 = -2*y := by unfold r; field_simp; ring
  rw [a,b] at e
  have z : P.w ≤ exp (-y) :=
    exp_le_exp.mpr (neg_le_neg (add_le_add le_rfl (Nat.cast_le.mpr hi.le)))
  change 7/8*M.F s t - 3/log 2*exp (-2*y) - exp (-y)/8 ≤ M.F (s+h) t
  linarith [errs hq qu g]

theorem envelope (ht : 0 < t) (tu : t ≤ 1) (u : 0 < M.U.card)
    (hq : 0 < q) (qu : q ≤ 1/2) (small : (2+32/log 2)*q ≤ P.w/8)
    (bu : M.Budget K) (low : 8*M.delta ≤ M.size t)
    (g : ∀ i ∈ P.grid, M.G (time P.s P.y i) t ≤ q^2) :
    P.w ≤ M.F (time P.s P.y P.m) t := by
  have z := M.start P.hs.le ht.le tu bu
  have h : 0 < M.size t := by unfold size; positivity
  have b : 1/2 ≤ M.F P.s t := by
    rw [F,le_div_iff₀ h]
    linarith [mul_le_mul_of_nonneg_right P.initial h.le]
  exact propagate (f:=fun i ↦ M.F (time P.s P.y i) t) (m:=P.m)
    (P.half.trans b) P.budget fun i hi ↦ M.advance P ht tu u hq qu small i hi
      (g i (mem_range.mpr (by omega)))

/-- One common log-retention is selected for all times before propagation. -/
theorem select (u : 0 < M.U.card) {a b : ℝ} (ab : a < b) (hb : b ≤ 0) :
    ∃ x ∈ Set.Ioo a b, ∀ i ∈ P.grid,
      M.G (time P.s P.y i) (exp x) ≤ (P.grid.card:ℝ)/(b-a) := by
  exact common_scale P.grid (fun i r ↦ M.F (time P.s P.y i) (exp r))
    (fun i r ↦ M.G (time P.s P.y i) (exp r)) ab
    (fun _ _ r _ ↦ M.derivative u _ r)
    (fun i _ ↦ (M.bounds (P.pos i).le (exp_pos _) (exp_le_one_iff.mpr (ab.le.trans hb)) u).1)
    (fun i _ ↦ (M.bounds (P.pos i).le (exp_pos _) (exp_le_one_iff.mpr hb) u).2.1)
    (fun i _ r hr ↦ (M.bounds (P.pos i).le (exp_pos r)
      (exp_le_one_iff.mpr (hr.2.le.trans hb)) u).2.2)
end Model
end Branching.Program.Paper.ClockProof
