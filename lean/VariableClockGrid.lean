import EntropyTangent
import ClockSpeed
import ClockSlack

/-! A common restriction density works on the entire finite mesh. -/
noncomputable section
namespace Branching.Program.ClockEntropy
open Finset Real Ordered History
open scoped Classical
open Clock
structure Mesh (K δ : ℝ) where
  m : ℕ
  B : ℕ
  hk : 0 < K
  cap : ∀ i ≤ m, speed i ≤ 2*(B:ℝ)
  last : 2*exp (-instant K m) ≤ δ

variable {n p : ℕ} {K δ : ℝ} (P : Mesh K δ)
def Mesh.w := exp (-(8*(P.B:ℝ)^2))
def Mesh.grid := range (P.m+1)
include P in
theorem Mesh.pos (i : ℕ) : 0 < instant K i := by
  have := P.hk
  have v : 0 < speed i := by linarith [speed_hi i]
  unfold instant
  positivity
include P in
theorem Mesh.initial : 3*instant K 0*K ≤ 1/4 := by
  have := P.hk
  rw [instant,speed]
  field_simp
  norm_num

theorem slackErrors {g q c : ℝ} (hc : 0 ≤ c) (cu : c ≤ 1)
    (hq : 0 < q) (qu : q ≤ 1/2) (hs : g ≤ q^2) :
    (c + (1-q)/(1-(1-q)))*g + 2*(16/log 2*(1-(1-q))) ≤
      (2+32/log 2)*q := by
  rw [show 1-(1-q) = q by ring]
  have a : 0 ≤ c + (1-q)/q := by
    have : 0 ≤ 1-q := by linarith
    positivity
  have h := mul_le_mul_of_nonneg_left hs a
  have e : (1-q)/q*q^2 = (1-q)*q := by field_simp
  have l : 32/log 2 = 2*(16/log 2) := by ring
  rw [l]
  linarith [mul_le_mul_of_nonneg_right cu (sq_nonneg q)]

namespace Model
variable (M : Model n p) {t q : ℝ}

theorem advance_grid (ht : 0 < t) (tu : t ≤ 1) (u : 0 < M.U.card)
    (hq : 0 < q) (qu : q ≤ 1/2) (small : (2+32/log 2)*q ≤ P.w/128)
    (i : ℕ) (hi : i < P.m) (g : M.G (instant K i) t ≤ q^2)
    (prev : exp (-((speed i)^2)) ≤ M.F (instant K i) t) :
    exp (-((speed (i+1))^2)) ≤ M.F (instant K (i+1)) t := by
  let v := speed i
  let s := instant K i
  let h := s/(v^2*(v+8))
  let r := (v^2+v)/s
  have big : 4096 ≤ v := speed_hi i
  have ps : 0 < s := P.pos i
  have pv : 0 < v := by linarith
  have ph : 0 ≤ h := by unfold h; positivity
  have pr : 0 ≤ r := by unfold r; positivity
  have e := M.fine_step ps.le pr ph (show 1/2 ≤ 1-q by linarith) (by linarith) ht tu u
  have a : 2*(h*r) = Slack.coeff v := by unfold h r Slack.coeff; field_simp
  have b : s*r = v^2+v := by unfold r; field_simp
  rw [a,b] at e
  have nxt : instant K (i+1) = s+h := by
    have := P.hk
    change (speed (i+1)+8)/(131072*K) = _
    rw [speed]
    change (v+1/v^2+8)/(131072*K) = _
    unfold h s instant
    change _ = (v+8)/(131072*K) + ((v+8)/(131072*K))/(v^2*(v+8))
    field_simp
    ring
  rw [nxt,speed]
  apply Slack.keep big prev
  obtain ⟨lo,up,_⟩ := Slack.room big
  have d := (slackErrors lo up hq qu g).trans (small.trans (Slack.reserve big (P.cap i hi.le)))
  dsimp only [s] at e ⊢
  linarith [Slack.heavy big]

theorem grid_envelope (ht : 0 < t) (tu : t ≤ 1) (u : 0 < M.U.card)
    (hq : 0 < q) (qu : q ≤ 1/2) (small : (2+32/log 2)*q ≤ P.w/128)
    (bu : M.Budget K) (low : 8*M.delta ≤ M.size t)
    (g : ∀ i ∈ P.grid, M.G (instant K i) t ≤ q^2) :
    P.w ≤ M.F (instant K P.m) t := by
  have z := M.start (P.pos 0).le ht.le tu bu
  have h : 0 < M.size t := by unfold size; positivity
  have b : 1/2 ≤ M.F (instant K 0) t := by
    rw [F,le_div_iff₀ h]
    linarith [mul_le_mul_of_nonneg_right P.initial h.le]
  have each (j : ℕ) (hj : j ≤ P.m) : exp (-((speed j)^2)) ≤ M.F (instant K j) t := by
    induction j with
    | zero => exact le_trans (exp_le_exp.mpr (by rw [speed]; norm_num : -((speed 0)^2) ≤ -64)) (small_start.trans b)
    | succ i ih =>
      exact M.advance_grid P ht tu u hq qu small i hj
        (g i (mem_range.mpr (by omega))) (ih (by omega))
  have h := P.cap P.m le_rfl
  have d := pow_le_pow_left₀ (by linarith [speed_hi P.m] : 0 ≤ speed P.m) h 2
  exact le_trans (exp_le_exp.mpr (by linarith [sq_nonneg (P.B:ℝ)] :
    -(8*(P.B:ℝ)^2) ≤ -((speed P.m)^2))) (each P.m le_rfl)

/-- One common log-retention is selected for all times before propagation. -/
theorem select_layer (u : 0 < M.U.card) {a b : ℝ} (ab : a < b) (hb : b ≤ 0) :
    ∃ x ∈ Set.Ioo a b, ∀ i ∈ P.grid,
      M.G (instant K i) (exp x) ≤ (P.grid.card:ℝ)/(b-a) := by
  exact common_scale P.grid (fun i r ↦ M.F (instant K i) (exp r))
    (fun i r ↦ M.G (instant K i) (exp r)) ab
    (fun _ _ r _ ↦ M.derivative u _ r)
    (fun i _ ↦ (M.bounds (P.pos i).le (exp_pos _) (exp_le_one_iff.mpr (ab.le.trans hb)) u).1)
    (fun i _ ↦ (M.bounds (P.pos i).le (exp_pos _) (exp_le_one_iff.mpr hb) u).2.1)
    (fun i _ r hr ↦ (M.bounds (P.pos i).le (exp_pos r)
      (exp_le_one_iff.mpr (hr.2.le.trans hb)) u).2.2)
end Model

open Model
theorem Mesh.wp : 0 < P.w := exp_pos _
theorem Mesh.rp : 0 < rate P.w := by
  have := P.wp
  have := log_pos (by norm_num : (1:ℝ)<2)
  unfold rate
  positivity
theorem Mesh.lp : 0 < lower P.w := by
  have := P.rp
  unfold lower
  positivity

def Mesh.q (b : ℝ) := √((P.grid.card:ℝ)/(-b))

structure GridConditions (P : Mesh K δ) (n p : ℕ) (b : ℝ) : Prop where
  neg : b < 0
  tiny : exp b ≤ 1/8
  alpha : P.q b ≤ 1/2
  small : (2+32/log 2)*P.q b ≤ P.w/128
  many : 16 ≤ δ^2*p*P.w
  large : 8 ≤ √(n:ℝ)*P.w
  big : 4 ≤ rate P.w*√(n:ℝ)

namespace Model
variable (M : Model n p)
theorem obtain_layer_size (hd : 0 < δ) (pos : 0 < n) (u : 0 < M.U.card)
    (bu : M.Budget K) (v : GridConditions P n p M.edge) :
    ∃ (B : List (Fin p)) (j : ℕ), (B.toFinset.card:ℝ) ≤ δ*p ∧
      0 < j ∧ j ≤ M.U.card ∧ (j:ℝ) ≤ 2*n*exp M.edge ∧
      (M.delta + √n)*lower P.w ≤ j*exp M.edge ∧
      exp (-(4/rate P.w)*j) ≤ M.probability B j := by
  have b := v.neg
  have nb : 0 < -M.edge := neg_pos.mpr b
  have q : 0 < P.q M.edge := by
    have c : 0 < P.grid.card := by simp [Mesh.grid]
    unfold Mesh.q
    exact sqrt_pos.mpr (div_pos (by exact_mod_cast c) nb)
  obtain ⟨x,hx,g⟩ := M.select_layer P u (by linarith : 2*M.edge < M.edge) b.le
  have ht := exp_pos x
  have tu := exp_le_one_iff.mpr (hx.2.le.trans b.le)
  have m : 0 < M.size (exp x) := by unfold size; positivity
  obtain ⟨d,e⟩ := M.window_bounds pos u b hx
  have a := mul_le_mul_of_nonneg_left v.tiny m.le
  have dn : 0 ≤ M.delta := nonnegative M.X M.ne
  have initial : 8*M.delta ≤ M.size (exp x) := by linarith [sqrt_nonneg (n:ℝ)]
  have root : √(n:ℝ) ≤ M.size (exp x) := by linarith
  have ent := M.grid_envelope P ht tu u q v.alpha v.small bu initial (by
    intro i hi
    rw [Mesh.q,sq_sqrt (div_nonneg (Nat.cast_nonneg _) nb.le)]
    simpa only [show M.edge - 2*M.edge = -M.edge by ring] using g i hi)
  obtain ⟨B,j,hB,ju,jl,jh,h⟩ := M.extraction (P.pos P.m).le ht.le tu hd m P.wp
    (v.large.trans (mul_le_mul_of_nonneg_right root P.wp.le))
    (v.big.trans (mul_le_mul_of_nonneg_left root P.rp.le)) v.many P.last ent
  have jp : 0 < (j:ℝ) := lt_of_lt_of_le (mul_pos P.lp m) jl
  refine ⟨B,j,hB,by exact_mod_cast jp,ju,by linarith,?_,h⟩
  linarith [mul_le_mul_of_nonneg_right d P.lp.le,
    mul_le_mul_of_nonneg_right jl (exp_pos M.edge).le]

end Model
end Branching.Program.ClockEntropy

end
