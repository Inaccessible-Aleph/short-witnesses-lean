import ClockGrid

/- A second clock schedule. All differential and extraction estimates are shared. -/
noncomputable section
namespace Branching.Program.Paper.ClockProof
open Finset Real Ordered History
open scoped Classical
open Clock
theorem log_gain {y : ℝ} (hy : 0 < y) :
    (2/15:ℝ) * (log (y+1) - log y) ≤ log (1 + 2/(15*y)) := by
  let d := 1 + 2/(15*y)
  have hp : 0 < d := by unfold d; positivity
  have h := log_le_sub_one_of_pos (show 0 < ((y+1)/y)/d by positivity)
  have k := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_div (by positivity) hp.ne', log_div (by positivity) hy.ne'] at h
  rw [log_inv] at k
  have c : (2/15:ℝ)*(((y+1)/y)/d-1) + (13/15:ℝ)*(d⁻¹-1) = 0 := by
    field_simp
    unfold d
    field_simp
    ring
  change _ ≤ log d
  linarith

def rapidTime (H : ℝ) : ℕ → ℝ
  | 0 => 1/(20*H)
  | i+1 => rapidTime H i * (1 + 2/(15*(64+i)))

theorem grid_growth {H : ℝ} (h : 0 < H) (k : ℕ) :
    0 < rapidTime H k ∧ log (1/(20*H)) + (2/15:ℝ)*(log (64+k) - log 64) ≤ log (rapidTime H k) := by
  induction k with
  | zero => simp [rapidTime,h]
  | succ i ih =>
    rw [rapidTime,log_mul ih.1.ne' (by positivity),Nat.cast_succ,← add_assoc]
    have hp := ih.1
    exact ⟨by positivity,by linarith [ih.2,log_gain (show (0:ℝ)<64+i by positivity)]⟩

theorem e_lower : (21:ℝ)/8 ≤ exp 1 := by
  have h := add_one_le_exp ((1:ℝ)/16)
  have d := pow_le_pow_left₀ (by norm_num : 0 ≤ (1:ℝ)/16+1) h 16
  rw [← exp_nat_mul, show (↑(16:ℕ):ℝ)*(1/16) = 1 by norm_num] at d
  exact le_trans (by norm_num) d

theorem retain_fast {y f f' : ℝ} (high : 64 ≤ y) (low : exp (-y) ≤ f)
    (step : f - f' ≤ 3/5 * f + 3/log 2 * exp (-(9*y/8)) + exp (-y)/128) :
    exp (-(y+1)) ≤ f' := by
  have hl := Branching.Program.Strong.half_two
  have small : 3/log 2 ≤ 6 := (div_le_iff₀ (by linarith : 0 < log 2)).mpr (by linarith)
  have h8 : (768:ℝ) ≤ exp 8 := by
    have w := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤21/8) e_lower 8
    rw [← exp_nat_mul, show (↑(8:ℕ):ℝ)*1 = 8 by norm_num] at w
    exact le_trans (by norm_num) w
  have x : exp (-(9*y/8)) ≤ exp (-y)/768 := by
    have h := exp_le_exp.mpr (show -(9*y/8) ≤ -y - 8 by linarith)
    rw [exp_sub] at h
    exact h.trans (div_le_div_of_nonneg_left (exp_pos _).le (by norm_num) h8)
  have s := mul_le_mul small x (exp_pos _).le (by norm_num : (0:ℝ) ≤ 6)
  rw [show -(y+1) = -y - 1 by ring,exp_sub]
  have w := div_le_div_of_nonneg_left (exp_pos (-y)).le (by norm_num : (0:ℝ)<21/8) e_lower
  linarith [exp_pos (-y)]


theorem rapid_finish {H : ℝ} (hh : 2^360 ≤ H) {m : ℕ} (hm : (m:ℝ) = H^8) :
    2*exp (-rapidTime H m) ≤ 1/H := by
  have hp : 0 < H := lt_of_lt_of_le (by positivity) hh
  have hl := log_le_log (by positivity) hh
  rw [log_pow] at hl
  have hl2 := Strong.half_two
  have lb := log_le_log (pow_pos hp 8) (show H^8 ≤ (64:ℝ)+m by rw [hm]; linarith)
  rw [log_pow] at lb
  have le32 (x : ℝ) (p : 0 < x) (u : x ≤ 32) : log x ≤ 5*log 2 := by
    have v := log_le_log p (show x ≤ (2:ℝ)^5 by norm_num; exact u)
    rw [log_pow] at v
    norm_num at v
    exact v
  have h64 : log 64 = 6*log 2 := by
    rw [show (64:ℝ) = 2^6 by norm_num,log_pow]; norm_num
  have l2 : log (2*H) = log 2 + log H := log_mul (by norm_num) hp.ne'
  norm_num at hl lb
  have v : 0 < log (2*H) := by linarith
  have a := log_le_sub_one_of_pos (show 0 < log (2*H)/30 by positivity)
  rw [log_div v.ne' (by norm_num)] at a
  obtain ⟨gt,gl⟩ := grid_growth hp m
  rw [one_div,log_inv,log_mul (by norm_num) hp.ne'] at gl
  have e : log (2*H) ≤ rapidTime H m := (log_le_log_iff v gt).mp (by
    linarith [le32 20 (by norm_num) (by norm_num),le32 30 (by norm_num) (by norm_num)])
  rw [exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) hp,one_mul]
  exact (log_le_iff_le_exp (by positivity)).mp e

structure Sprint (K δ : ℝ) where
  m : ℕ
  hk : 0 < K
  last : 2*exp (-rapidTime K m) ≤ δ

variable {n p : ℕ} {K δ : ℝ} (P : Sprint K δ)
def Sprint.w := exp (-(64+(P.m:ℝ)))
def Sprint.grid := range (P.m+1)
include P in
theorem Sprint.pos (i : ℕ) : 0 < rapidTime K i := (grid_growth P.hk i).1
include P in
theorem Sprint.initial : 3*rapidTime K 0*K ≤ 1/4 := by
  have := P.hk
  rw [rapidTime]
  field_simp
  linarith
theorem small_start : exp (-64) ≤ 1/2 := by
  rw [exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp (64:ℝ)])

theorem errs8 {g q : ℝ} (hq : 0 < q) (qu : q ≤ 1/2) (hs : g ≤ q^2) :
    (3/5 + (1-q)/(1-(1-q)))*g + 2*(16/log 2*(1-(1-q))) ≤
      (2+32/log 2)*q := by
  rw [show 1-(1-q) = q by ring]
  have a : 0 ≤ 3/5 + (1-q)/q := by
    have : 0 ≤ 1-q := by linarith
    positivity
  have h := mul_le_mul_of_nonneg_left hs a
  have e : (1-q)/q*q^2 = (1-q)*q := by field_simp
  have l : 32/log 2 = 2*(16/log 2) := by ring
  rw [l]
  nlinarith

namespace Model
variable (M : Model n p) {t q : ℝ}

theorem advance8 (ht : 0 < t) (tu : t ≤ 1) (u : 0 < M.U.card)
    (hq : 0 < q) (qu : q ≤ 1/2) (small : (2+32/log 2)*q ≤ P.w/128)
    (i : ℕ) (hi : i < P.m) (g : M.G (rapidTime K i) t ≤ q^2)
    (prev : exp (-(64+(i:ℝ))) ≤ M.F (rapidTime K i) t) :
    exp (-(64+((i+1:ℕ):ℝ))) ≤ M.F (rapidTime K (i+1)) t := by
  let s := rapidTime K i
  let y := (64:ℝ)+i
  let h := 2*s/(15*y)
  let r := 9*y/(4*s)
  have ps : 0 < s := P.pos i
  have py : 0 < y := by unfold y; positivity
  have ph : 0 ≤ h := by unfold h; positivity
  have pr : 0 ≤ r := by unfold r; positivity
  have e := M.step ps.le pr ph (show 1/2 ≤ 1-q by linarith) (by linarith) ht tu u
  have a : 2*(h*r) = 3/5 := by unfold h r; field_simp; ring
  have b : -(s*r)/2 = -(9*y/8) := by unfold r; field_simp; ring
  rw [a,b] at e
  have z : P.w ≤ exp (-y) :=
    exp_le_exp.mpr (neg_le_neg (add_le_add le_rfl (Nat.cast_le.mpr hi.le)))
  have nxt : rapidTime K (i+1) = s+h := by
    rw [rapidTime]
    unfold h y s
    ring
  rw [nxt,Nat.cast_succ,← add_assoc]
  apply retain_fast (y:=y) (by unfold y; simp) prev
  linarith [errs8 hq qu g]

theorem envelope8 (ht : 0 < t) (tu : t ≤ 1) (u : 0 < M.U.card)
    (hq : 0 < q) (qu : q ≤ 1/2) (small : (2+32/log 2)*q ≤ P.w/128)
    (bu : M.Budget K) (low : 8*M.delta ≤ M.size t)
    (g : ∀ i ∈ P.grid, M.G (rapidTime K i) t ≤ q^2) :
    P.w ≤ M.F (rapidTime K P.m) t := by
  have z := M.start (P.pos 0).le ht.le tu bu
  have h : 0 < M.size t := by unfold size; positivity
  have b : 1/2 ≤ M.F (rapidTime K 0) t := by
    rw [F,le_div_iff₀ h]
    linarith [mul_le_mul_of_nonneg_right P.initial h.le]
  have each (j : ℕ) (hj : j ≤ P.m) : exp (-(64+(j:ℝ))) ≤ M.F (rapidTime K j) t := by
    induction j with
    | zero => simpa using small_start.trans b
    | succ i ih =>
      exact M.advance8 P ht tu u hq qu small i hj
        (g i (mem_range.mpr (by omega))) (ih (by omega))
  exact each P.m le_rfl

/-- One common log-retention is selected for all times before propagation. -/
theorem select8 (u : 0 < M.U.card) {a b : ℝ} (ab : a < b) (hb : b ≤ 0) :
    ∃ x ∈ Set.Ioo a b, ∀ i ∈ P.grid,
      M.G (rapidTime K i) (exp x) ≤ (P.grid.card:ℝ)/(b-a) := by
  exact common_scale P.grid (fun i r ↦ M.F (rapidTime K i) (exp r))
    (fun i r ↦ M.G (rapidTime K i) (exp r)) ab
    (fun _ _ r _ ↦ M.derivative u _ r)
    (fun i _ ↦ (M.bounds (P.pos i).le (exp_pos _) (exp_le_one_iff.mpr (ab.le.trans hb)) u).1)
    (fun i _ ↦ (M.bounds (P.pos i).le (exp_pos _) (exp_le_one_iff.mpr hb) u).2.1)
    (fun i _ r hr ↦ (M.bounds (P.pos i).le (exp_pos r)
      (exp_le_one_iff.mpr (hr.2.le.trans hb)) u).2.2)
end Model

open Model
theorem Sprint.wp : 0 < P.w := exp_pos _
theorem Sprint.rp : 0 < rate P.w := by
  have := P.wp
  have := log_pos (by norm_num : (1:ℝ)<2)
  unfold rate
  positivity
theorem Sprint.lp : 0 < lower P.w := by
  have := P.rp
  unfold lower
  positivity

def Sprint.q (b : ℝ) := √((P.grid.card:ℝ)/(-b))

structure Ready8 (P : Sprint K δ) (n p : ℕ) (b : ℝ) : Prop where
  neg : b < 0
  tiny : exp b ≤ 1/8
  alpha : P.q b ≤ 1/2
  small : (2+32/log 2)*P.q b ≤ P.w/128
  many : 16 ≤ δ^2*p*P.w
  large : 8 ≤ √(n:ℝ)*P.w
  big : 4 ≤ rate P.w*√(n:ℝ)

namespace Model
variable (M : Model n p)
theorem obtain_eighth (hd : 0 < δ) (pos : 0 < n) (u : 0 < M.U.card)
    (bu : M.Budget K) (v : Ready8 P n p M.edge) :
    ∃ (B : List (Fin p)) (j : ℕ), (B.toFinset.card:ℝ) ≤ δ*p ∧
      0 < j ∧ j ≤ M.U.card ∧ (j:ℝ) ≤ 2*n*exp M.edge ∧
      (M.delta + √n)*lower P.w ≤ j*exp M.edge ∧
      exp (-(4/rate P.w)*j) ≤ M.probability B j := by
  have b := v.neg
  have nb : 0 < -M.edge := neg_pos.mpr b
  have q : 0 < P.q M.edge := by
    have c : 0 < P.grid.card := by simp [Sprint.grid]
    unfold Sprint.q
    exact sqrt_pos.mpr (div_pos (by exact_mod_cast c) nb)
  obtain ⟨x,hx,g⟩ := M.select8 P u (by linarith : 2*M.edge < M.edge) b.le
  have ht := exp_pos x
  have tu := exp_le_one_iff.mpr (hx.2.le.trans b.le)
  have m : 0 < M.size (exp x) := by unfold size; positivity
  obtain ⟨d,e⟩ := M.window_bounds pos u b hx
  have a := mul_le_mul_of_nonneg_left v.tiny m.le
  have dn : 0 ≤ M.delta := nonnegative M.X M.ne
  have initial : 8*M.delta ≤ M.size (exp x) := by linarith [sqrt_nonneg (n:ℝ)]
  have root : √(n:ℝ) ≤ M.size (exp x) := by linarith
  have ent := M.envelope8 P ht tu u q v.alpha v.small bu initial (by
    intro i hi
    rw [Sprint.q,sq_sqrt (div_nonneg (Nat.cast_nonneg _) nb.le)]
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

end
