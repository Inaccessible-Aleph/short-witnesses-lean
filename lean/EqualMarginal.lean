import VariableClockGrid
/-! The grid envelope for every input-independent mask law with equal
    positive inclusion probabilities, without a product or fixed-size assumption. -/
noncomputable section
namespace Branching.Program.ClockEntropy.EqualMarginal
open Finset Real Ordered History Model
open scoped Classical
open Clock
variable {n p : ℕ} {K δ q s h r a : ℝ} {M : Model n p}

structure Law (M : Model n p) where
  weight : Finset (Fin n) → ℝ
  nn : ∀ D ∈ M.U.powerset, 0 ≤ weight D
  mass : ∑ D ∈ M.U.powerset, weight D = 1
  t : ℝ
  tp : 0 < t
  un : 0 < M.U.card
  common : ∀ k ∈ M.U, ∑ D ∈ M.U.powerset, (if k ∈ D then weight D else 0) = t

namespace Law
variable (μ : Law M)
def avg (f : Finset (Fin n) → ℝ) := ∑ D ∈ M.U.powerset, μ.weight D * f D
theorem mono {f g : Finset (Fin n) → ℝ} (h : ∀ D, f D ≤ g D) : μ.avg f ≤ μ.avg g :=
  sum_le_sum fun D hd ↦ mul_le_mul_of_nonneg_left (h D) (μ.nn D hd)
theorem const (c : ℝ) : μ.avg (fun _ ↦ c) = c := by rw [avg,← sum_mul,μ.mass,one_mul]
theorem minus' (f g : Finset (Fin n) → ℝ) :
    μ.avg (fun D ↦ f D - g D) = μ.avg f - μ.avg g := by simp [avg,mul_sub,sum_sub_distrib]
theorem plus' (f g : Finset (Fin n) → ℝ) :
    μ.avg (fun D ↦ f D + g D) = μ.avg f + μ.avg g := by simp [avg,mul_add,sum_add_distrib]
theorem times' (c : ℝ) (f : Finset (Fin n) → ℝ) :
    μ.avg (fun D ↦ c * f D) = c * μ.avg f := by
  rw [avg,avg,mul_sum]
  exact sum_congr rfl fun D _ ↦ mul_left_comm _ _ _
theorem retain (f : Fin n → ℝ) :
    μ.avg (fun D ↦ ∑ k ∈ D, f k) = μ.t * ∑ k ∈ M.U, f k := by
  calc
    _ = ∑ D ∈ M.U.powerset, ∑ k ∈ M.U, (if k ∈ D then μ.weight D else 0) * f k := by
      apply sum_congr rfl
      intro D hd
      have t : M.U.filter (fun k ↦ k ∈ D) = D := by
        ext k
        rw [mem_filter]
        exact ⟨And.right,fun e ↦ ⟨(mem_powerset.mp hd) e,e⟩⟩
      simp only [ite_mul,zero_mul,← sum_filter,t,mul_sum]
    _ = _ := by
      rw [sum_comm,mul_sum]
      apply sum_congr rfl
      intro k hk
      rw [← sum_mul,μ.common k hk]
def size := μ.t * M.U.card
theorem cardinal : μ.avg (fun D ↦ (D.card:ℝ)) = μ.size := by
  simpa [size] using μ.retain (fun _ ↦ 1)
theorem sp : 0 < μ.size := mul_pos μ.tp (by exact_mod_cast μ.un)
def H (s : ℝ) := μ.avg fun D ↦ M.clockH D.toList s
def L (s : ℝ) := μ.avg fun D ↦ M.clockSum D.toList s
def F (s : ℝ) := μ.H s / μ.size
def G (s : ℝ) := (μ.L s - μ.H s) / μ.size

theorem start (hs : 0 ≤ s) (bu : M.Budget K) :
    μ.size - 2*M.delta - 3*s*K*μ.size ≤ μ.H s := by
  have a : μ.avg (fun D ↦ (D.card:ℝ)-2*M.delta -
      3*s*(∑ k ∈ D, av M.X (fun x ↦ M.degree x k))) ≤ μ.H s := by
    apply μ.mono
    intro D
    have d := M.start_mask hs D.toList D.nodup_toList
    rw [length_toList,toList_toFinset,av_mul,av_sum] at d
    exact d
  rw [minus',minus',cardinal,const,times',retain,← av_sum] at a
  have y : av M.X (fun x ↦ ∑ k ∈ M.U, M.degree x k) ≤ K*M.U.card :=
    av_bound M.ne fun x hx ↦ (M.load_le x).trans (bu x hx)
  apply le_trans _ a
  apply sub_le_sub_left
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left y μ.tp.le)
    (by positivity : 0 ≤ 3*s)).trans_eq
  unfold size
  ring

theorem step (hs : 0 ≤ s) (hr : 0 ≤ r) (hh : 0 ≤ h) (ha : 1/2 ≤ a)
    (hu : a < 1) :
    (1-2*(h*r))*μ.F s - (1/log 2)*((2+s*r)*exp (-(s*r))) -
      (2*(h*r)+a/(1-a))*μ.G s - 2*((16/log 2)*(1-a)) ≤ μ.F (s+h) := by
  have z := μ.mono fun D ↦ M.fine_clock_step D.toList D.nodup_toList hs hr hh ha hu
  simp only [minus',plus',times',length_toList,cardinal] at z
  change μ.H s - μ.H (s+h) ≤ a/(1-a)*(μ.L s - μ.H s) + 2*(h*r)*μ.L s +
    ((1/log 2)*((2+s*r)*exp (-(s*r))) + 2*((16/log 2)*(1-a)))*μ.size at z
  have hz := μ.sp
  unfold F G
  apply (mul_le_mul_iff_left₀ hz).mp
  rw [sub_mul,sub_mul,sub_mul,mul_assoc,mul_assoc (2*(h*r)+a/(1-a)),div_mul_cancel₀ _ hz.ne',
      div_mul_cancel₀ _ hz.ne',div_mul_cancel₀ _ hz.ne']
  linarith

variable (P : Mesh K δ)
theorem advance_grid
    (hq : 0 < q) (qu : q ≤ 1/2) (small : (2+32/log 2)*q ≤ P.w/128)
    (i : ℕ) (hi : i < P.m) (g : μ.G (instant K i) ≤ q^2)
    (prev : exp (-((speed i)^2)) ≤ μ.F (instant K i)) :
    exp (-((speed (i+1))^2)) ≤ μ.F (instant K (i+1)) := by
  let v := speed i
  let s := instant K i
  let h := s/(v^2*(v+8))
  let r := (v^2+v)/s
  have big : 4096 ≤ v := speed_hi i
  have ps : 0 < s := P.pos i
  have pv : 0 < v := by linarith
  have ph : 0 ≤ h := by unfold h; positivity
  have pr : 0 ≤ r := by unfold r; positivity
  have e := μ.step ps.le pr ph (show 1/2 ≤ 1-q by linarith) (by linarith)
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

theorem grid_envelope
    (hq : 0 < q) (qu : q ≤ 1/2) (small : (2+32/log 2)*q ≤ P.w/128)
    (bu : M.Budget K) (low : 8*M.delta ≤ μ.size)
    (g : ∀ i ∈ P.grid, μ.G (instant K i) ≤ q^2) :
    (∀ j ≤ P.m, exp (-((speed j)^2)) ≤ μ.F (instant K j)) ∧ P.w ≤ μ.F (instant K P.m) := by
  have z := μ.start (P.pos 0).le bu
  have h : 0 < μ.size := μ.sp
  have b : 1/2 ≤ μ.F (instant K 0) := by
    rw [F,le_div_iff₀ h]
    linarith [mul_le_mul_of_nonneg_right P.initial h.le]
  have each (j : ℕ) (hj : j ≤ P.m) : exp (-((speed j)^2)) ≤ μ.F (instant K j) := by
    induction j with
    | zero => exact le_trans (exp_le_exp.mpr (by rw [speed]; norm_num : -((speed 0)^2) ≤ -64)) (small_start.trans b)
    | succ i ih =>
      exact μ.advance_grid P hq qu small i hj
        (g i (mem_range.mpr (by omega))) (ih (by omega))
  refine ⟨each,?_⟩
  have h := P.cap P.m le_rfl
  have d := pow_le_pow_left₀ (by linarith [speed_hi P.m] : 0 ≤ speed P.m) h 2
  exact le_trans (exp_le_exp.mpr (by linarith [_root_.sq_nonneg (P.B:ℝ)] :
    -(8*(P.B:ℝ)^2) ≤ -((speed P.m)^2))) (each P.m le_rfl)

theorem entropy_grid (hq : 0 < q) (qu : q ≤ 1/2) (small : 66*q ≤ P.w/128)
    (bu : M.Budget K) (low : 8*M.delta ≤ μ.size) (g : ∀ i ∈ P.grid, μ.G (instant K i) ≤ q^2) :
    (∀ j ≤ P.m, exp (-((speed j)^2)) ≤ μ.F (instant K j)) ∧ P.w ≤ μ.F (instant K P.m) := by
  have z := Strong.half_two
  have c : 32/log 2 ≤ 64 := (div_le_iff₀ (by linarith : 0 < log 2)).mpr (by linarith)
  exact μ.grid_envelope P hq qu ((mul_le_mul_of_nonneg_right (by linarith : 2+32/log 2 ≤ 66)
    hq.le).trans small) bu low g
end Law
end Branching.Program.ClockEntropy.EqualMarginal
end
