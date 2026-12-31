import EntropyWindow

/-! Explicit two-sided geometric tolerances for the doubling schedule. -/
noncomputable section
namespace Branching.Program.Protection.Schedule
open Real

/-- Geometric weight at distance i from an endpoint of the schedule. -/
def decay (i : ℕ) : ℝ := (7/8:ℝ)^i

/-- Tolerance determined by distances to both endpoints. -/
def tol (i k : ℕ) := (decay i+decay (k-i))/2^28

/-- Allowed logarithmic loss after i doublings. -/
def lossBudget (i k : ℕ) := 2^144*(4:ℝ)^i*(1+(1-decay i+decay (k-i))/4)

/-- Cumulative log-density interval available after i doublings. -/
def width (i k : ℕ) := 2^264*(4:ℝ)^i/decay (k-i)^4

variable (i k : ℕ)

/-- The geometric weight is positive and at most one. -/
theorem dec (i : ℕ) : 0 < decay i ∧ decay i ≤ 1 :=
  ⟨by unfold decay; positivity,pow_le_one₀ (by norm_num) (by norm_num)⟩

set_option maxHeartbeats 1500000 in
/-- The loss budget is between two constant multiples of the geometric scale. -/
theorem limits : 2^144*(4:ℝ)^i ≤ lossBudget i k ∧ lossBudget i k ≤ 2^145*(4:ℝ)^i := by
  have h := dec i
  have g := dec (k-i)
  have e : 1 ≤ 1+(1-decay i+decay (k-i))/4 ∧
      1+(1-decay i+decay (k-i))/4 ≤ 2 := by constructor <;> linarith
  unfold lossBudget
  exact ⟨le_mul_of_one_le_right (by positivity) e.1,
    (mul_le_mul_of_nonneg_left e.2 (by positivity)).trans_eq (by ring)⟩

set_option maxHeartbeats 1500000 in
/-- Every pair of budgets meets the conditions for a single doubling. -/
theorem window : Window (tol i k) (lossBudget i k) := by
  obtain ⟨q,p⟩ := dec i
  obtain ⟨a,b⟩ := dec (k-i)
  have e := (limits i k).1
  have z : 0 < lossBudget i k := lt_of_lt_of_le (by positivity) e
  refine ⟨by unfold tol; positivity,by unfold tol; linarith,z,?_⟩
  have h : 1 ≤ decay i^4 * (4:ℝ)^i := by
    unfold decay
    rw [← pow_mul,mul_comm i, pow_mul,← mul_pow]
    exact one_le_pow₀ (by norm_num)
  have r : decay i/2^28 ≤ tol i k := by unfold tol; linarith
  apply le_trans _ (mul_le_mul (pow_le_pow_left₀ (by positivity) r 4) e
    (by positivity) (by positivity))
  linarith only [h]

set_option maxHeartbeats 1500000 in
/-- The next loss budget absorbs one doubling at the current tolerance. -/
theorem progress (less : i < k) :
    4*lossBudget i k*(1+8192*tol i k) ≤ lossBudget (i+1) k := by
  have g : decay (i+1) = decay i*(7/8) := pow_succ _ _
  have b : decay (k-i) = decay (k-(i+1))*(7/8) := by
    conv_lhs => rw [show k-i=k-(i+1)+1 by omega]
    exact pow_succ _ _
  have t : 0 < tol i k := (window i k).pos
  have h := mul_le_mul_of_nonneg_right (limits i k).2 t.le
  unfold lossBudget tol at h ⊢
  rw [g,b,pow_succ (4:ℝ)]
  rw [b] at h
  have e := mul_pos (show 0 < (4:ℝ)^i by positivity) (dec i).1
  have j := mul_pos (show 0 < (4:ℝ)^i by positivity) (dec (k-(i+1))).1
  linarith only [e,j,h]

set_option maxHeartbeats 1500000 in
/-- The increment in width pays for one doubling. -/
theorem space (less : i < k) :
    width i k + 32*lossBudget i k / (tol i k)^4 ≤ width (i+1) k := by
  have e := (limits i k).2
  have a := (dec i).1
  have q := (dec (k-i)).1
  have p := (dec (k-(i+1))).1
  have x : 32*lossBudget i k / (tol i k)^4 ≤ width i k := by
    have j : decay (k-i)/2^28 ≤ tol i k := by unfold tol; linarith
    apply le_trans (div_le_div_of_nonneg_left
      (show 0 ≤ 32*lossBudget i k from mul_nonneg (by norm_num) (window i k).base.le)
      (by positivity) (pow_le_pow_left₀ (by positivity) j 4))
    unfold width
    field_simp
    linarith only [e, show 0 < (4:ℝ)^i by positivity]
  have b : decay (k-i) = decay (k-(i+1))*(7/8) := by
    conv_lhs => rw [show k-i=k-(i+1)+1 by omega]
    exact pow_succ _ _
  apply (add_le_add le_rfl x).trans
  unfold width
  rw [b,pow_succ (4:ℝ)]
  field_simp
  norm_num

/-- Each cumulative width is positive. -/
theorem width_pos : 0 < width i k := by
  have := (dec (k-i)).1
  unfold width
  positivity

/-- At the last doubling the reverse geometric weight equals one. -/
theorem finish : width k k = 2^264*(4:ℝ)^k := by simp [width,decay]

set_option maxHeartbeats 1500000 in
/-- Round a real scale up to a power of two within a factor of two. -/
theorem choose {x : ℝ} (hx : 1 ≤ x) : ∃ k : ℕ, x ≤ (2:ℝ)^k ∧ (2:ℝ)^k ≤ 2*x := by
  have ex : ∃ k : ℕ, x ≤ (2:ℝ)^k := by
    obtain ⟨k,hk⟩ := exists_nat_gt x
    exact ⟨k,hk.le.trans (by exact_mod_cast (Nat.lt_two_pow_self (n:=k)).le)⟩
  refine ⟨Nat.find ex,Nat.find_spec ex,?_⟩
  have h (k) (hk : k < Nat.find ex) : (2:ℝ)^k < x := lt_of_not_ge (Nat.find_min ex hk)
  generalize g : Nat.find ex = i at h ⊢
  cases i with
  | zero => norm_num; linarith
  | succ k => rw [pow_succ]; linarith [h k (by omega)]
end Branching.Program.Protection.Schedule
end
