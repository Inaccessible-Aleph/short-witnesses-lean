import FiniteTower
import PaperGrowth

/-! Uniform inversion of the finite bounds. All three logarithms have base two. -/
noncomputable section
namespace Branching.Program.Paper.Time
open Real Filter AnonymousAudit
open scoped Topology

def third (x : ℝ) := logb 2 (logb 2 (logb 2 x))
def rate (x : ℝ) := √(third x)

private theorem two : (1 : ℝ) < 2 := by norm_num

theorem atInfinity : Tendsto third atTop atTop := by
  have l := tendsto_logb_atTop two
  exact l.comp (l.comp l)

private theorem logStep {x : ℝ} (pos : 0 < x) (n : ℕ) (h : x ≤ (2:ℝ)^n) :
    logb 2 x ≤ n := by
  have t := logb_le_logb_of_le two pos h
  rw [logb_pow,logb_self_eq_one two,mul_one] at t
  exact t

theorem invert {x : ℝ} (hx : 4 ≤ x) (k : ℕ)
    (bound : x ≤ ((2:ℝ)^(2^(2^k : ℕ) : ℕ))^2) : third x ≤ (k:ℝ)+1 := by
  have h1 : 2 ≤ logb 2 x := by
    have a := logb_le_logb_of_le two (show (0:ℝ) < 2^2 by norm_num)
      (show (2:ℝ)^2 ≤ x by norm_num; exact hx)
    rw [logb_pow,logb_self_eq_one two] at a
    norm_num at a
    exact a
  have h2 := logb_pos two (show 1 < logb 2 x by linarith)
  have u := logStep (by linarith : 0 < x) (2^((2^k : ℕ)+1)) (by
    rw [pow_succ, pow_mul]
    exact bound)
  have v := logStep (by linarith : 0 < logb 2 x) ((2^k : ℕ)+1) (by exact_mod_cast u)
  have w : ((2^k : ℕ)+1) ≤ 2^(k+1) := by
    have : 0 < (2:ℕ)^k := by positivity
    rw [pow_succ]
    omega
  have b := logStep h2 (k+1) (by exact_mod_cast (v.trans (Nat.cast_le.mpr w)))
  unfold third
  simpa using b

theorem tower_rate {x : ℝ} (hx : 4 ≤ x) {h : ℕ} (hp : 1 ≤ h)
    (bound : x ≤ (tower (1024*h*h) : ℝ)^2) : rate x ≤ 100*h := by
  have a := invert hx (5*(1024*h*h)+5) (by unfold tower at bound; push_cast at bound; exact bound)
  have p : (1:ℝ) ≤ h := by exact_mod_cast hp
  push_cast at a
  apply (sqrt_le_iff).2
  exact ⟨by positivity, by nlinarith⟩

theorem threshold (e : ℕ) :
    ∃ R : ℝ, ∀ x ≥ R, 4 ≤ x ∧ 200*(524288+(e:ℝ)) ≤ rate x := by
  obtain ⟨r,hr⟩ := eventually_atTop.mp
    (atInfinity.eventually (eventually_ge_atTop ((200*(524288+(e:ℝ)))^2)))
  refine ⟨max 4 r, fun x hx ↦ ⟨(le_max_left _ _).trans hx,?_⟩⟩
  have h := Real.sqrt_le_sqrt (hr x ((le_max_right _ _).trans hx))
  rwa [sqrt_sq (by positivity)] at h

end Branching.Program.Paper.Time
