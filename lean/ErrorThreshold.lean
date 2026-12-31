import PrefixErrorRates
import WitnessLowerBound

/-! The linear bound holds eventually exactly for an exponential error budget. -/

noncomputable section
namespace Branching.Program.Example
open TraceBias Family Family.Canonical Witness Filter Real
open scoped Classical
attribute [local instance] Canonical.irr Canonical.charTwo

/-- A uniform lower bound for one target over all graphs and all positive subsets. -/
def linearCost (K : ℝ) (b : Bool) (ε : ℕ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ (Q : Type) [Fintype Q]
    (G : Graph (Fin n) Q) (ρ : Q → ℕ), (∀ i l j, G.edge i l j → ρ j < ρ i) →
    ((events (fun x ↦ G.Short ⌊K*n⌋₊ x ∧ quartic n x ≠ b)).card : ℝ) ≤ ε n * 2^n →
    ∀ L : Finset (Bits (Fin n)), L.Nonempty →
    (∀ x ∈ L, quartic n x = b ∧ G.Short ⌊K*n⌋₊ x) →
    c*n ≤ logb 2 (Fintype.card Q) + deficit n L.card

private theorem log_budget (ε : ℝ) (he : 0 < ε) (n : ℕ) :
    logb 2 (ε * 2^n) = (n:ℝ) - logb 2 (1/ε) := by
  rw [logb_mul he.ne' (by positivity),logb_div one_ne_zero he.ne',
    logb_pow,logb_self_eq_one (by norm_num : (1:ℝ) < 2),logb_one]
  ring

/-- The right side is strict positivity of the lower limit, also for oscillating budgets. -/
theorem criterion (K : ℝ) (hK : 1 ≤ K) (b : Bool) (ε : ℕ → ℝ)
    (pos : ∀ᶠ n in atTop, 0 < ε n ∧ ε n ≤ 1) :
    linearCost K b ε ↔ ∃ η : ℝ, 0 < η ∧
      ∀ᶠ n : ℕ in atTop, η ≤ logb 2 (1/ε n)/n := by
  have h2 : (1:ℝ) < 2 := by norm_num
  constructor
  · rintro ⟨c,hc,bound⟩
    let η := min (c/4) (1/2)
    have hp : 0 < η := by unfold η; positivity
    refine ⟨η,hp,?_⟩
    filter_upwards [bound,pos,prefix_family,eventually_ge_atTop 1,
      tendsto_natCast_atTop_atTop.eventually
        (logarithmic_space (4/(c/2)) (10/(c/2)) (by norm_num : (0:ℝ) < 1))]
      with n cost pe build hn lg
    have pn : 0 < (n:ℝ) := by exact_mod_cast hn
    rw [le_div_iff₀ pn]
    by_contra! slow
    let r := ⌈η*n⌉₊
    have hr : r ≤ n := Nat.ceil_le.mpr (mul_le_of_le_one_left pn.le
      ((min_le_right _ _).trans (by norm_num)))
    have small : (r:ℝ) < η*n+1 := Nat.ceil_lt_add_one (by positivity)
    obtain ⟨Q,fq,G,ρ,dag,sz,_,err,L,ne,good,df⟩ := build r hr b
    have card : 0 < (Fintype.card Q : ℝ) := by
      let : Nonempty Q := ⟨G.source⟩
      exact_mod_cast Fintype.card_pos
    have cap : (Fintype.card Q:ℝ) ≤ (2:ℝ)^5 * (n:ℝ)^4 := by
      rw [show (2:ℝ)^5 = 32 by norm_num]
      exact_mod_cast sz
    have g := logb_le_logb_of_le h2 card cap
    rw [logb_mul (by positivity) (by positivity),logb_pow,logb_pow,
      logb_self_eq_one h2] at g
    push_cast at g
    have sub : events (fun x ↦ G.Short ⌊K*n⌋₊ x ∧ quartic n x ≠ b) ⊆
        events (fun x ↦ G.Accepts x ∧ quartic n x ≠ b) := by
      intro x hx
      simp only [events,Finset.mem_filter,Finset.mem_univ,true_and] at hx ⊢
      obtain ⟨⟨w,d,a,_⟩,e⟩ := hx
      exact ⟨⟨w,d,a⟩,e⟩
    have h := cost Q G ρ dag (by
      refine le_trans (Nat.cast_le.mpr ((Finset.card_le_card sub).trans err)) ?_
      push_cast
      rw [← logb_le_logb h2 (by positivity) (mul_pos pe.1 (by positivity)),
        log_budget _ pe.1,logb_pow,logb_self_eq_one h2,Nat.cast_sub hr]
      linarith [show η*n ≤ (r:ℝ) from Nat.le_ceil _]) L ne (by
        intro x hx
        obtain ⟨f,w,d,a,len⟩ := good x hx
        exact ⟨f,w,d,a,len.trans (hr.trans (Nat.le_floor
          (le_mul_of_one_le_left pn.le hK)))⟩)
    have cross : η*n ≤ c/4*n := mul_le_mul_of_nonneg_right (min_le_left _ _) pn.le
    have weak : 4*logb 2 n + 10 ≤ c/2*n := by
      rw [Real.rpow_one,div_mul_eq_mul_div,← add_div] at lg
      exact (div_le_iff₀ (by positivity)).mp lg |>.trans_eq (mul_comm _ _)
    linarith [mul_pos hc pn]
  · rintro ⟨η,hη,budget⟩
    obtain ⟨c,hc,n₀,h⟩ := linearDeadline K η hη
    refine ⟨c,hc,?_⟩
    filter_upwards [budget,pos,eventually_ge_atTop n₀,eventually_ge_atTop 1]
      with n low pe hn hn'
    have pn : 0 < (n:ℝ) := by exact_mod_cast hn'
    have inc := (le_div_iff₀ pn).mp low
    intro Q fq G _ _ err L ne good
    have card : 0 < (Fintype.card Q : ℝ) := by
      let : Nonempty Q := ⟨G.source⟩
      exact_mod_cast Fintype.card_pos
    have kp : 0 < K := by linarith
    refine h n hn Q G b _ ⌊K*n⌋₊ (le_of_eq (rpow_logb (by norm_num) h2.ne' card).symm)
      (Nat.floor_le (by positivity)) (err.trans ?_) L ne good
    rw [← logb_le_logb h2 (mul_pos pe.1 (by positivity)) (by positivity),log_budget _ pe.1,
      logb_rpow (by norm_num) h2.ne']
    linarith

end Branching.Program.Example
end
