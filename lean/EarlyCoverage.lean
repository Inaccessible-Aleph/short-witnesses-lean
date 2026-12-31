import FourthRootTime

/-! Joint and conditional tails at the fourth-root cutoff. -/
noncomputable section
namespace Branching.Program.SuperlinearTime.Early
open Branching.Program Branching.Program.Witness Branching.Program.Family.Canonical
open Branching.Program.Time Real Filter TraceBias CutoffEstimates
open scoped Classical
variable {N T : ℕ} {Q : Type} [Fintype Q] {η S : ℝ}

def window (a : ℝ → ℝ) (x : ℝ) := exp (a x)

theorem window_big {a : ℝ → ℝ} (grow : Tendsto a atTop atTop) :
    Tendsto (window a) atTop atTop := tendsto_exp_atTop.comp grow

theorem window_test {rateFn : ℝ → ℝ} {x z : ℝ} (big : (exp 1)^2 ≤ rateFn x)
    (high : window rateFn x ≤ z) :
    (√(√(rateFn x))/log (rateFn x)) / 4 ≤ fourthRate z := by
  have h := log_le_log (by unfold window; positivity) high
  unfold window at h
  rw [log_exp] at h
  have l : 0 ≤ rateFn x := (_root_.sq_nonneg _).trans big
  have e := sqrt_le_sqrt big
  rw [sqrt_sq (exp_pos _).le] at e
  have f := sqrt_le_sqrt h
  have g := compare_rate e (e.trans f) (by linarith [sqrt_nonneg (rateFn x)])
  unfold speedup at g
  rw [log_sqrt l,log_sqrt (l.trans h)] at g
  unfold fourthRate
  rw [div_div_eq_mul_div,div_div_eq_mul_div] at g
  have r (u v : ℝ) : u*2/v = 2*(u/v) := by ring
  rw [r,r] at g
  linarith only [g]

def atRate (a : ℝ → ℝ) (n : ℕ) := (n:ℝ) * (√(√(a n))/log (a n)) / 2^88

theorem sharp_count {rateFn : ℝ → ℝ} (grow : Tendsto rateFn atTop atTop) (η : ℝ) (pos : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ {T : ℕ} {Q : Type} [Fintype Q] (G : Graph (Fin n) Q)
      (b : Bool) (S : ℝ), (T:ℝ) < atRate rateFn n → 0 ≤ S → (Fintype.card Q : ℝ) ≤ (2:ℝ)^S →
      ((events (fun x ↦ G.Short T x ∧ quartic n x ≠ b)).card : ℝ) ≤ (2:ℝ)^((1-η)*n) →
      ∀ L : Finset (Fin n → Bool), (∀ x ∈ L, quartic n x = b ∧ G.Short T x) →
      (L.card:ℝ) < (2:ℝ)^((n:ℝ) - (n:ℝ)/window rateFn n + S + 2) := by
  obtain ⟨r,hr⟩ := ramp_lower_bound η pos
  filter_upwards [eventually_ge_atTop 5,
    ((window_big grow).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop r),
    (grow.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop ((exp 1)^2))]
    with n hn big nn
  intro T Q fq G b S short hs sz err L one
  rcases L.eq_empty_or_nonempty with e|ne
  · rw [e,Finset.card_empty,Nat.cast_zero]
    positivity
  have ly : (0:ℝ) < L.card := by exact_mod_cast Finset.card_pos.mpr ne
  rw [← logb_lt_iff_lt_rpow (by norm_num : (1:ℝ)<2) ly]
  by_contra! bad
  have h : S + deficit n L.card + 2 ≤ (n:ℝ)/window rateFn n := by unfold deficit; linarith
  have d := deficit_nonneg L ne
  have le : window rateFn n ≤ scale n S L.card := by
    apply (le_div_iff₀ (by positivity : 0 < S + deficit n L.card + 2)).mpr
    rw [mul_comm]
    exact (le_div_iff₀ (by unfold window; positivity : 0 < window rateFn n)).mp h
  have low := hr G b S hn hs sz err L ne one (le_trans big le)
  have a := mul_le_mul_of_nonneg_left (window_test (rateFn := rateFn) nn le)
    (Nat.cast_nonneg (α:=ℝ) n)
  unfold atRate at short
  linarith

/-- Conditional on either target fiber, without assuming completeness. -/
theorem sharp_fraction {rateFn : ℝ → ℝ} (grow : Tendsto rateFn atTop atTop) (η : ℝ) (pos : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ {T : ℕ} {Q : Type} [Fintype Q] (G : Graph (Fin n) Q)
      (b : Bool) (S : ℝ), (T:ℝ) < atRate rateFn n → 0 ≤ S → (Fintype.card Q : ℝ) ≤ (2:ℝ)^S →
      ((events (fun x ↦ G.Short T x ∧ quartic n x ≠ b)).card : ℝ) ≤ (2:ℝ)^((1-η)*n) →
      (fiber n b).Nonempty ∧
      ((quick G b T).card:ℝ) / (fiber n b).card < (2:ℝ)^(S + 6 - (n:ℝ)/window rateFn n) := by
  filter_upwards [sharp_count grow η pos,dense_fibers] with n bd den
  intro T Q fq G b S short hs sz err
  obtain ⟨ne,_,lb⟩ := den b
  have v := bd G b S short hs sz err (quick G b T) (fun x hx ↦ by
    simpa only [quick,events,Finset.mem_filter,Finset.mem_univ,true_and] using hx)
  refine ⟨ne,(div_lt_iff₀ (by exact_mod_cast Finset.card_pos.mpr ne :
    (0:ℝ)<(fiber n b).card)).mpr ?_⟩
  apply v.trans_le
  rw [show (n:ℝ) - (n:ℝ) / window rateFn n + S + 2 =
          (S + 6 - (n:ℝ)/window rateFn n) + ((n:ℝ)-4) by ring,
    rpow_add (by norm_num : (0:ℝ)<2)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [rpow_sub (by norm_num : (0:ℝ)<2), rpow_natCast]
  norm_num
  exact lb



theorem rate_bound {a : ℝ → ℝ} (grow : Tendsto a atTop atTop) (η : ℝ) (pos : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ {T : ℕ} {Q : Type} [Fintype Q] (G : Graph (Fin n) Q)
      (b : Bool) (S : ℝ), (T:ℝ) < atRate a n → (Fintype.card Q : ℝ) ≤ (2:ℝ)^S →
      ((events (fun x ↦ G.Short T x ∧ quartic n x ≠ b)).card : ℝ) ≤ (2:ℝ)^((1-η)*n) →
      (fiber n b).Nonempty ∧
      ((quick G b T).card:ℝ) / (2:ℝ)^n < (2:ℝ)^(S + 2 - (n:ℝ)/window a n) ∧
      ((quick G b T).card:ℝ) / (fiber n b).card < (2:ℝ)^(S + 6 - (n:ℝ)/window a n) := by
  filter_upwards [sharp_count grow η pos,sharp_fraction grow η pos] with n count fraction
  intro T Q fq G b S short size err
  have hs := nonnegativeSpace G size
  obtain ⟨ne,frac⟩ := fraction G b S short hs size err
  refine ⟨ne,?_,frac⟩
  have c := count G b S short hs size err (quick G b T) (fun x hx ↦ by
    simpa only [quick,events,Finset.mem_filter,Finset.mem_univ,true_and] using hx)
  apply (div_lt_iff₀ (by positivity : (0:ℝ)<2^n)).mpr
  rw [← rpow_natCast,← rpow_add (by norm_num : (0:ℝ)<2),
    show S + 2 - (n:ℝ)/window a n + n = n - (n:ℝ)/window a n + S + 2 by ring]
  exact c


private theorem poly_space {C : ℝ} (n : 1 ≤ N)
    (v : 1 ≤ Fintype.card Q) (poly : (Fintype.card Q:ℝ) ≤ (N:ℝ)^C) :
    0 ≤ C * logb 2 N ∧ (Fintype.card Q:ℝ) ≤ (2:ℝ)^(C * logb 2 N) := by
  have u : (1:ℝ) ≤ N := by exact_mod_cast n
  have a : (1:ℝ) ≤ Fintype.card Q := by exact_mod_cast v
  have p : 0 < (N:ℝ)^C := by positivity
  rw [← logb_rpow_eq_mul_logb_of_pos (by linarith : 0 < (N:ℝ)),
    rpow_logb (by norm_num) (by norm_num) p]
  exact ⟨logb_nonneg (by norm_num) (a.trans poly),poly⟩


def exponent (γ x : ℝ) := (1-γ)*log x

theorem power_count (η : ℝ) (pos : 0 < η) {γ : ℝ} (g : γ < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ {T : ℕ} {Q : Type} [Fintype Q] (G : Graph (Fin n) Q)
      (b : Bool) (S : ℝ), (T:ℝ) < atRate (exponent γ) n → 0 ≤ S → (Fintype.card Q : ℝ) ≤ (2:ℝ)^S →
      ((events (fun x ↦ G.Short T x ∧ quartic n x ≠ b)).card : ℝ) ≤ (2:ℝ)^((1-η)*n) →
      ∀ L : Finset (Bits (Fin n)), (∀ x ∈ L, quartic n x = b ∧ G.Short T x) →
      (L.card:ℝ) < (2:ℝ)^((n:ℝ) - (n:ℝ)^γ + S + 2) := by
  have grow : Tendsto (exponent γ) atTop atTop := tendsto_log_atTop.const_mul_atTop (sub_pos.mpr g)
  filter_upwards [sharp_count grow η pos,eventually_ge_atTop 1] with n bound hn
  intro T Q fq G b S short hs size err L one
  have f := bound G b S short hs size err L one
  have h : 0 < (n:ℝ) := by exact_mod_cast hn
  have e : window (exponent γ) n = (n:ℝ)^(1-γ) := by
    rw [window,exponent,rpow_def_of_pos h,mul_comm]
  rw [e,rpow_sub h,rpow_one,div_div_cancel₀ h.ne'] at f
  exact f

theorem power_fraction (η C α : ℝ) (pos : 0 < η) (lo : 0 < α) (hi : α < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ {T : ℕ} {Q : Type} [Fintype Q] (G : Graph (Fin n) Q) (b : Bool),
      (T:ℝ) < atRate (exponent ((1+α)/2)) n → (Fintype.card Q:ℝ) ≤ (n:ℝ)^C →
      ((events (fun x ↦ G.Short T x ∧ quartic n x ≠ b)).card : ℝ) ≤ (2:ℝ)^((1-η)*n) →
      (fiber n b).Nonempty ∧
      ((quick G b T).card:ℝ) / (fiber n b).card < (2:ℝ)^(-((n:ℝ)^α)) := by
  let γ := (1+α)/2
  have y : 0 < γ := by unfold γ; linarith
  have h : γ < 1 := by unfold γ; linarith
  have z : 0 < γ-α := by unfold γ; linarith
  filter_upwards [eventually_ge_atTop 1,power_count η pos h,dense_fibers,
    tendsto_natCast_atTop_atTop.eventually (logarithmic_space (2*C) 12 y),
    ((tendsto_rpow_atTop z).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 2)]
    with n hn bounded den lg big
  intro T Q fq G b short poly err
  obtain ⟨ne,_,dens⟩ := den b
  obtain ⟨hs,sz⟩ := poly_space hn (Fintype.card_pos_iff.mpr ⟨G.source⟩) poly
  have v := bounded G b _ short hs sz err (quick G b T) (fun x hx ↦ by
    simpa only [quick,events,Finset.mem_filter,Finset.mem_univ,true_and] using hx)
  have n₀ : 0 < (n:ℝ) := by exact_mod_cast hn
  exact ⟨ne,fractional n₀ (Finset.card_pos.mpr ne) dens v (by linarith) big⟩


end Branching.Program.SuperlinearTime.Early
end
