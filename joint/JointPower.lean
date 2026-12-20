import JointTime

/-! Closed form of the window and stretched-exponential exceptional fractions. -/
noncomputable section
namespace Branching.Program.Paper.Joint
open TraceBias Witness Family.Canonical Time Real Filter
open scoped Classical

variable {N : ℕ} {Q : Type} [Fintype Q]

theorem window_eq {x : ℝ} (h : 1 ≤ log x) :
    window pace x = exp ((log x)^((2:ℝ)^160)⁻¹) := by
  have hp : 0 < log x := by linarith
  have a : pace x ^ 160 = log (log x) := by
    simpa [pace] using rpow_inv_natCast_pow (log_nonneg h) (by decide : (160:ℕ) ≠ 0)
  rw [window,div_pow,a,rpow_def_of_pos hp,div_eq_mul_inv]

theorem small_window {β : ℝ} (hb : 0 < β) :
    ∀ᶠ x : ℝ in atTop, window pace x ≤ x^β := by
  have ll := tendsto_log_atTop.comp tendsto_log_atTop
  filter_upwards [eventually_gt_atTop 0,tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    ll.eventually (eventually_ge_atTop (-2*log β))] with x xp lx high
  have lp : 0 < log x := by linarith
  change -2 * log β ≤ log (log x) at high
  have non := log_nonneg lx
  have a : pace x ^ 160 = log (log x) := by
    simpa [pace] using rpow_inv_natCast_pow non (by decide : (160:ℕ) ≠ 0)
  rw [window,div_pow,a,rpow_def_of_pos xp,exp_le_exp,← log_le_log_iff (exp_pos _)
    (mul_pos lp hb),log_exp,log_mul lp.ne' hb.ne']
  have two : (2:ℝ) ≤ 2^160 := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by decide : 1 ≤ 160)
  have h := div_le_div_of_nonneg_left non (by norm_num : (0:ℝ)<2) two
  linarith

private theorem poly_space {C : ℝ} (n : 1 ≤ N)
    (v : 1 ≤ Fintype.card Q) (poly : (Fintype.card Q:ℝ) ≤ (N:ℝ)^C) :
    0 ≤ C * logb 2 N ∧ (Fintype.card Q:ℝ) ≤ (2:ℝ)^(C * logb 2 N) := by
  have u : (1:ℝ) ≤ N := by exact_mod_cast n
  have a : (1:ℝ) ≤ Fintype.card Q := by exact_mod_cast v
  have p : 0 < (N:ℝ)^C := by positivity
  rw [← logb_rpow_eq_mul_logb_of_pos (by linarith : 0 < (N:ℝ)),
    rpow_logb (by norm_num) (by norm_num) p]
  exact ⟨logb_nonneg (by norm_num) (a.trans poly),poly⟩

theorem power_count160 (η : ℝ) (pos : 0 < η) {γ : ℝ} (g : γ < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ {T : ℕ} {Q : Type} [Fintype Q] (G : Graph (Fin n) Q)
      (b : Bool) (S : ℝ), (T:ℝ) < atRate pace n → 0 ≤ S → (Fintype.card Q : ℝ) ≤ (2:ℝ)^S →
      ((events (fun x ↦ G.Short T x ∧ quartic n x ≠ b)).card : ℝ) ≤ (2:ℝ)^((1-η)*n) →
      ∀ L : Finset (Bits (Fin n)), (∀ x ∈ L, quartic n x = b ∧ G.Short T x) →
      (L.card:ℝ) < (2:ℝ)^((n:ℝ) - (n:ℝ)^γ + S + 2) := by
  filter_upwards [sharp_count limit η pos,eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually (small_window (sub_pos.mpr g))]
    with n upper hn le
  intro T Q fq G b S short hs size err L one
  apply (upper G b S short hs size err L one).trans_le
  apply rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
  have h : 0 < (n:ℝ) := by exact_mod_cast hn
  have w : 0 < window pace n := exp_pos _
  rw [rpow_sub h,rpow_one] at le
  have k := (le_div_iff₀ w).mpr (by
    rw [mul_comm]; exact (le_div_iff₀ (by positivity : 0 < (n:ℝ)^γ)).mp le :
      (n:ℝ)^γ * window pace n ≤ n)
  linarith

/-- Conditional version including programs with short errors. -/
theorem power_fraction160 (η C α : ℝ) (pos : 0 < η) (lo : 0 < α) (hi : α < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ {T : ℕ} {Q : Type} [Fintype Q] (G : Graph (Fin n) Q) (b : Bool),
      (T:ℝ) < atRate pace n → (Fintype.card Q:ℝ) ≤ (n:ℝ)^C →
      ((events (fun x ↦ G.Short T x ∧ quartic n x ≠ b)).card : ℝ) ≤ (2:ℝ)^((1-η)*n) →
      (fiber n b).Nonempty ∧
      ((quick G b T).card:ℝ) / (fiber n b).card < (2:ℝ)^(-((n:ℝ)^α)) := by
  let γ := (1+α)/2
  have y : 0 < γ := by unfold γ; linarith
  have h : γ < 1 := by unfold γ; linarith
  have z : 0 < γ-α := by unfold γ; linarith
  filter_upwards [eventually_ge_atTop 1,power_count160 η pos h,dense_fibers,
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

theorem power_every160 (C α : ℝ) (lo : 0 < α) (hi : α < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ (Q : Type) [Fintype Q] (G : Graph (Fin n) Q) (b : Bool),
      (Fintype.card Q:ℝ) ≤ (n:ℝ)^C → (∀ x, G.Accepts x ↔ quartic n x = b) →
      (fiber n b).Nonempty ∧
      ∀ u : ℝ, u ≤ atRate pace n →
        ((exceptions G b u).card:ℝ) / (fiber n b).card < (2:ℝ)^(-((n:ℝ)^α)) := by
  filter_upwards [eventually_ge_atTop 1,power_fraction160 1 C α (by norm_num) lo hi,
    (limit.comp tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop 0)]
    with n hn frac pos
  intro Q fq G b poly exactOn
  change 0 < pace n at pos
  have p : 0 < atRate pace n := by unfold atRate; positivity
  let T := ⌈atRate pace n⌉₊-1
  obtain ⟨below,cut⟩ := strict_integer p
  have err : ((events (fun x ↦ G.Short T x ∧ quartic n x ≠ b)).card:ℝ) ≤
      (2:ℝ)^((1-(1:ℝ))*n) := by
    have empty : events (fun x ↦ G.Short T x ∧ quartic n x ≠ b) = ∅ := by
      ext x
      simp only [events,Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,
        iff_false]
      rintro ⟨⟨w,path,ok,_⟩,bad⟩
      exact bad ((exactOn x).mp ⟨w,path,ok⟩)
    rw [empty,Finset.card_empty,Nat.cast_zero]
    positivity
  obtain ⟨ne,bd⟩ := frac G b below poly err
  refine ⟨ne,?_⟩
  intro u le
  have sub : exceptions G b u ⊆ quick G b T := by
    intro x h
    simp only [exceptions,quick,events,Finset.mem_filter,Finset.mem_univ,true_and] at h ⊢
    refine ⟨h.1,?_⟩
    by_contra bad
    apply h.2
    refine ⟨(exactOn x).mpr h.1,?_⟩
    intro w path ok
    exact le.trans (le_of_not_gt (fun lt ↦ bad ⟨w,path,ok,(cut _).mp lt⟩))
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Finset.card_le_card sub)) (Nat.cast_nonneg _)) bd

end Branching.Program.Paper.Joint
end
