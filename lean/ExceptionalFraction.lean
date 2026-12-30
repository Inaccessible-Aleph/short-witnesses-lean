import SuperlinearTime
noncomputable section
namespace Branching.Program.SuperlinearTime
open Branching.Program Branching.Program.Witness Branching.Program.Family.Canonical
open Branching.Program Branching.Program.Time Branching.Program.Strong
open Real Filter CutoffEstimates TraceBias
open scoped Classical

variable {N T H m D p E : ℕ} {Q : Type} [Fintype Q] {η S : ℝ}

/-- At parameter y the certificate threshold scales as sqrt(y)/log y. -/
def window (rateFn : ℝ → ℝ) (x : ℝ) := exp (exp (rateFn x / 4))

theorem window_big {rateFn : ℝ → ℝ} (grow : Tendsto rateFn atTop atTop) :
    Tendsto (window rateFn) atTop atTop :=
  tendsto_exp_atTop.comp (tendsto_exp_atTop.comp
    (grow.atTop_div_const (by norm_num : (0:ℝ)<4)))

theorem window_test {rateFn : ℝ → ℝ} {x z : ℝ} (big : 4*exp 1 ≤ rateFn x)
    (high : window rateFn x ≤ z) :
    speedup (rateFn x) / 4 ≤ pace z := by
  have h := log_le_log (by unfold window; positivity) high
  unfold window at h
  rw [log_exp] at h
  have g := log_le_log (exp_pos _) h
  rw [log_exp] at g
  exact compare_rate (by linarith [exp_pos 1]) (by unfold ll; linarith) g

def atRate (rateFn : ℝ → ℝ) (n : ℕ) := (n:ℝ) * speedup (rateFn n) / 140737488355328

theorem sharp_count {rateFn : ℝ → ℝ} (grow : Tendsto rateFn atTop atTop) (η : ℝ) (pos : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ {T : ℕ} {Q : Type} [Fintype Q] (G : Graph (Fin n) Q)
      (b : Bool) (S : ℝ), (T:ℝ) < atRate rateFn n → 0 ≤ S → (Fintype.card Q : ℝ) ≤ (2:ℝ)^S →
      ((events (fun x ↦ G.Short T x ∧ quartic n x ≠ b)).card : ℝ) ≤ (2:ℝ)^((1-η)*n) →
      ∀ L : Finset (Fin n → Bool), (∀ x ∈ L, quartic n x = b ∧ G.Short T x) →
      (L.card:ℝ) < (2:ℝ)^((n:ℝ) - (n:ℝ)/window rateFn n + S + 2) := by
  obtain ⟨r,hr⟩ := time_lower_bound η pos
  filter_upwards [eventually_ge_atTop 5,
    ((window_big grow).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop r),
    (grow.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (4*exp 1))]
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

/-- An explicit exceptional fraction for all compatible accepting walks in exact graphs.
Applies both to the earlier cutoff and to the larger cutoff below. -/
theorem sharp_every {rateFn : ℝ → ℝ} (grow : Tendsto rateFn atTop atTop) :
    ∀ᶠ n : ℕ in atTop, ∀ (Q : Type) [Fintype Q] (G : Graph (Fin n) Q) (b : Bool) (S : ℝ),
      0 ≤ S → (Fintype.card Q:ℝ) ≤ (2:ℝ)^S →
      (∀ x, G.Accepts x ↔ quartic n x = b) →
      (fiber n b).Nonempty ∧
      ((exceptions G b (atRate rateFn n)).card:ℝ) / (fiber n b).card <
        (2:ℝ)^(S + 6 - (n:ℝ)/window rateFn n) := by
  filter_upwards [eventually_ge_atTop 1, sharp_fraction grow 1 (by norm_num),
    ((grows.comp grow).comp tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop 0)]
    with n hn frac pos
  intro Q fq G b S hs size correct
  change 0 < speedup (rateFn n) at pos
  have p : 0 < atRate rateFn n := by unfold atRate; positivity
  let T := ⌈atRate rateFn n⌉₊-1
  obtain ⟨below,cut⟩ := strict_integer p
  have empty : events (fun x ↦ G.Short T x ∧ quartic n x ≠ b) = ∅ := by
    ext x
    simp only [events,Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false]
    rintro ⟨⟨w,path,ok,_⟩,bad⟩
    exact bad ((correct x).mp ⟨w,path,ok⟩)
  obtain ⟨ne,bd⟩ := frac G b S below hs size (by
    change ((events (fun x ↦ G.Short T x ∧ quartic n x ≠ b)).card:ℝ) ≤ _
    rw [empty,Finset.card_empty,Nat.cast_zero]
    positivity)
  have sub : exceptions G b (atRate rateFn n) ⊆ quick G b T := by
    intro x h
    simp only [exceptions, quick,events,Finset.mem_filter,Finset.mem_univ,true_and] at h ⊢
    refine ⟨h.1,?_⟩
    by_contra bad
    apply h.2
    refine ⟨(correct x).mpr h.1,?_⟩
    intro w path ok
    exact le_of_not_gt (fun lt ↦ bad ⟨w,path,ok,(cut _).mp lt⟩)
  exact ⟨ne,lt_of_le_of_lt (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Finset.card_le_card sub)) (Nat.cast_nonneg _)) bd⟩

/-- Jointly strengthen the time threshold and the exception bound. -/
theorem at_cutoff :
    ∀ᶠ n : ℕ in atTop, ∀ (Q : Type) [Fintype Q] (G : Graph (Fin n) Q) (b : Bool) (S : ℝ),
      0 ≤ S → (Fintype.card Q:ℝ) ≤ (2:ℝ)^S →
      (∀ x, G.Accepts x ↔ quartic n x = b) →
      (fiber n b).Nonempty ∧
      ((exceptions G b ((n:ℝ)*pace n / 140737488355328)).card:ℝ) / (fiber n b).card <
        (2:ℝ)^(S + 6 - (n:ℝ)/window ll n) := sharp_every ll_lim

end Branching.Program.SuperlinearTime
end

noncomputable section
namespace Branching.Program.SuperlinearTime
open TraceBias Witness Family.Canonical Time Real Filter
open scoped Classical

variable {N : ℕ} {Q : Type} [Fintype Q]

theorem window_eq {x : ℝ} (h : 1 ≤ log x) :
    window ll x = exp ((log x)^((4:ℝ)⁻¹)) := by
  have hp : 0 < log x := by linarith
  rw [window,ll,rpow_def_of_pos hp,div_eq_mul_inv]

theorem small_window {β : ℝ} (hb : 0 < β) :
    ∀ᶠ x : ℝ in atTop, window ll x ≤ x^β := by
  have tend := tendsto_log_atTop.comp tendsto_log_atTop
  filter_upwards [eventually_gt_atTop 0,tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    tend.eventually (eventually_ge_atTop (-2*log β))] with x xp lx high
  have lp : 0 < log x := by linarith
  change -2 * log β ≤ log (log x) at high
  have non := log_nonneg lx
  rw [window,ll,rpow_def_of_pos xp,exp_le_exp,← log_le_log_iff (exp_pos _)
    (mul_pos lp hb),log_exp,log_mul lp.ne' hb.ne']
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

theorem power_count (η : ℝ) (pos : 0 < η) {γ : ℝ} (g : γ < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ {T : ℕ} {Q : Type} [Fintype Q] (G : Graph (Fin n) Q)
      (b : Bool) (S : ℝ), (T:ℝ) < atRate ll n → 0 ≤ S → (Fintype.card Q : ℝ) ≤ (2:ℝ)^S →
      ((events (fun x ↦ G.Short T x ∧ quartic n x ≠ b)).card : ℝ) ≤ (2:ℝ)^((1-η)*n) →
      ∀ L : Finset (Bits (Fin n)), (∀ x ∈ L, quartic n x = b ∧ G.Short T x) →
      (L.card:ℝ) < (2:ℝ)^((n:ℝ) - (n:ℝ)^γ + S + 2) := by
  filter_upwards [sharp_count ll_lim η pos,eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually (small_window (sub_pos.mpr g))]
    with n upper hn le
  intro T Q fq G b S short hs size err L one
  apply (upper G b S short hs size err L one).trans_le
  apply rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
  have h : 0 < (n:ℝ) := by exact_mod_cast hn
  have w : 0 < window ll n := exp_pos _
  rw [rpow_sub h,rpow_one] at le
  have k := (le_div_iff₀ w).mpr (by
    rw [mul_comm]; exact (le_div_iff₀ (by positivity : 0 < (n:ℝ)^γ)).mp le :
      (n:ℝ)^γ * window ll n ≤ n)
  linarith

/-- Conditional version including programs with short errors. -/
theorem power_fraction (η C α : ℝ) (pos : 0 < η) (lo : 0 < α) (hi : α < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ {T : ℕ} {Q : Type} [Fintype Q] (G : Graph (Fin n) Q) (b : Bool),
      (T:ℝ) < atRate ll n → (Fintype.card Q:ℝ) ≤ (n:ℝ)^C →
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

theorem power_every (C α : ℝ) (lo : 0 < α) (hi : α < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ (Q : Type) [Fintype Q] (G : Graph (Fin n) Q) (b : Bool),
      (Fintype.card Q:ℝ) ≤ (n:ℝ)^C → (∀ x, G.Accepts x ↔ quartic n x = b) →
      (fiber n b).Nonempty ∧
      ∀ u : ℝ, u ≤ atRate ll n →
        ((exceptions G b u).card:ℝ) / (fiber n b).card < (2:ℝ)^(-((n:ℝ)^α)) := by
  filter_upwards [eventually_ge_atTop 1,power_fraction 1 C α (by norm_num) lo hi,
    (limit.comp tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop 0)]
    with n hn frac pos
  intro Q fq G b poly exactOn
  change 0 < speedup (ll n) at pos
  have p : 0 < atRate ll n := by unfold atRate; positivity
  let T := ⌈atRate ll n⌉₊-1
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

end Branching.Program.SuperlinearTime
end

/-! Direct interfaces at the hypotheses of the paper. The size bound itself
forces nonnegative space, and a sufficiently large ratio forces N ≥ 5. -/
noncomputable section
namespace Branching.Program.SuperlinearTime
open TraceBias Witness Family.Canonical Real Filter Time
open scoped Classical

private theorem space {n : ℕ} {Q : Type} [Fintype Q] (G : Graph (Fin n) Q)
    {S : ℝ} (size : (Fintype.card Q:ℝ) ≤ (2:ℝ)^S) : 0 ≤ S := by
  have a : (1:ℝ) ≤ Fintype.card Q := by
    exact_mod_cast (show 1 ≤ Fintype.card Q from Fintype.card_pos_iff.mpr ⟨G.source⟩)
  exact (rpow_le_rpow_left_iff (by norm_num : (1:ℝ)<2)).mp
    (by simpa using a.trans size)

theorem time_bound (η : ℝ) (pos : 0 < η) :
    ∃ R₀ : ℝ, ∀ {N T : ℕ} {Q : Type} [Fintype Q] (G : Graph (Fin N) Q)
      (b : Bool) (S : ℝ), (Fintype.card Q : ℝ) ≤ (2:ℝ)^S →
      ((events (fun x ↦ G.Short T x ∧ quartic N x ≠ b)).card : ℝ) ≤ (2:ℝ)^((1-η)*N) →
      ∀ L : Finset (Bits (Fin N)), L.Nonempty →
      (∀ x ∈ L, quartic N x = b ∧ G.Short T x) → R₀ ≤ scale N S L.card →
      (N:ℝ) * pace (scale N S L.card) / 35184372088832 ≤ T := by
  obtain ⟨r,hr⟩ := time_lower_bound η pos
  refine ⟨max r 3,?_⟩
  intro N T Q fq G b S size err L ne ok ratio
  have a := space G size
  have d := deficit_nonneg L ne
  obtain ⟨big,h⟩ := max_le_iff.mp ratio
  unfold scale at h
  have z := (le_div_iff₀ (by linarith : 0 < S + deficit N L.card + 2)).mp h
  have n : (5:ℝ) ≤ N := by linarith
  exact hr G b S (by exact_mod_cast n) a size err L ne ok big

def U (n : ℕ) := exp ((log n)^((4:ℝ)⁻¹))

/-- Both denominators for every divergent rate, directly from the graph assumptions. -/
theorem rate_bound {a : ℝ → ℝ} (grow : Tendsto a atTop atTop) (η : ℝ) (pos : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ {T : ℕ} {Q : Type} [Fintype Q] (G : Graph (Fin n) Q)
      (b : Bool) (S : ℝ), (T:ℝ) < atRate a n → (Fintype.card Q : ℝ) ≤ (2:ℝ)^S →
      ((events (fun x ↦ G.Short T x ∧ quartic n x ≠ b)).card : ℝ) ≤ (2:ℝ)^((1-η)*n) →
      (fiber n b).Nonempty ∧
      ((quick G b T).card:ℝ) / (2:ℝ)^n < (2:ℝ)^(S + 2 - (n:ℝ)/window a n) ∧
      ((quick G b T).card:ℝ) / (fiber n b).card < (2:ℝ)^(S + 6 - (n:ℝ)/window a n) := by
  filter_upwards [sharp_count grow η pos,sharp_fraction grow η pos] with n count fraction
  intro T Q fq G b S short size err
  have hs := space G size
  obtain ⟨ne,frac⟩ := fraction G b S short hs size err
  refine ⟨ne,?_,frac⟩
  have c := count G b S short hs size err (quick G b T) (fun x hx ↦ by
    simpa only [quick,events,Finset.mem_filter,Finset.mem_univ,true_and] using hx)
  apply (div_lt_iff₀ (by positivity : (0:ℝ)<2^n)).mpr
  rw [← rpow_natCast,← rpow_add (by norm_num : (0:ℝ)<2),
    show S + 2 - (n:ℝ)/window a n + n = n - (n:ℝ)/window a n + S + 2 by ring]
  exact c

/-- A joint statement at the displayed cutoff, with both denominators. -/
theorem joint_bound (η : ℝ) (pos : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ {T : ℕ} {Q : Type} [Fintype Q] (G : Graph (Fin n) Q)
      (b : Bool) (S : ℝ), (T:ℝ) < atRate ll n → (Fintype.card Q : ℝ) ≤ (2:ℝ)^S →
      ((events (fun x ↦ G.Short T x ∧ quartic n x ≠ b)).card : ℝ) ≤ (2:ℝ)^((1-η)*n) →
      (fiber n b).Nonempty ∧
      ((quick G b T).card:ℝ) / (2:ℝ)^n < (2:ℝ)^(S + 2 - (n:ℝ)/U n) ∧
      ((quick G b T).card:ℝ) / (fiber n b).card < (2:ℝ)^(S + 6 - (n:ℝ)/U n) := by
  filter_upwards [rate_bound SuperlinearTime.ll_lim η pos,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)]
    with n both hn
  intro T Q fq G b S short size err
  have h := both G b S short size err
  rw [window_eq hn] at h
  exact h

theorem joint_exact :
    ∀ᶠ n : ℕ in atTop, ∀ (Q : Type) [Fintype Q] (G : Graph (Fin n) Q) (b : Bool) (S : ℝ),
      (Fintype.card Q:ℝ) ≤ (2:ℝ)^S → (∀ x, G.Accepts x ↔ quartic n x = b) →
      (fiber n b).Nonempty ∧
      ((exceptions G b (atRate ll n)).card:ℝ) / (fiber n b).card <
        (2:ℝ)^(S + 6 - (n:ℝ)/U n) := by
  filter_upwards [at_cutoff,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)]
    with n h hn
  intro Q fq G b S size exactOn
  rw [show U n = window ll n from (window_eq hn).symm]
  exact h Q G b S (space G size) size exactOn

end Branching.Program.SuperlinearTime
end
