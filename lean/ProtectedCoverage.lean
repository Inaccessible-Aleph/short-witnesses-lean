import SquareRootTime
import LayerOverhead
import MaskCharges

/-! Joint and conditional tails at the square-root cutoff. -/
noncomputable section
set_option exponentiation.threshold 400

namespace Branching.Program.SuperlinearTime.Protected
open Branching.Program Branching.Program.Witness Branching.Program.Family.Canonical
open Branching.Program.Time Real Filter TraceBias CutoffEstimates
open scoped Classical
variable {N T : ℕ} {Q : Type} [Fintype Q] {η S : ℝ}

/-- Denominator in the exponent of the early-input bound. -/
def window (a : ℝ → ℝ) (x : ℝ) := exp (a x)

/-- The denominator diverges for every diverging choice of a. -/
theorem window_big {a : ℝ → ℝ} (grow : Tendsto a atTop atTop) :
    Tendsto (window a) atTop atTop := tendsto_exp_atTop.comp grow

/-- A large enough ratio supplies the multiplier required for the early cutoff. -/
theorem window_test {rateFn : ℝ → ℝ} {x z : ℝ} (big : (exp 1)^2 ≤ rateFn x)
    (high : window rateFn x ≤ z) :
    √(rateFn x)/log (rateFn x) ≤ rootRate z := by
  have h := log_le_log (by unfold window; positivity) high
  unfold window at h
  rw [log_exp] at h
  have pos : 0 < rateFn x := lt_of_lt_of_le (by positivity) big
  have p : 0 < log z := pos.trans_le h
  have h2 : (2:ℝ) ≤ log (rateFn x) := by
    have t := log_le_log (by positivity) big
    rw [log_pow,log_exp] at t
    norm_num at t
    exact t
  let t := √(log z) / √(rateFn x)
  have tpos : 0 < t := by unfold t; positivity
  have tu : 1 ≤ t := (one_le_div (by positivity : 0 < √(rateFn x))).mpr (sqrt_le_sqrt h)
  have idt : log z = rateFn x * t^2 := by
    unfold t
    rw [div_pow,sq_sqrt p.le,sq_sqrt pos.le]
    field_simp
  have key : log (log z) ≤ t * log (rateFn x) := by
    rw [idt,log_mul pos.ne' (by positivity),log_pow]
    push_cast
    nlinarith [Real.log_le_sub_one_of_pos tpos, mul_nonneg (sub_nonneg.mpr tu) (sub_nonneg.mpr h2)]
  have hp : 0 < log (rateFn x) := by linarith
  have hq : 0 < log (log z) := hp.trans_le (log_le_log pos h)
  change √(rateFn x)/log (rateFn x) ≤ √(log z)/log (log z)
  apply (div_le_div_iff₀ hp hq).mpr
  calc
    _ ≤ √(rateFn x) * (t * log (rateFn x)) := mul_le_mul_of_nonneg_left key (sqrt_nonneg _)
    _ = _ := by unfold t; field_simp

/-- Real cutoff for the exceptional set with exponent parameter a. -/
def atRate (a : ℝ → ℝ) (n : ℕ) := (n:ℝ) * (√(a n)/log (a n)) / 2^301

/-- Bound the count of early positives using their own coverage deficit. -/
theorem sharp_count {rateFn : ℝ → ℝ} (grow : Tendsto rateFn atTop atTop) (η : ℝ) (pos : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ {T : ℕ} {Q : Type} [Fintype Q] (G : Graph (Fin n) Q)
      (b : Bool) (S : ℝ), (T:ℝ) < atRate rateFn n → 0 ≤ S → (Fintype.card Q : ℝ) ≤ (2:ℝ)^S →
      ((events (fun x ↦ G.Short T x ∧ quartic n x ≠ b)).card : ℝ) ≤ (2:ℝ)^((1-η)*n) →
      ∀ L : Finset (Fin n → Bool), (∀ x ∈ L, quartic n x = b ∧ G.Short T x) →
      (L.card:ℝ) < (2:ℝ)^((n:ℝ) - (n:ℝ)/window rateFn n + S + 2) := by
  obtain ⟨r,hr⟩ := protected_lower_bound η pos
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

/-- Both early-input estimates follow under the graph size bound alone on space. -/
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

/-- Logarithmic parameter giving a power in the exceptional exponent. -/
def exponent (γ x : ℝ) := (1-γ)*log x

/-- Specializing the density parameter yields a power in the count bound. -/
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

/-- Polynomial size gives a stretched exponential conditional bound. -/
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

end Branching.Program.SuperlinearTime.Protected
end

/-! Early coverage with the two input-count denominators expanded. -/
noncomputable section
namespace Branching.Program.WitnessTimeBounds
open Family.Canonical Family.Formula TraceBias Witness Real Filter WitnessEvents
open scoped Classical

/-- Joint and conditional probabilities of beating the same real cutoff. -/
theorem protectedTail {a : ℝ → ℝ} (ha : Tendsto a atTop atTop) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ {T : ℕ} {Q : Type} [Fintype Q] (G : Graph (Fin n) Q)
      (b : Bool) (S : ℝ), (T:ℝ) < (n:ℝ) * (√(a n) / log (a n)) / (2:ℝ)^301 →
      (Fintype.card Q:ℝ) ≤ (2:ℝ)^S →
      count (fun x ↦ within G T x ∧ quartic n x ≠ b) ≤ (2:ℝ)^((1-η)*n) →
      (∃ x, quartic n x = b) ∧
      count (fun x ↦ quartic n x = b ∧ within G T x) / (2:ℝ)^n <
        (2:ℝ)^(S + 2 - (n:ℝ)/exp (a n)) ∧
      count (fun x ↦ quartic n x = b ∧ within G T x) / count (fun x ↦ quartic n x = b) <
        (2:ℝ)^(S + 6 - (n:ℝ)/exp (a n)) := by
  filter_upwards [SuperlinearTime.Protected.rate_bound ha η hη] with n h
  intro T Q fq G b S t size bad
  obtain ⟨⟨x,hx⟩,v⟩ := h G b S t size bad
  exact ⟨⟨x,in_fiber.mp hx⟩,v⟩

end Branching.Program.WitnessTimeBounds
end

noncomputable section
namespace Branching.Program.SuperlinearTime.Protected
open Branching.Program Branching.Program.Witness Branching.Program.Family.Canonical
open Branching.Program.Time Real Filter CutoffEstimates TraceBias
open scoped Classical

/-- Except for the stated fraction, every accepting path meets the real cutoff. -/
theorem everyPath (C α : ℝ) (lo : 0 < α) (hi : α < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ (Q : Type) [Fintype Q] (G : Graph (Fin n) Q) (b : Bool),
      (Fintype.card Q:ℝ) ≤ (n:ℝ)^C → (∀ x, G.Accepts x ↔ quartic n x = b) →
      (fiber n b).Nonempty ∧
      ∀ u : ℝ, u ≤ atRate (exponent ((1+α)/2)) n →
        ((exceptions G b u).card:ℝ) / (fiber n b).card < (2:ℝ)^(-((n:ℝ)^α)) := by
  have grow : Tendsto (exponent ((1+α)/2)) atTop atTop :=
    tendsto_log_atTop.const_mul_atTop (by linarith : 0 < 1-(1+α)/2)
  filter_upwards [eventually_ge_atTop 1,power_fraction 1 C α (by norm_num) lo hi,
    (grow.comp tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop 1)]
    with n hn frac pos
  intro Q fq G b poly exactOn
  change 1 < exponent ((1+α)/2) n at pos
  have t := log_pos pos
  have x : 0 < exponent ((1+α)/2) n := by linarith
  have p : 0 < atRate (exponent ((1+α)/2)) n := by unfold atRate; positivity
  let T := ⌈atRate (exponent ((1+α)/2)) n⌉₊-1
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

end Branching.Program.SuperlinearTime.Protected
end

noncomputable section
set_option exponentiation.threshold 400

namespace Branching.Program.SuperlinearTime.Protected
open Branching.Program Branching.Program.Witness Branching.Program.Family.Canonical
open Branching.Program.Time Real Filter TraceBias CutoffEstimates
open scoped Classical
variable {N T : ℕ} {Q : Type} [Fintype Q] {η S : ℝ}

/-- Bound the count of early positives using their own coverage deficit. -/
theorem precision_count {rateFn : ℝ → ℝ} (grow : Tendsto rateFn atTop atTop) :
    ∀ᶠ n : ℕ in atTop, ∀ {B T : ℕ} {Q : Type} [Fintype Q] (G : Graph (Fin n) Q)
      (b : Bool) (S : ℝ), (T:ℝ) < atRate rateFn n → (Fintype.card Q : ℝ) ≤ (2:ℝ)^S →
      ((events (fun x ↦ G.Short T x ∧ quartic n x ≠ b)).card : ℝ) ≤ (2:ℝ)^((n:ℝ)-B) →
      B ≤ n → window rateFn n ≤ (((B:ℝ)^2 / n)^2) →
      ∀ L : Finset (Fin n → Bool), (∀ x ∈ L, quartic n x = b ∧ G.Short T x) →
      (L.card:ℝ) < (2:ℝ)^((n:ℝ) - (B:ℝ)/window rateFn n + S + 2) := by
  obtain ⟨r,hr⟩ := precision_deadline
  filter_upwards [
    ((window_big grow).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop r),
    (grow.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop ((exp 1)^2))]
    with n big nn
  intro B T Q fq G b S short sz err fit cap L one
  rcases L.eq_empty_or_nonempty with e|ne
  · rw [e,Finset.card_empty,Nat.cast_zero]
    positivity
  have ly : (0:ℝ) < L.card := by exact_mod_cast Finset.card_pos.mpr ne
  rw [← logb_lt_iff_lt_rpow (by norm_num : (1:ℝ)<2) ly]
  by_contra! bad
  have h : S + deficit n L.card + 2 ≤ (B:ℝ)/window rateFn n := by unfold deficit; linarith
  have hs := nonnegativeSpace G sz
  have d := deficit_nonneg L ne
  have le : window rateFn n ≤ precision n B S L.card := by
    refine le_min ?_ cap
    apply (le_div_iff₀ (by positivity : 0 < S + deficit n L.card + 2)).mpr
    rw [mul_comm]
    exact (le_div_iff₀ (by unfold window; positivity : 0 < window rateFn n)).mp h
  have low := hr G b S fit sz err L ne one (le_trans big le)
  have a := mul_le_mul_of_nonneg_left (window_test (rateFn := rateFn) nn le)
    (Nat.cast_nonneg (α:=ℝ) n)
  unfold atRate at short
  linarith

/-- Conditional on either target fiber, without assuming completeness. -/
theorem precision_fraction {rateFn : ℝ → ℝ} (grow : Tendsto rateFn atTop atTop) :
    ∀ᶠ n : ℕ in atTop, ∀ {B T : ℕ} {Q : Type} [Fintype Q] (G : Graph (Fin n) Q)
      (b : Bool) (S : ℝ), (T:ℝ) < atRate rateFn n → (Fintype.card Q : ℝ) ≤ (2:ℝ)^S →
      ((events (fun x ↦ G.Short T x ∧ quartic n x ≠ b)).card : ℝ) ≤ (2:ℝ)^((n:ℝ)-B) →
      B ≤ n → window rateFn n ≤ (((B:ℝ)^2 / n)^2) →
      (fiber n b).Nonempty ∧
      ((quick G b T).card:ℝ) / (fiber n b).card < (2:ℝ)^(S + 6 - (B:ℝ)/window rateFn n) := by
  filter_upwards [precision_count grow,dense_fibers] with n bd den
  intro B T Q fq G b S short sz err fit cap
  obtain ⟨ne,_,lb⟩ := den b
  have v := bd G b S short sz err fit cap (quick G b T) (fun x hx ↦ by
    simpa only [quick,events,Finset.mem_filter,Finset.mem_univ,true_and] using hx)
  refine ⟨ne,(div_lt_iff₀ (by exact_mod_cast Finset.card_pos.mpr ne :
    (0:ℝ)<(fiber n b).card)).mpr ?_⟩
  apply v.trans_le
  rw [show (n:ℝ) - (B:ℝ) / window rateFn n + S + 2 =
          (S + 6 - (B:ℝ)/window rateFn n) + ((n:ℝ)-4) by ring,
    rpow_add (by norm_num : (0:ℝ)<2)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [rpow_sub (by norm_num : (0:ℝ)<2), rpow_natCast]
  norm_num
  exact lb

/-- One hard set for a prescribed family, allowing different state types and cutoffs. -/
theorem common_fiber {rateFn : ℝ → ℝ} (grow : Tendsto rateFn atTop atTop) :
    ∀ᶠ n : ℕ in atTop, ∀ {B : ℕ} {I : Type} [Fintype I] [Nonempty I]
      {V : I → Type} [∀ i, Fintype (V i)] (G : ∀ i, Graph (Fin n) (V i))
      (b : Bool) (S : ℝ) (T : I → ℕ),
      (∀ i, (T i:ℝ) < atRate rateFn n) → (∀ i, (Fintype.card (V i) : ℝ) ≤ (2:ℝ)^S) →
      (∀ i, ((events (fun x ↦ (G i).Short (T i) x ∧ quartic n x ≠ b)).card : ℝ) ≤
        (2:ℝ)^((n:ℝ)-B)) →
      B ≤ n → window rateFn n ≤ (((B:ℝ)^2 / n)^2) →
      (fiber n b).Nonempty ∧
      ((Finset.univ.biUnion (fun i ↦ quick (G i) b (T i))).card:ℝ) / (fiber n b).card <
        Fintype.card I * (2:ℝ)^(S + 6 - (B:ℝ)/window rateFn n) := by
  filter_upwards [precision_fraction grow] with n est
  intro B I fi ni V fv G b S T low sz err fit cap
  have t i := est (G i) b S (low i) (sz i) (err i) fit cap
  let i : I := Classical.choice ni
  have ne := (t i).1
  have p : (0:ℝ) < (fiber n b).card := by exact_mod_cast Finset.card_pos.mpr ne
  refine ⟨ne,(div_lt_iff₀ p).mpr ?_⟩
  have u := @Finset.card_biUnion_le _ _ _ Finset.univ (fun i ↦ quick (G i) b (T i))
  refine lt_of_le_of_lt (Nat.cast_le.mpr u) ?_
  rw [Nat.cast_sum, mul_assoc]
  let v := (2:ℝ)^(S + 6 - (B:ℝ)/window rateFn n) * (fiber n b).card
  have h : (∑ i : I, ((quick (G i) b (T i)).card:ℝ)) < ∑ _i : I, v :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun j _ ↦ (div_lt_iff₀ p).mp (t j).2)
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,v] using h

/-- If the family bound is at most one, a positive input misses every deadline. -/
theorem common_input {rateFn : ℝ → ℝ} (grow : Tendsto rateFn atTop atTop) :
    ∀ᶠ n : ℕ in atTop, ∀ {B : ℕ} {I : Type} [Fintype I] [Nonempty I]
      {V : I → Type} [∀ i, Fintype (V i)] (G : ∀ i, Graph (Fin n) (V i))
      (b : Bool) (S : ℝ) (T : I → ℕ),
      (∀ i, (T i:ℝ) < atRate rateFn n) → (∀ i, (Fintype.card (V i) : ℝ) ≤ (2:ℝ)^S) →
      (∀ i, ((events (fun x ↦ (G i).Short (T i) x ∧ quartic n x ≠ b)).card : ℝ) ≤
        (2:ℝ)^((n:ℝ)-B)) →
      B ≤ n → window rateFn n ≤ (((B:ℝ)^2 / n)^2) →
      logb 2 (Fintype.card I) + S + 6 ≤ (B:ℝ)/window rateFn n →
      ∃ x, quartic n x = b ∧ ∀ i, ¬(G i).Short (T i) x := by
  filter_upwards [common_fiber grow] with n estimate
  intro B I fi ni V fv G b S T low sz err fit cap few
  obtain ⟨ne,lt⟩ := estimate G b S T low sz err fit cap
  have p : (0:ℝ) < (fiber n b).card := by exact_mod_cast Finset.card_pos.mpr ne
  have bound : (Fintype.card I:ℝ) * (2:ℝ)^(S + 6 - (B:ℝ)/window rateFn n) ≤ 1 := by
    have hp : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
    calc
      _ = (2:ℝ)^(logb 2 (Fintype.card I) + (S + 6 - (B:ℝ)/window rateFn n)) := by
        rw [rpow_add (by norm_num : (0:ℝ)<2),
          rpow_logb (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ) ≠ 1) hp]
      _ ≤ (2:ℝ)^(0:ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 := rpow_zero _
  have count := (div_lt_iff₀ p).mp (lt.trans_le bound)
  rw [one_mul] at count
  by_contra! bad
  apply (not_le.mpr count)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro x hx
  have e := in_fiber.mp hx
  obtain ⟨i,hit⟩ := bad x e
  exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,by
    simpa only [quick,events,Finset.mem_filter,Finset.mem_univ,true_and] using And.intro e hit⟩

end Branching.Program.SuperlinearTime.Protected
end
