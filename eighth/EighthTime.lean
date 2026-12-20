import EighthClock
import EarlyPowers
import SymbolConversion

/-! Inversion of the finite clock inequality and the joint time and mass bound.
The error event uses the same integer cutoff as the fast positives. -/
noncomputable section
namespace Branching.Program.Paper.Eighth
open Branching.Program Branching.Program.Witness Branching.Program.Family.Canonical
open Branching.Program.Paper Branching.Program.Paper.Time Branching.Program.Strong
open Real Filter AnonymousAudit TraceBias
open Branching.Program.Symbol
open scoped Classical

variable {N T H m D p E : ℕ} {Q : Type} [Fintype Q] {η S : ℝ}

def allowance8 (N T : ℕ) (η : ℝ) :=
  2^20*(multiplier N T+1)+2^360+⌈1/η⌉₊

theorem finite_clock8 (c : Scales8 (allowance8 N T η) m D p E) (hn : 5 ≤ N) (pos : 0 < η)
    (G : Graph (Fin N) Q) (b : Bool) (hs : 0 ≤ S)
    (size : (Fintype.card Q : ℝ) ≤ (2:ℝ)^S)
    (err : ((events (fun x ↦ G.Accepts x ∧ quartic N x ≠ b)).card : ℝ) ≤
      (2:ℝ)^((1-η)*N))
    (L : Finset (Bits (Fin N))) (ne : L.Nonempty)
    (one : ∀ x ∈ L, quartic N x = b ∧ G.Short T x) :
    (N:ℝ) ≤ (E:ℝ)^32 * (S + deficit N L.card + 4) := by
  have sz : Fintype.card Q ≤ 2^⌈S⌉₊ := by
    have a := size.trans (rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ) ≤ 2) (Nat.le_ceil S))
    rw [rpow_natCast] at a
    exact_mod_cast a
  have low : ∀ x ∈ L, G.Short (multiplier N T*N) x := by
    intro x hx
    obtain ⟨w,p,f,h⟩ := (one x hx).2
    exact ⟨w,p,f,h.trans (clock hn)⟩
  have high : 1/η ≤ (allowance8 N T η : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_left _ _))
  have t := finite_cube8 hn G b sz c (by unfold allowance8; omega)
    (event_low _ L ne low) (event_high _ pos high err)
  have u : (N:ℝ) < (E:ℝ)^32 * ((⌈S⌉₊:ℝ) + (⌈deficit N L.card⌉₊:ℝ) + 2) := by
    exact_mod_cast t
  refine u.le.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  linarith [Nat.ceil_lt_add_one (deficit_nonneg L ne),Nat.ceil_lt_add_one hs]

def pace (x : ℝ) := (log (log x)) ^ ((8:ℝ)⁻¹)

theorem limit : Tendsto pace atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : 0 < (8:ℝ)⁻¹)).comp
    (tendsto_log_atTop.comp tendsto_log_atTop)

theorem invert8 (c : Scales8 H m D p E) {x : ℝ} (x₀ : 0 < x) (hx : 1 ≤ log x)
    (bound : x ≤ 2*(E:ℝ)^32) : pace x ≤ (7/4)*(H:ℝ) := by
  obtain ⟨hh,hp,pe,_⟩ := c.enough
  have ep : 0 < (E:ℝ) := by exact_mod_cast (show 0 < E by omega)
  have pp : 1 ≤ (p:ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
  have z := log_le_log x₀ bound
  rw [log_mul (by norm_num) (by positivity), log_pow, ← c.logE] at z
  norm_num at z
  have l : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have r : log x ≤ 33*(p:ℝ)^4 := by
    linarith [one_le_pow₀ (n:=4) pp,
      mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ (p:ℝ)^4)]
  have y := log_le_log (by linarith : 0 < log x) r
  rw [log_mul (by norm_num) (by positivity), log_pow, ← c.logp] at y
  norm_num at y
  have dp : 32 ≤ (D:ℝ) := by
    have e := c.scales
    exact_mod_cast (show 32 ≤ D by omega)
  have small : log (log x) ≤ 5*(D:ℝ) := by
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<33),
      mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α:=ℝ) D)]
  have strong : log (log x) ≤ (7/4*(H:ℝ))^8 := by
    rw [c.hd,Nat.cast_mul,Nat.cast_pow] at small
    norm_num at small
    rw [mul_pow]
    linarith [show 0 ≤ (H:ℝ)^8 by positivity]
  have h := rpow_le_rpow (log_nonneg hx) strong (show 0 ≤ ((8:ℕ):ℝ)⁻¹ by positivity)
  rw [pow_rpow_inv_natCast (by positivity) (by decide)] at h
  simpa [pace] using h

set_option exponentiation.threshold 400 in
/-- Double-logarithmic time from short errors, uniformly in the multiplier. -/
theorem time8 (η : ℝ) (pos : 0 < η) :
    ∃ R₀ : ℝ, ∀ {N T : ℕ} {Q : Type} [Fintype Q] (G : Graph (Fin N) Q)
      (b : Bool) (S : ℝ), 5 ≤ N → 0 ≤ S → (Fintype.card Q : ℝ) ≤ (2:ℝ)^S →
      ((events (fun x ↦ G.Short T x ∧ quartic N x ≠ b)).card : ℝ) ≤ (2:ℝ)^((1-η)*N) →
      ∀ L : Finset (Fin N → Bool), L.Nonempty →
      (∀ x ∈ L, quartic N x = b ∧ G.Short T x) → R₀ ≤ scale N S L.card →
      (N:ℝ) * pace (scale N S L.card) / 2097152 ≤ T := by
  have ev : ∀ᶠ x : ℝ in atTop, 0 < x ∧ 1 ≤ log x ∧
      14*(2097152+2^360+(⌈1/η⌉₊:ℝ)) ≤ pace x := by
    filter_upwards [eventually_gt_atTop 0,tendsto_log_atTop.eventually (eventually_ge_atTop 1),
      limit.eventually (eventually_ge_atTop (14*(2097152+2^360+(⌈1/η⌉₊:ℝ))))]
      with x a b h using ⟨a,b,h⟩
  obtain ⟨r,hr⟩ := eventually_atTop.mp ev
  refine ⟨r,?_⟩
  intro N T Q fq G b S hn hs size err L ne one large
  let k := min T (Fintype.card Q - 1)
  have iff' (x) : G.Short k x ↔ G.Short T x := Branching.Program.Paper.Time.cap G x
  have sz : (Fintype.card (Q × Fin (k+1)) : ℝ) ≤ (2:ℝ)^(S+S) := by
    rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,rpow_add (by norm_num : (0:ℝ)<2)]
    have h : k+1 ≤ Fintype.card Q := by
      have z : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨G.source⟩
      unfold k
      omega
    exact mul_le_mul size ((Nat.cast_le.mpr h).trans size) (Nat.cast_nonneg _) (by positivity)
  have er : ((events (fun x ↦ (trim G k).Accepts x ∧ quartic N x ≠ b)).card:ℝ) ≤
      (2:ℝ)^((1-η)*N) := by simpa only [filter_iff,iff'] using err
  have accepted : ∀ x ∈ L, quartic N x = b ∧ (trim G k).Short T x := by
    intro x hx
    obtain ⟨w,p,f,l⟩ := (filter_short G k x).mpr ((iff' x).mpr (one x hx).2)
    exact ⟨(one x hx).1,w,p,f,l.trans (min_le_left _ _)⟩
  have ex : ∃ m D p E, Scales8 (allowance8 N T η) m D p E := by
    have hh : 2^360 ≤ allowance8 N T η := by unfold allowance8; omega
    exact ⟨_,_,_,_,hh,rfl,rfl,rfl,rfl⟩
  obtain ⟨m,D,p,E,c⟩ := ex
  have v := finite_clock8 c hn pos (trim G k) b (add_nonneg hs hs) sz er L ne accepted
  obtain ⟨x₀,hx,high⟩ := hr _ large
  have bd : pace (scale N S L.card) ≤ (7/4)*(allowance8 N T η:ℝ) := by
    apply invert8 c x₀ hx
    have d := deficit_nonneg L ne
    apply (div_le_iff₀ (by positivity : 0 < S + deficit N L.card + 2)).mpr
    apply v.trans
    rw [mul_comm (2:ℝ),mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have n : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have mt : (multiplier N T:ℝ) < (T:ℝ)/N + 1 := Nat.ceil_lt_add_one (by positivity)
  unfold allowance8 at bd
  push_cast at bd
  have le : pace (scale N S L.card) / 2097152 ≤ (T:ℝ)/N := by linarith
  rw [mul_div_assoc,mul_comm]
  exact (le_div_iff₀ n).mp le

/-- Invert the rate at a general cutoff. -/
def window (rateFn : ℝ → ℝ) (x : ℝ) := exp (exp ((rateFn x / 2)^8))

theorem window_big {rateFn : ℝ → ℝ} (grow : Tendsto rateFn atTop atTop) :
    Tendsto (window rateFn) atTop atTop :=
  tendsto_exp_atTop.comp (tendsto_exp_atTop.comp
    ((tendsto_pow_atTop (by decide : (8:ℕ) ≠ 0)).comp
      (grow.atTop_div_const (by norm_num : (0:ℝ)<2))))

theorem window_test {rateFn : ℝ → ℝ} {x z : ℝ} (nonneg : 0 ≤ rateFn x)
    (high : window rateFn x ≤ z) :
    rateFn x / 2 ≤ pace z := by
  have h := log_le_log (by unfold window; positivity) high
  unfold window at h
  rw [log_exp] at h
  have g := log_le_log (exp_pos _) h
  rw [log_exp] at g
  have e := rpow_le_rpow (by positivity) g (show 0 ≤ ((8:ℕ):ℝ)⁻¹ by positivity)
  rw [pow_rpow_inv_natCast (by positivity) (by decide)] at e
  simpa [pace] using e

def atRate (rateFn : ℝ → ℝ) (n : ℕ) := (n:ℝ) * rateFn n / 4194304

theorem sharp_count {rateFn : ℝ → ℝ} (grow : Tendsto rateFn atTop atTop) (η : ℝ) (pos : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ {T : ℕ} {Q : Type} [Fintype Q] (G : Graph (Fin n) Q)
      (b : Bool) (S : ℝ), (T:ℝ) < atRate rateFn n → 0 ≤ S → (Fintype.card Q : ℝ) ≤ (2:ℝ)^S →
      ((events (fun x ↦ G.Short T x ∧ quartic n x ≠ b)).card : ℝ) ≤ (2:ℝ)^((1-η)*n) →
      ∀ L : Finset (Fin n → Bool), (∀ x ∈ L, quartic n x = b ∧ G.Short T x) →
      (L.card:ℝ) < (2:ℝ)^((n:ℝ) - (n:ℝ)/window rateFn n + S + 2) := by
  obtain ⟨r,hr⟩ := time8 η pos
  filter_upwards [eventually_ge_atTop 5,
    ((window_big grow).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop r),
    (grow.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 0)]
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
    (grow.comp tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop 0)]
    with n hn frac pos
  intro Q fq G b S hs size correct
  change 0 < rateFn n at pos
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
theorem at8 :
    ∀ᶠ n : ℕ in atTop, ∀ (Q : Type) [Fintype Q] (G : Graph (Fin n) Q) (b : Bool) (S : ℝ),
      0 ≤ S → (Fintype.card Q:ℝ) ≤ (2:ℝ)^S →
      (∀ x, G.Accepts x ↔ quartic n x = b) →
      (fiber n b).Nonempty ∧
      ((exceptions G b ((n:ℝ)*pace n / 4194304)).card:ℝ) / (fiber n b).card <
        (2:ℝ)^(S + 6 - (n:ℝ)/window pace n) := sharp_every limit

end Branching.Program.Paper.Eighth
end

noncomputable section
namespace Branching.Program.Paper.Eighth
open TraceBias Witness Family.Canonical Time Real Filter
open scoped Classical

variable {N : ℕ} {Q : Type} [Fintype Q]

theorem window_eq {x : ℝ} (h : 1 ≤ log x) :
    window pace x = exp ((log x)^((2:ℝ)^8)⁻¹) := by
  have hp : 0 < log x := by linarith
  have a : pace x ^ 8 = log (log x) := by
    simpa [pace] using rpow_inv_natCast_pow (log_nonneg h) (by decide : (8:ℕ) ≠ 0)
  rw [window,div_pow,a,rpow_def_of_pos hp,div_eq_mul_inv]

theorem small_window {β : ℝ} (hb : 0 < β) :
    ∀ᶠ x : ℝ in atTop, window pace x ≤ x^β := by
  have ll := tendsto_log_atTop.comp tendsto_log_atTop
  filter_upwards [eventually_gt_atTop 0,tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    ll.eventually (eventually_ge_atTop (-2*log β))] with x xp lx high
  have lp : 0 < log x := by linarith
  change -2 * log β ≤ log (log x) at high
  have non := log_nonneg lx
  have a : pace x ^ 8 = log (log x) := by
    simpa [pace] using rpow_inv_natCast_pow non (by decide : (8:ℕ) ≠ 0)
  rw [window,div_pow,a,rpow_def_of_pos xp,exp_le_exp,← log_le_log_iff (exp_pos _)
    (mul_pos lp hb),log_exp,log_mul lp.ne' hb.ne']
  have two : (2:ℝ) ≤ 2^8 := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by decide : 1 ≤ 8)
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

theorem power_count8 (η : ℝ) (pos : 0 < η) {γ : ℝ} (g : γ < 1) :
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
theorem power_fraction8 (η C α : ℝ) (pos : 0 < η) (lo : 0 < α) (hi : α < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ {T : ℕ} {Q : Type} [Fintype Q] (G : Graph (Fin n) Q) (b : Bool),
      (T:ℝ) < atRate pace n → (Fintype.card Q:ℝ) ≤ (n:ℝ)^C →
      ((events (fun x ↦ G.Short T x ∧ quartic n x ≠ b)).card : ℝ) ≤ (2:ℝ)^((1-η)*n) →
      (fiber n b).Nonempty ∧
      ((quick G b T).card:ℝ) / (fiber n b).card < (2:ℝ)^(-((n:ℝ)^α)) := by
  let γ := (1+α)/2
  have y : 0 < γ := by unfold γ; linarith
  have h : γ < 1 := by unfold γ; linarith
  have z : 0 < γ-α := by unfold γ; linarith
  filter_upwards [eventually_ge_atTop 1,power_count8 η pos h,dense_fibers,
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

theorem power_every8 (C α : ℝ) (lo : 0 < α) (hi : α < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ (Q : Type) [Fintype Q] (G : Graph (Fin n) Q) (b : Bool),
      (Fintype.card Q:ℝ) ≤ (n:ℝ)^C → (∀ x, G.Accepts x ↔ quartic n x = b) →
      (fiber n b).Nonempty ∧
      ∀ u : ℝ, u ≤ atRate pace n →
        ((exceptions G b u).card:ℝ) / (fiber n b).card < (2:ℝ)^(-((n:ℝ)^α)) := by
  filter_upwards [eventually_ge_atTop 1,power_fraction8 1 C α (by norm_num) lo hi,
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

end Branching.Program.Paper.Eighth
end



/-! Direct interfaces at the hypotheses of the paper. The size bound itself
forces nonnegative space, and a sufficiently large ratio forces N ≥ 5. -/
noncomputable section
namespace Branching.Program.Paper.Eighth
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
      (N:ℝ) * pace (scale N S L.card) / 2097152 ≤ T := by
  obtain ⟨r,hr⟩ := time8 η pos
  refine ⟨max r 3,?_⟩
  intro N T Q fq G b S size err L ne ok ratio
  have a := space G size
  have d := deficit_nonneg L ne
  obtain ⟨big,h⟩ := max_le_iff.mp ratio
  unfold scale at h
  have z := (le_div_iff₀ (by linarith : 0 < S + deficit N L.card + 2)).mp h
  have n : (5:ℝ) ≤ N := by linarith
  exact hr G b S (by exact_mod_cast n) a size err L ne ok big

def U (n : ℕ) := exp ((log n)^((2:ℝ)^8)⁻¹)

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
      (b : Bool) (S : ℝ), (T:ℝ) < atRate pace n → (Fintype.card Q : ℝ) ≤ (2:ℝ)^S →
      ((events (fun x ↦ G.Short T x ∧ quartic n x ≠ b)).card : ℝ) ≤ (2:ℝ)^((1-η)*n) →
      (fiber n b).Nonempty ∧
      ((quick G b T).card:ℝ) / (2:ℝ)^n < (2:ℝ)^(S + 2 - (n:ℝ)/U n) ∧
      ((quick G b T).card:ℝ) / (fiber n b).card < (2:ℝ)^(S + 6 - (n:ℝ)/U n) := by
  filter_upwards [rate_bound Eighth.limit η pos,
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
      ((exceptions G b (atRate pace n)).card:ℝ) / (fiber n b).card <
        (2:ℝ)^(S + 6 - (n:ℝ)/U n) := by
  filter_upwards [at8,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)]
    with n h hn
  intro Q fq G b S size exactOn
  rw [show U n = window pace n from (window_eq hn).symm]
  exact h Q G b S (space G size) size exactOn

end Branching.Program.Paper.Eighth
end

