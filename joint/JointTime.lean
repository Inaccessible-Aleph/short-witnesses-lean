import EarlyPowers
import SymbolConversion

/-! Inversion of the finite clock inequality and the joint time and mass bound.
The error event uses the same integer cutoff as the fast positives. -/
noncomputable section
namespace Branching.Program.Paper.Joint
open Branching.Program Branching.Program.Witness Branching.Program.Family.Canonical
open Branching.Program.Paper Branching.Program.Paper.Time Branching.Program.Strong
open Real Filter AnonymousAudit
open Branching.Program.Symbol
open scoped Classical

variable {N T H m D p E : ℕ} {Q : Type} [Fintype Q] {η S : ℝ}

def pace (x : ℝ) := (log (log x)) ^ ((160:ℝ)⁻¹)

theorem limit : Tendsto pace atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : 0 < (160:ℝ)⁻¹)).comp
    (tendsto_log_atTop.comp tendsto_log_atTop)

theorem invert160 (c : Scales H m D p E) {x : ℝ} (x₀ : 0 < x) (hx : 1 ≤ log x)
    (bound : x ≤ 2*(E:ℝ)^32) : pace x ≤ (3/2)*(H:ℝ) := by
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
  have dp : 1 ≤ (D:ℝ) := by
    have e := c.scales
    exact_mod_cast (show 1 ≤ D by omega)
  have small : log (log x) ≤ 36*(D:ℝ) := by
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<33),
      mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α:=ℝ) D)]
  have ample : (36:ℝ) ≤ (3/2:ℝ)^160 :=
    le_trans (by norm_num : (36:ℝ) ≤ (3/2:ℝ)^9)
      (pow_le_pow_right₀ (by norm_num) (by decide))
  have strong : log (log x) ≤ (3/2*(H:ℝ))^160 := by
    rw [mul_pow, ← Nat.cast_pow, ← c.hd]
    exact small.trans (mul_le_mul_of_nonneg_right ample (by positivity))
  have h := rpow_le_rpow (log_nonneg hx) strong (show 0 ≤ ((160:ℕ):ℝ)⁻¹ by positivity)
  rw [pow_rpow_inv_natCast (by positivity) (by decide)] at h
  simpa [pace] using h

/-- Double-logarithmic time from short errors, uniformly in the multiplier. -/
theorem time160 (η : ℝ) (pos : 0 < η) :
    ∃ R₀ : ℝ, ∀ {N T : ℕ} {Q : Type} [Fintype Q] (G : Graph (Fin N) Q)
      (b : Bool) (S : ℝ), 5 ≤ N → 0 ≤ S → (Fintype.card Q : ℝ) ≤ (2:ℝ)^S →
      ((events (fun x ↦ G.Short T x ∧ quartic N x ≠ b)).card : ℝ) ≤ (2:ℝ)^((1-η)*N) →
      ∀ L : Finset (Fin N → Bool), L.Nonempty →
      (∀ x ∈ L, quartic N x = b ∧ G.Short T x) → R₀ ≤ scale N S L.card →
      (N:ℝ) * pace (scale N S L.card) / 2097152 ≤ T := by
  have ev : ∀ᶠ x : ℝ in atTop, 0 < x ∧ 1 ≤ log x ∧
      6*(2097152+(⌈1/η⌉₊:ℝ)) ≤ pace x := by
    filter_upwards [eventually_gt_atTop 0,tendsto_log_atTop.eventually (eventually_ge_atTop 1),
      limit.eventually (eventually_ge_atTop (6*(2097152+(⌈1/η⌉₊:ℝ))))]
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
  have ex : ∃ m D p E, Scales (allowance N T η) m D p E := by
    have hh : 2^20 ≤ allowance N T η := by unfold allowance; omega
    exact ⟨_,_,_,_,hh,rfl,rfl,rfl,rfl⟩
  obtain ⟨m,D,p,E,c⟩ := ex
  have v := finite_clock c hn pos (trim G k) b (add_nonneg hs hs) sz er L ne accepted
  obtain ⟨x₀,hx,high⟩ := hr _ large
  have bd : pace (scale N S L.card) ≤ (3/2)*(allowance N T η:ℝ) := by
    apply invert160 c x₀ hx
    have d := deficit_nonneg L ne
    apply (div_le_iff₀ (by positivity : 0 < S + deficit N L.card + 2)).mpr
    apply v.trans
    rw [mul_comm (2:ℝ),mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have n : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have mt : (multiplier N T:ℝ) < (T:ℝ)/N + 1 := Nat.ceil_lt_add_one (by positivity)
  unfold allowance at bd
  push_cast at bd
  have le : pace (scale N S L.card) / 2097152 ≤ (T:ℝ)/N := by linarith
  rw [mul_div_assoc,mul_comm]
  exact (le_div_iff₀ n).mp le

/-- Invert the rate at a general cutoff. -/
def window (rateFn : ℝ → ℝ) (x : ℝ) := exp (exp ((rateFn x / 2)^160))

theorem window_big {rateFn : ℝ → ℝ} (grow : Tendsto rateFn atTop atTop) :
    Tendsto (window rateFn) atTop atTop :=
  tendsto_exp_atTop.comp (tendsto_exp_atTop.comp
    ((tendsto_pow_atTop (by decide : (160:ℕ) ≠ 0)).comp
      (grow.atTop_div_const (by norm_num : (0:ℝ)<2))))

theorem window_test {rateFn : ℝ → ℝ} {x z : ℝ} (nonneg : 0 ≤ rateFn x)
    (high : window rateFn x ≤ z) :
    rateFn x / 2 ≤ pace z := by
  have h := log_le_log (by unfold window; positivity) high
  unfold window at h
  rw [log_exp] at h
  have g := log_le_log (exp_pos _) h
  rw [log_exp] at g
  have e := rpow_le_rpow (by positivity) g (show 0 ≤ ((160:ℕ):ℝ)⁻¹ by positivity)
  rw [pow_rpow_inv_natCast (by positivity) (by decide)] at e
  simpa [pace] using e

def atRate (rateFn : ℝ → ℝ) (n : ℕ) := (n:ℝ) * rateFn n / 4194304

theorem sharp_count {rateFn : ℝ → ℝ} (grow : Tendsto rateFn atTop atTop) (η : ℝ) (pos : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ {T : ℕ} {Q : Type} [Fintype Q] (G : Graph (Fin n) Q)
      (b : Bool) (S : ℝ), (T:ℝ) < atRate rateFn n → 0 ≤ S → (Fintype.card Q : ℝ) ≤ (2:ℝ)^S →
      ((events (fun x ↦ G.Short T x ∧ quartic n x ≠ b)).card : ℝ) ≤ (2:ℝ)^((1-η)*n) →
      ∀ L : Finset (Fin n → Bool), (∀ x ∈ L, quartic n x = b ∧ G.Short T x) →
      (L.card:ℝ) < (2:ℝ)^((n:ℝ) - (n:ℝ)/window rateFn n + S + 2) := by
  obtain ⟨r,hr⟩ := time160 η pos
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

omit [Fintype Q] in
/-- Each value has a live successor, even on the final query of the cutoff program. -/
theorem all_answers {M n k : ℕ} {A : Type}
    (C : Symbol.Code M n A) (G : Graph (Fin M) Q) {v : Symbol.Node Q M k}
    (h : Symbol.Live C G v) (test : ∀ b : Bool, v ≠ some (.inl b)) (a : A) :
    ∃ w, Symbol.Live C G w ∧ Symbol.arc C G v a w ∧ Symbol.rank w < Symbol.rank v := by
  have e : Symbol.arc C G v a (some (.inl false)) := by
    rcases v with _|(_|⟨q,i,j⟩)
    · trivial
    · exact False.elim (test _ rfl)
    · exact Or.inl rfl
  exact ⟨_,.step h e,e,Symbol.decreases C G e⟩

/-- The exact-program conclusion as a literal specialization at the submitted cutoff. -/
theorem submitted_cutoff :
    ∀ᶠ n : ℕ in atTop, ∀ (Q : Type) [Fintype Q] (G : Graph (Fin n) Q) (b : Bool) (S : ℝ),
      0 ≤ S → (Fintype.card Q:ℝ) ≤ (2:ℝ)^S →
      (∀ x, G.Accepts x ↔ quartic n x = b) →
      (fiber n b).Nonempty ∧
      ((exceptions G b (cutoff n)).card:ℝ) / (fiber n b).card <
        (2:ℝ)^(S + 6 - (n:ℝ)/window loglogRate n) := sharp_every rate_limit

/-- Jointly strengthen the time threshold and the exception bound. -/
theorem at160 :
    ∀ᶠ n : ℕ in atTop, ∀ (Q : Type) [Fintype Q] (G : Graph (Fin n) Q) (b : Bool) (S : ℝ),
      0 ≤ S → (Fintype.card Q:ℝ) ≤ (2:ℝ)^S →
      (∀ x, G.Accepts x ↔ quartic n x = b) →
      (fiber n b).Nonempty ∧
      ((exceptions G b ((n:ℝ)*pace n / 4194304)).card:ℝ) / (fiber n b).card <
        (2:ℝ)^(S + 6 - (n:ℝ)/window pace n) := sharp_every limit

end Branching.Program.Paper.Joint
end
