import DoubleLog
noncomputable section
namespace Branching.Program.Paper.Time
open TraceBias Witness Witness.Graph Family.Canonical AnonymousAudit Strong
open Real Filter
open scoped Classical

variable {N T : ℕ} {Q : Type} [Fintype Q] {η S : ℝ}

def cutoff (n : ℕ) := (n:ℝ)*loglogRate n / 4194304

theorem compare_logs {β x z : ℝ} (bp : 0 < β) (xp : 1 < x)
    (hi : 0 < log (log x)) (en : -2*log β ≤ log (log x))
    (le : x^β ≤ z) : loglogRate x ≤ 2*loglogRate z := by
  have pos : 0 < x := by linarith
  have y := log_le_log (by positivity) le
  rw [log_rpow pos] at y
  have p := log_pos xp
  have e := log_le_log (mul_pos bp p) y
  rw [log_mul bp.ne' p.ne'] at e
  have f : log (log x) ≤ 2*log (log z) := by linarith
  have nz : 0 < log (log z) := by linarith
  have c : (2:ℝ)^((200:ℝ)⁻¹) ≤ 2 := by
    simpa using rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by norm_num : (200:ℝ)⁻¹ ≤ 1)
  have b := rpow_le_rpow hi.le f (by norm_num : 0 ≤ (200:ℝ)⁻¹)
  rw [mul_rpow (by norm_num) nz.le] at b
  exact b.trans (mul_le_mul_of_nonneg_right c (by positivity))

/-- A finite-set formulation. Errors outside the given integer cap are unrestricted. -/
theorem power_count (η : ℝ) (pos : 0 < η) {γ : ℝ} (g : γ < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ {T : ℕ} {Q : Type} [Fintype Q] (G : Graph (Fin n) Q)
      (b : Bool) (S : ℝ), (T:ℝ) < cutoff n → 0 ≤ S → (Fintype.card Q : ℝ) ≤ (2:ℝ)^S →
      ((events (fun x ↦ G.Short T x ∧ quartic n x ≠ b)).card : ℝ) ≤ (2:ℝ)^((1-η)*n) →
      ∀ L : Finset (Bits (Fin n)), (∀ x ∈ L, quartic n x = b ∧ G.Short T x) →
      (L.card:ℝ) < (2:ℝ)^((n:ℝ) - (n:ℝ)^γ + S + 2) := by
  obtain ⟨r,hr⟩ := double_log η pos
  have v := tendsto_log_atTop.comp (tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have bp : 0 < 1-γ := by linarith
  filter_upwards [eventually_ge_atTop 5,v.eventually (eventually_gt_atTop 0),
    v.eventually (eventually_ge_atTop (-2*log (1-γ))),
    ((tendsto_rpow_atTop bp).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop r)]
    with n hn high en big
  intro T Q fq G b S short hs sz err L one
  rcases L.eq_empty_or_nonempty with e|ne
  · rw [e,Finset.card_empty,Nat.cast_zero]; positivity
  have xp : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have ly : (0:ℝ) < L.card := by exact_mod_cast Finset.card_pos.mpr ne
  rw [← logb_lt_iff_lt_rpow (by norm_num : (1:ℝ)<2) ly]
  by_contra! bad
  have u : S + deficit n L.card + 2 ≤ (n:ℝ)^γ := by unfold deficit; linarith
  have y := deficit_nonneg L ne
  have p : 0 < (n:ℝ) := by linarith
  have le : (n:ℝ)^(1-γ) ≤ scale n S L.card := by
    rw [rpow_sub p,rpow_one]
    exact div_le_div_of_nonneg_left p.le (by positivity) u
  have low := hr G b S hn hs sz err L ne one (le_trans big le)
  have a := mul_le_mul_of_nonneg_left (compare_logs bp xp high en le) p.le
  unfold cutoff at short
  linarith

private theorem real_space {C : ℝ} (n : 1 ≤ N)
    (v : 1 ≤ Fintype.card Q) (poly : (Fintype.card Q:ℝ) ≤ (N:ℝ)^C) :
    0 ≤ C * logb 2 N ∧ (Fintype.card Q:ℝ) ≤ (2:ℝ)^(C * logb 2 N) := by
  have u : (1:ℝ) ≤ N := by exact_mod_cast n
  have a : (1:ℝ) ≤ Fintype.card Q := by exact_mod_cast v
  have p : 0 < (N:ℝ)^C := by positivity
  rw [← logb_rpow_eq_mul_logb_of_pos (by linarith : 0 < (N:ℝ)),
    rpow_logb (by norm_num) (by norm_num) p]
  exact ⟨logb_nonneg (by norm_num) (a.trans poly),poly⟩


theorem fractional {α γ : ℝ} {A B : ℕ} (n : 0 < (N:ℝ))
    (pos : 0 < B) (den : (2:ℝ)^N/16 ≤ B)
    (few : (A:ℝ) < (2:ℝ)^((N:ℝ) - (N:ℝ)^γ + S + 2))
    (small : 2*S+12 ≤ (N:ℝ)^γ) (gap : 2 ≤ (N:ℝ)^(γ-α)) :
    (A:ℝ)/B < (2:ℝ)^(-((N:ℝ)^α)) := by
  rw [rpow_sub n] at gap
  have g := (le_div_iff₀ (by positivity : 0 < (N:ℝ)^α)).mp gap
  apply (div_lt_iff₀ (by exact_mod_cast pos : (0:ℝ)<B)).mpr
  have e : (N:ℝ) - (N:ℝ)^γ + S + 2 ≤ -((N:ℝ)^α) + ((N:ℝ)-4) := by linarith
  apply (few.trans_le (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) e)).trans_le
  rw [rpow_add (by norm_num : (0:ℝ) < 2),rpow_sub (by norm_num : (0:ℝ)<2),rpow_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  norm_num
  exact den

def quick (G : Graph (Fin N) Q) (b : Bool) (T : ℕ) :=
  events (fun x ↦ quartic N x = b ∧ G.Short T x)

/-- Conditional version including programs with short errors. -/
theorem power_fraction (η C α : ℝ) (pos : 0 < η) (lo : 0 < α) (hi : α < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ {T : ℕ} {Q : Type} [Fintype Q] (G : Graph (Fin n) Q) (b : Bool),
      (T:ℝ) < cutoff n → (Fintype.card Q:ℝ) ≤ (n:ℝ)^C →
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
  obtain ⟨hs,sz⟩ := real_space hn (Fintype.card_pos_iff.mpr ⟨G.source⟩) poly
  have v := bounded G b _ short hs sz err (quick G b T) (fun x hx ↦ by
    simpa only [quick,events,Finset.mem_filter,Finset.mem_univ,true_and] using hx)
  have n₀ : 0 < (n:ℝ) := by exact_mod_cast hn
  exact ⟨ne,fractional n₀ (Finset.card_pos.mpr ne) dens v (by linarith) big⟩

theorem old_cutoff :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)*rate n/52428800 ≤ cutoff n := by
  have v := tendsto_log_atTop.comp (tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ)))
  filter_upwards [eventually_ge_atTop 2,v.eventually (eventually_ge_atTop 4),
    v.eventually (logarithmic_space 2 0 (by norm_num : (0:ℝ)<1/100))]
    with n hn lg sm
  let L := log (log n)
  change 4 ≤ L at lg
  change 2*logb 2 L+0 ≤ L^((1:ℝ)/100) at sm
  have lp : 0 < L := by linarith
  have l := log_pos (by exact_mod_cast (show 1 < n by omega) : 1 < (n:ℝ))
  have h := half_two
  have y : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have q : 0 < log 2 := by linarith
  have a : log n ≤ logb 2 n := by
    rw [logb]; exact (le_div_iff₀ q).mpr (by nlinarith)
  have e : logb 2 n ≤ 2*log n := by rw [logb]; exact (div_le_iff₀ q).mpr (by nlinarith)
  have z : L ≤ log (logb 2 n) := log_le_log l a
  have b := log_le_log (l.trans_le a) e
  rw [log_mul (by norm_num) l.ne'] at b
  have c : 0 < logb 2 (logb 2 n) := div_pos (lp.trans_le z) q
  have k : logb 2 (logb 2 n) ≤ L^2 := by
    rw [logb]
    apply (div_le_iff₀ q).mpr
    change log (logb 2 n) ≤ log 2 + L at b
    nlinarith only [b,y,lg,mul_le_mul_of_nonneg_left h (_root_.sq_nonneg L),_root_.sq_nonneg (L-4)]
  have d := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) c k
  rw [logb_pow,Nat.cast_ofNat] at d
  have t : rate n ≤ loglogRate n := by
    apply sqrt_le_iff.mpr
    change 0 ≤ L^((200:ℝ)⁻¹) ∧ third n ≤ (L^((200:ℝ)⁻¹))^2
    rw [← rpow_mul_natCast lp.le,show (200:ℝ)⁻¹ * ((2:ℕ):ℝ) = 1/100 by norm_num]
    exact ⟨by positivity,d.trans (by linarith)⟩
  unfold cutoff
  have e₀ : 0 ≤ rate n := sqrt_nonneg _
  linarith [mul_le_mul_of_nonneg_left t (Nat.cast_nonneg (α:=ℝ) n),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) e₀]

/-- Failure includes rejection. For exact graphs this is precisely early acceptance. -/
def exceptions (G : Graph (Fin N) Q) (b : Bool) (u : ℝ) :=
  events (fun x ↦ quartic N x = b ∧
    ¬ (G.Accepts x ∧ ∀ w, G.Walk G.source w G.sink → Fits x w → u ≤ (w.length:ℝ)))

theorem strict_integer {u : ℝ} (pos : 0 < u) :
    (↑(⌈u⌉₊-1:ℕ) : ℝ) < u ∧ ∀ j : ℕ, (j:ℝ) < u ↔ j ≤ ⌈u⌉₊-1 := by
  have h := Nat.ceil_pos.mpr pos
  exact ⟨Nat.lt_ceil.mp (by omega), fun _ ↦ by rw [← Nat.lt_ceil]; omega⟩

theorem power_every (C α : ℝ) (lo : 0 < α) (hi : α < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ (Q : Type) [Fintype Q] (G : Graph (Fin n) Q) (b : Bool),
      (Fintype.card Q:ℝ) ≤ (n:ℝ)^C → (∀ x, G.Accepts x ↔ quartic n x = b) →
      (fiber n b).Nonempty ∧
      ∀ u : ℝ, u ≤ cutoff n →
        ((exceptions G b u).card:ℝ) / (fiber n b).card < (2:ℝ)^(-((n:ℝ)^α)) := by
  filter_upwards [eventually_ge_atTop 1,power_fraction 1 C α (by norm_num) lo hi,
    (rate_limit.comp tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop 0)]
    with n hn frac pos
  intro Q fq G b poly exactOn
  change 0 < loglogRate n at pos
  have p : 0 < cutoff n := by unfold cutoff; positivity
  let T := ⌈cutoff n⌉₊-1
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

end Branching.Program.Paper.Time
end
