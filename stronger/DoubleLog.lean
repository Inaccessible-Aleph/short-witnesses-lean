import ClockCube
import TimeDistribution
noncomputable section
namespace Branching.Program.Paper.Time
open TraceBias Witness Witness.Graph Family.Canonical AnonymousAudit Strong
open Real Filter
open scoped Classical

variable {N T H m D p E : ℕ} {Q : Type} [Fintype Q] {η S : ℝ}

def allowance (N T : ℕ) (η : ℝ) :=
  2^20*(multiplier N T+1)+⌈1/η⌉₊

def loglogRate (x : ℝ) := (log (log x)) ^ ((200:ℝ)⁻¹)

theorem rate_limit : Tendsto loglogRate atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : 0 < (200:ℝ)⁻¹)).comp
    (tendsto_log_atTop.comp tendsto_log_atTop)

theorem inversion (c : Scales H m D p E) {x : ℝ} (x₀ : 0 < x) (hx : 1 ≤ log x)
    (bound : x ≤ 2*(E:ℝ)^32) : loglogRate x ≤ H := by
  obtain ⟨hh,hp,pe,_⟩ := c.enough
  have ep : 0 < (E:ℝ) := by exact_mod_cast (show 0 < E by omega)
  have pp : 1 ≤ (p:ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
  have z := log_le_log x₀ bound
  rw [log_mul (by norm_num) (by positivity),log_pow,← c.logE] at z
  norm_num at z
  have l : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have r : log x ≤ 33*(p:ℝ)^4 := by
    linarith [one_le_pow₀ (n:=4) pp,
      mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ (p:ℝ)^4)]
  have y := log_le_log (by linarith : 0 < log x) r
  rw [log_mul (by norm_num) (by positivity),log_pow,← c.logp] at y
  norm_num at y
  have nd : H ≤ D := c.scales.1.trans (by have := c.scales.2.1; omega)
  have h : (1024:ℝ) ≤ H := by exact_mod_cast hh
  have d : (H:ℝ) ≤ D := by exact_mod_cast nd
  have v : (D:ℝ)*H ≤ (H:ℝ)^200 := by
    rw [c.hd,Nat.cast_pow,← pow_succ]
    exact pow_le_pow_right₀ (by linarith) (by decide)
  have le : log (log x) ≤ (H:ℝ)^200 := by
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<33),
      mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α:=ℝ) D),
      mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) D)]
  have u := rpow_le_rpow (log_nonneg hx) le (show 0 ≤ ((200:ℕ):ℝ)⁻¹ by positivity)
  rw [pow_rpow_inv_natCast (Nat.cast_nonneg _) (by decide)] at u
  simpa [loglogRate] using u

theorem finite_clock (c : Scales (allowance N T η) m D p E) (hn : 5 ≤ N) (pos : 0 < η)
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
  have high : 1/η ≤ (allowance N T η : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_left _ _))
  have t := finite_cube hn G b sz c (Nat.le_add_right _ _)
    (event_low _ L ne low) (event_high _ pos high err)
  have u : (N:ℝ) < (E:ℝ)^32 * ((⌈S⌉₊:ℝ) + (⌈deficit N L.card⌉₊:ℝ) + 2) := by
    exact_mod_cast t
  refine u.le.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  linarith [Nat.ceil_lt_add_one (deficit_nonneg L ne),Nat.ceil_lt_add_one hs]

theorem log_threshold (η : ℝ) :
    ∃ r : ℝ, ∀ x ≥ r, 0 < x ∧ 1 ≤ log x ∧
    2*(2097152+(⌈1/η⌉₊:ℝ)) ≤ loglogRate x := by
  apply eventually_atTop.mp
  filter_upwards [eventually_gt_atTop 0,tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    rate_limit.eventually (eventually_ge_atTop (2*(2097152+(⌈1/η⌉₊:ℝ))))]
    with x a b h using ⟨a,b,h⟩

theorem absorb (hn : 5 ≤ N) {x : ℝ}
    (high : 2*(2097152+(⌈1/η⌉₊:ℝ)) ≤ loglogRate x)
    (le : loglogRate x ≤ allowance N T η) :
    (N:ℝ)*loglogRate x / 2097152 ≤ T := by
  have n : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have mt : (multiplier N T:ℝ) < (T:ℝ)/N + 1 := Nat.ceil_lt_add_one (by positivity)
  unfold allowance at le
  push_cast at le
  have y : loglogRate x / 2097152 ≤ (T:ℝ)/N := by linarith
  rw [mul_div_assoc,mul_comm]
  exact (le_div_iff₀ n).mp y

/-- Only erroneous inputs with a short witness are charged.
The threshold is uniform in every graph parameter and both signs. -/
theorem double_log (η : ℝ) (pos : 0 < η) :
    ∃ R₀ : ℝ, ∀ {N T : ℕ} {Q : Type} [Fintype Q] (G : Graph (Fin N) Q)
      (b : Bool) (S : ℝ), 5 ≤ N → 0 ≤ S → (Fintype.card Q : ℝ) ≤ (2:ℝ)^S →
      ((events (fun x ↦ G.Short T x ∧ quartic N x ≠ b)).card : ℝ) ≤ (2:ℝ)^((1-η)*N) →
      ∀ L : Finset (Fin N → Bool), L.Nonempty →
      (∀ x ∈ L, quartic N x = b ∧ G.Short T x) → R₀ ≤ scale N S L.card →
      (N:ℝ) * loglogRate (scale N S L.card) / 2097152 ≤ T := by
  obtain ⟨r,hr⟩ := log_threshold η
  refine ⟨r,?_⟩
  intro N T Q fq G b S hn hs size err L ne one large
  let k := min T (Fintype.card Q - 1)
  have iff' (x) : G.Short k x ↔ G.Short T x := Time.cap G x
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
  apply absorb hn high
  apply inversion c x₀ hx
  have d := deficit_nonneg L ne
  apply (div_le_iff₀ (by positivity : 0 < S + deficit N L.card + 2)).mpr
  apply v.trans
  rw [mul_comm (2:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end Branching.Program.Paper.Time
end
