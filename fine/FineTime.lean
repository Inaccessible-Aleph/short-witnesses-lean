import FineClock
import FineRate
import EarlyPowers
import SymbolConversion

/-! Inversion of the finite clock inequality and the joint time and mass bound.
The error event uses the same integer cutoff as the fast positives. -/
noncomputable section
namespace Branching.Program.Paper.Fine
open Branching.Program Branching.Program.Witness Branching.Program.Family.Canonical
open Branching.Program.Paper Branching.Program.Paper.Time Branching.Program.Strong
open Real Filter AnonymousAudit TraceBias
open Branching.Program.Symbol
open scoped Classical

variable {N T H m D p E : ℕ} {Q : Type} [Fintype Q] {η S : ℝ}

def allowanceFine (N T : ℕ) (η : ℝ) :=
  2^20*(multiplier N T+1)+2^360+⌈1/η⌉₊

theorem finite_clockFine (c : FineScales (allowanceFine N T η) m D p E) (hn : 5 ≤ N) (pos : 0 < η)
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
  have high : 1/η ≤ (allowanceFine N T η : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_left _ _))
  have t := finite_cube_fine hn G b sz c (by unfold allowanceFine; omega)
    (event_low _ L ne low) (event_high _ pos high err)
  have u : (N:ℝ) < (E:ℝ)^32 * ((⌈S⌉₊:ℝ) + (⌈deficit N L.card⌉₊:ℝ) + 2) := by
    exact_mod_cast t
  refine u.le.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  linarith [Nat.ceil_lt_add_one (deficit_nonneg L ne),Nat.ceil_lt_add_one hs]

theorem invertFine (c : FineScales H m D p E) {x : ℝ} (x₀ : 0 < x) (hx : 1 ≤ log x)
    (hL : 1 ≤ log (log (log x)))
    (bound : x ≤ 2*(E:ℝ)^32) : pace x ≤ 16777216*(H:ℝ) := by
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
  rw [c.hd,Nat.cast_mul,Nat.cast_pow] at small
  norm_num at small
  let L := log (log x)
  have ll0 : 0 ≤ L := log_nonneg hx
  have v : √L ≤ 20*(m:ℝ) := by
    apply (sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    unfold L
    linarith [_root_.sq_nonneg (m:ℝ)]
  have big : (1024:ℝ) ≤ H := by exact_mod_cast hh
  change 1 ≤ log L at hL
  change √L / log L ≤ _
  apply (div_le_iff₀ (by linarith : 0 < log L)).mpr
  rcases le_total L (H:ℝ) with low|high
  · have wh : √L ≤ (H:ℝ) := (sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩)
    linarith [mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg (α:=ℝ) H)]
  have ph : 0 < (H:ℝ) := by linarith
  have u := Nat.ceil_lt_add_one (log_nonneg (show 1 ≤ 2*(H:ℝ) by linarith))
  have lu := log_mul (by norm_num : (2:ℝ) ≠ 0) ph.ne'
  have z : (⌈log (2*(H:ℝ))⌉₊:ℝ) ≤ 3*log L := by linarith [log_le_log ph high,lu]
  rw [c.hm,ClockProof.distance,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat] at v
  linarith [mul_le_mul_of_nonneg_left z ph.le, mul_nonneg ph.le (by linarith : 0 ≤ log L)]

set_option exponentiation.threshold 400 in
/-- Double-logarithmic time from short errors, uniformly in the multiplier. -/
theorem timeFine (η : ℝ) (pos : 0 < η) :
    ∃ R₀ : ℝ, ∀ {N T : ℕ} {Q : Type} [Fintype Q] (G : Graph (Fin N) Q)
      (b : Bool) (S : ℝ), 5 ≤ N → 0 ≤ S → (Fintype.card Q : ℝ) ≤ (2:ℝ)^S →
      ((events (fun x ↦ G.Short T x ∧ quartic N x ≠ b)).card : ℝ) ≤ (2:ℝ)^((1-η)*N) →
      ∀ L : Finset (Fin N → Bool), L.Nonempty →
      (∀ x ∈ L, quartic N x = b ∧ G.Short T x) → R₀ ≤ scale N S L.card →
      (N:ℝ) * pace (scale N S L.card) / 35184372088832 ≤ T := by
  have ev : ∀ᶠ x : ℝ in atTop, 0 < x ∧ 1 ≤ log x ∧ 1 ≤ log (log (log x)) ∧
      33554432*(2097152+2^360+(⌈1/η⌉₊:ℝ)) ≤ pace x := by
    filter_upwards [eventually_gt_atTop 0,tendsto_log_atTop.eventually (eventually_ge_atTop 1),
      (tendsto_log_atTop.comp ll_lim).eventually (eventually_ge_atTop 1),
      limit.eventually (eventually_ge_atTop (33554432*(2097152+2^360+(⌈1/η⌉₊:ℝ))))]
      with x a b l h using ⟨a,b,l,h⟩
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
  have ex : ∃ m D p E, FineScales (allowanceFine N T η) m D p E := by
    have hh : 2^360 ≤ allowanceFine N T η := by unfold allowanceFine; omega
    exact ⟨_,_,_,_,hh,rfl,rfl,rfl,rfl⟩
  obtain ⟨m,D,p,E,c⟩ := ex
  have v := finite_clockFine c hn pos (trim G k) b (add_nonneg hs hs) sz er L ne accepted
  obtain ⟨x₀,hx,hl,high⟩ := hr _ large
  have bd : pace (scale N S L.card) ≤ 16777216*(allowanceFine N T η:ℝ) := by
    apply invertFine c x₀ hx hl
    have d := deficit_nonneg L ne
    apply (div_le_iff₀ (by positivity : 0 < S + deficit N L.card + 2)).mpr
    apply v.trans
    rw [mul_comm (2:ℝ),mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have n : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have mt : (multiplier N T:ℝ) < (T:ℝ)/N + 1 := Nat.ceil_lt_add_one (by positivity)
  unfold allowanceFine at bd
  push_cast at bd
  have le : pace (scale N S L.card) / 35184372088832 ≤ (T:ℝ)/N := by linarith
  rw [mul_div_assoc,mul_comm]
  exact (le_div_iff₀ n).mp le

end Branching.Program.Paper.Fine
end
