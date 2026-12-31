import ProtectedExtraction
import CommonDeadline

/-! Invert a single exponential in the square of the logarithmically weighted budget. -/
noncomputable section
namespace Branching.Program.SuperlinearTime
open Branching.Program Branching.Program.Witness Branching.Program.Family.Canonical
open Branching.Program Branching.Program.Time Branching.Program.Strong
open Real Filter CutoffEstimates TraceBias
open scoped Classical
set_option exponentiation.threshold 400

variable {N T H m D p E : ℕ} {Q : Type} [Fintype Q] {η S : ℝ}

/-- Square root of the natural logarithm divided by its iterated logarithm. -/
def rootRate (x : ℝ) := √(log x) / log (log x)

/-- The time multiplier diverges. -/
theorem rootLimit : Tendsto rootRate atTop atTop := grows.comp tendsto_log_atTop

set_option maxHeartbeats 1400000 in
/-- Apply the finite estimate to a covered set before time inversion. -/
theorem finite_protected_bound (c : PropagationScales (time_allowance N T η) m D p E)
    (hn : 5 ≤ N) (pos : 0 < η)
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
  have high : 1/η ≤ (time_allowance N T η : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_left _ _))
  have t := finite_cube_protected hn G b sz c (by unfold time_allowance; omega)
    (event_low _ L ne low) (event_high _ pos high err)
  have u : (N:ℝ) < (E:ℝ)^32 * ((⌈S⌉₊:ℝ) + (⌈deficit N L.card⌉₊:ℝ) + 2) := by
    exact_mod_cast t
  refine u.le.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  linarith [Nat.ceil_lt_add_one (deficit_nonneg L ne),Nat.ceil_lt_add_one hs]

set_option maxHeartbeats 1400000 in
/-- Bound the time multiplier using the logarithm of the space scale. -/
theorem invertPropagation (c : PropagationScales H m D p E) {x : ℝ} (x₀ : 0 < x) (hx : 1 ≤ log x)
    (hL : 1 ≤ log (log x))
    (bound : x ≤ 2*(E:ℝ)^32) : rootRate x ≤ 2^280*(H:ℝ) := by
  obtain ⟨hh,hp,pe,_⟩ := c.enough
  have ep : 0 < (E:ℝ) := by exact_mod_cast (show 0 < E by omega)
  have z := log_le_log x₀ bound
  rw [log_mul (by norm_num) (by positivity),log_pow,← c.logE] at z
  have l : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have d : 1 ≤ (D:ℝ) := by
    have e := c.scales
    exact_mod_cast (show 1 ≤ D by omega)
  have b : log x ≤ 2^54*(D:ℝ) := by
    norm_num at z
    linarith only [d,z,l,mul_le_mul_of_nonneg_left l (show 0 ≤ (D:ℝ) by positivity)]
  let L := log x
  have h : 1 ≤ L := hx
  rw [c.hd,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at b
  have v : √L ≤ 2^31*(m:ℝ) := sqrt_le_iff.mpr ⟨by positivity,by
    unfold L
    linarith only [b,_root_.sq_nonneg (m:ℝ)]⟩
  have big : (1024:ℝ) ≤ H := by exact_mod_cast hh
  change 1 ≤ log L at hL
  change √L / log L ≤ _
  apply (div_le_iff₀ (by linarith : 0 < log L)).mpr
  rcases le_total L (H:ℝ) with low|high
  · have m₁ : √L ≤ (H:ℝ) := sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
    linarith [mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg (α:=ℝ) H)]
  have ph : 0 < (H:ℝ) := by linarith
  have u := Nat.ceil_lt_add_one (log_nonneg (show 1 ≤ 2*(H:ℝ) by linarith))
  have lu := log_mul (by norm_num : (2:ℝ) ≠ 0) ph.ne'
  have y : (⌈log (2*(H:ℝ))⌉₊:ℝ) ≤ 3*log L := by linarith [log_le_log ph high,lu]
  rw [c.hm,ClockEntropy.distance] at v
  push_cast at v
  linarith only [v,mul_le_mul_of_nonneg_left y ph.le,mul_nonneg ph.le (by linarith : 0 ≤ log L)]

set_option maxHeartbeats 1400000 in
/-- Enforce the common deadline and invert the finite graph bound. -/
theorem protected_lower_bound (η : ℝ) (pos : 0 < η) :
    ∃ R₀ : ℝ, ∀ {N T : ℕ} {Q : Type} [Fintype Q] (G : Graph (Fin N) Q)
      (b : Bool) (S : ℝ), 5 ≤ N → 0 ≤ S → (Fintype.card Q : ℝ) ≤ (2:ℝ)^S →
      ((events (fun x ↦ G.Short T x ∧ quartic N x ≠ b)).card : ℝ) ≤ (2:ℝ)^((1-η)*N) →
      ∀ L : Finset (Fin N → Bool), L.Nonempty →
      (∀ x ∈ L, quartic N x = b ∧ G.Short T x) → R₀ ≤ scale N S L.card →
      (N:ℝ) * rootRate (scale N S L.card) / 2^301 ≤ T := by
  have ev : ∀ᶠ x : ℝ in atTop, 0 < x ∧ 1 ≤ log x ∧ 1 ≤ log (log x) ∧
      2^281*(2097152+2^360+(⌈1/η⌉₊:ℝ)) ≤ rootRate x := by
    filter_upwards [eventually_gt_atTop 0,tendsto_log_atTop.eventually (eventually_ge_atTop 1),
      ll_lim.eventually (eventually_ge_atTop 1),
      rootLimit.eventually (eventually_ge_atTop (2^281*(2097152+2^360+(⌈1/η⌉₊:ℝ))))]
      with x a b l h using ⟨a,b,l,h⟩
  obtain ⟨r,hr⟩ := eventually_atTop.mp ev
  refine ⟨r,?_⟩
  intro N T Q fq G b S hn hs size err L ne one large
  let k := min T (Fintype.card Q - 1)
  have iff' (x) : G.Short k x ↔ G.Short T x := Branching.Program.Time.cap G x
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
  have ex : ∃ m D p E, PropagationScales (time_allowance N T η) m D p E := by
    have hh : 2^360 ≤ time_allowance N T η := by unfold time_allowance; omega
    exact ⟨_,_,_,_,hh,rfl,rfl,rfl,rfl⟩
  obtain ⟨m,D,p,E,c⟩ := ex
  have v := finite_protected_bound c hn pos (trim G k) b (add_nonneg hs hs) sz er L ne accepted
  obtain ⟨x₀,hx,hl,high⟩ := hr _ large
  have bd : rootRate (scale N S L.card) ≤ 2^280*(time_allowance N T η:ℝ) := by
    apply invertPropagation c x₀ hx hl
    have d := deficit_nonneg L ne
    apply (div_le_iff₀ (by positivity : 0 < S + deficit N L.card + 2)).mpr
    apply v.trans
    rw [mul_comm (2:ℝ),mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have n : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have mt : (multiplier N T:ℝ) < (T:ℝ)/N + 1 := Nat.ceil_lt_add_one (by positivity)
  unfold time_allowance at bd
  push_cast at bd
  have le : rootRate (scale N S L.card) / 2^301 ≤ (T:ℝ)/N := by linarith
  rw [mul_div_assoc,mul_comm]
  exact (le_div_iff₀ n).mp le

set_option maxHeartbeats 1400000 in
/-- A large ratio already forces the elementary size conditions. -/
theorem root_bound (η : ℝ) (pos : 0 < η) :
    ∃ R₀ : ℝ, ∀ {N T : ℕ} {Q : Type} [Fintype Q] (G : Graph (Fin N) Q)
      (b : Bool) (S : ℝ), (Fintype.card Q : ℝ) ≤ (2:ℝ)^S →
      ((events (fun x ↦ G.Short T x ∧ quartic N x ≠ b)).card : ℝ) ≤ (2:ℝ)^((1-η)*N) →
      ∀ L : Finset (Bits (Fin N)), L.Nonempty →
      (∀ x ∈ L, quartic N x = b ∧ G.Short T x) → R₀ ≤ scale N S L.card →
      (N:ℝ) * rootRate (scale N S L.card) / 2^301 ≤ T := by
  obtain ⟨r,hr⟩ := protected_lower_bound η pos
  refine ⟨max r 3,?_⟩
  intro N T Q fq G b S size err L ne ok ratio
  have a := nonnegativeSpace G size
  have d := deficit_nonneg L ne
  obtain ⟨big,h⟩ := max_le_iff.mp ratio
  unfold scale at h
  have z := (le_div_iff₀ (by linarith : 0 < S + deficit N L.card + 2)).mp h
  have n : (5:ℝ) ≤ N := by linarith
  exact hr G b S (by exact_mod_cast n) a size err L ne ok big

end Branching.Program.SuperlinearTime

namespace Branching.Program.WitnessTimeBounds
open Family.Canonical Family.Formula TraceBias Witness Real Filter WitnessEvents
open scoped Classical

set_option maxHeartbeats 1400000 in
/-- The same deadline bounds positive witnesses and counts distinct false positives. -/
theorem protectedDeadline (η : ℝ) (hη : 0 < η) :
    ∃ R₀ : ℝ, ∀ {N T : ℕ} {Q : Type} [Fintype Q] (G : Graph (Fin N) Q)
      (b : Bool) (S : ℝ), (Fintype.card Q:ℝ) ≤ (2:ℝ)^S →
      count (fun x ↦ within G T x ∧ quartic N x ≠ b) ≤ (2:ℝ)^((1-η)*N) →
      ∀ L : Finset (Input N), L.Nonempty →
      (∀ x ∈ L, quartic N x = b ∧ within G T x) → R₀ ≤ ratio N S L →
      (N:ℝ) * (√(log (ratio N S L)) / log (log (ratio N S L))) / (2:ℝ)^301 ≤ T := by
  exact SuperlinearTime.root_bound η hη

end Branching.Program.WitnessTimeBounds
end
