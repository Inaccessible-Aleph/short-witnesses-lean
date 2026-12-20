import TripleLog
import GrowingWitness
import PaperWitnesses

/-! T counts actual literal tests, including repetitions. L may be any
nonempty set of good inputs. The threshold precedes all graph parameters. -/
noncomputable section
namespace Branching.Program.Paper.Time
open TraceBias Witness Witness.Graph Information Family.Canonical AnonymousAudit
open Real Filter
open scoped Classical

variable {N T : ℕ} {Q : Type} [Fintype Q] {η S : ℝ}

def multiplier (N T : ℕ) := ⌈(T:ℝ)/N⌉₊
def budget (N T : ℕ) (η : ℝ) :=
  max (ratio (multiplier N T)) ⌈1/η⌉₊

theorem budget_pos : 1 ≤ budget N T η := by
  unfold budget ratio
  omega

theorem clock (hn : 5 ≤ N) : T ≤ multiplier N T * N := by
  have p : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have a := (div_le_iff₀ p).mp (Nat.le_ceil ((T:ℝ)/N))
  exact_mod_cast a

def factor (N T : ℕ) (η : ℝ) : ℝ :=
  tower (1024 * budget N T η * budget N T η)

theorem big_factor : 2 ≤ factor N T η := by
  unfold factor tower
  norm_cast
  exact Nat.le_trans (Nat.le_refl (2^1)) (Nat.pow_le_pow_right (by decide)
    (show 1 ≤ 2^_ from Nat.pow_pos (by decide)))

theorem finite_real (hn : 5 ≤ N) (pos : 0 < η)
    (G : Graph (Fin N) Q) (b : Bool) (hs : 0 ≤ S)
    (size : (Fintype.card Q : ℝ) ≤ (2:ℝ)^S)
    (err : ((events (fun x ↦ G.Accepts x ∧ quartic N x ≠ b)).card : ℝ) ≤
      (2:ℝ)^((1-η)*N))
    (L : Finset (Bits (Fin N))) (ne : L.Nonempty)
    (one : ∀ x ∈ L, quartic N x = b ∧ G.Short T x) :
    (N:ℝ) ≤ factor N T η * (S + deficit N L.card + 4) := by
  have sz : Fintype.card Q ≤ 2^⌈S⌉₊ := by
    have a := size.trans (rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ) ≤ 2) (Nat.le_ceil S))
    rw [rpow_natCast] at a
    exact_mod_cast a
  have low : ∀ x ∈ L, G.Short (multiplier N T*N) x := by
    intro x hx
    obtain ⟨w,p,f,h⟩ := (one x hx).2
    exact ⟨w,p,f,h.trans (clock hn)⟩
  have high : 1/η ≤ (budget N T η : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have t := growing hn G b sz (show ratio (multiplier N T) ≤ budget N T η from le_max_left _ _)
    (event_low _ L ne low) (event_high _ pos high err)
  have u : (N:ℝ) < factor N T η * ((⌈deficit N L.card⌉₊:ℝ) + (⌈S⌉₊:ℝ) + 2) := by
    unfold factor
    exact_mod_cast t
  have f : 2 ≤ factor N T η := big_factor
  refine u.le.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
  linarith [Nat.ceil_lt_add_one (deficit_nonneg L ne),Nat.ceil_lt_add_one hs]

theorem invert_time (hn : 5 ≤ N) {x : ℝ} (hx : 4 ≤ x)
    (large : 200*(524288+(⌈1/η⌉₊:ℝ)) ≤ rate x)
    (bd : x ≤ (factor N T η)^2) : (N:ℝ) * rate x / 52428800 ≤ T := by
  have h := tower_rate hx (budget_pos (N:=N) (T:=T) (η:=η)) bd
  have hn' : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have mt : (multiplier N T:ℝ) < (T:ℝ)/N + 1 := Nat.ceil_lt_add_one (by positivity)
  have c : budget N T η ≤ 262144*(multiplier N T+1) + ⌈1/η⌉₊ := by
    unfold budget ratio
    omega
  have v : (budget N T η:ℝ) ≤ 262144*((multiplier N T:ℝ)+1)+(⌈1/η⌉₊:ℝ) :=
    by exact_mod_cast c
  have le : rate x / 52428800 ≤ (T:ℝ)/N := by linarith
  rw [mul_div_assoc,mul_comm]
  exact (le_div_iff₀ hn').mp le

def scale (N : ℕ) (S : ℝ) (a : ℕ) := (N:ℝ)/(S + deficit N a + 2)

theorem superlinear (η : ℝ) (pos : 0 < η) :
    ∃ R : ℝ, ∀ {N T : ℕ} {Q : Type} [Fintype Q] (G : Graph (Fin N) Q)
      (b : Bool) (S : ℝ), 5 ≤ N → 0 ≤ S → (Fintype.card Q : ℝ) ≤ (2:ℝ)^S →
      ((events (fun x ↦ G.Accepts x ∧ quartic N x ≠ b)).card : ℝ) ≤ (2:ℝ)^((1-η)*N) →
      ∀ L : Finset (Bits (Fin N)), L.Nonempty →
      (∀ x ∈ L, quartic N x = b ∧ G.Short T x) → R ≤ scale N S L.card →
      (N:ℝ) * rate (scale N S L.card) / 52428800 ≤ T := by
  obtain ⟨r,hr⟩ := threshold ⌈1/η⌉₊
  refine ⟨r,?_⟩
  intro N T Q fq G b S hn hs sz err L ne one large
  obtain ⟨hx,h⟩ := hr _ large
  apply invert_time hn hx h (η:=η)
  have a := finite_real hn pos G b hs sz err L ne one
  have d := deficit_nonneg L ne
  have f : 2 ≤ factor N T η := big_factor
  apply (div_le_iff₀ (by positivity : 0 < S + deficit N L.card + 2)).mpr
  apply a.trans
  rw [pow_two (factor N T η),mul_assoc (factor N T η) (factor N T η)]
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  nlinarith

end Branching.Program.Paper.Time
