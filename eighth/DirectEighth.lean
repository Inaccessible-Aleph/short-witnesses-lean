import EighthTime
import Endpoint
import ZeroSlice
import UnitTail
import PaperPrediction

/- Independent, statement-level comparison of the revised paper.
   The events below are written directly in terms of finite walks and lists. -/
noncomputable section
namespace Branching.Program.Paper.DirectEighth
open Family.Canonical Family.Formula TraceBias Witness Real Filter
open scoped Classical

abbrev Input (n : ℕ) := Fin n → Bool

def count {n : ℕ} (E : Input n → Prop) : ℝ :=
  ((Finset.univ.filter E).card:ℝ)

def within {n : ℕ} {Q : Type} (G : Graph (Fin n) Q) (t : ℕ) (x : Input n) :=
  ∃ w : List (Fin n × Bool), G.Walk G.source w G.sink ∧
    (∀ l ∈ w, x l.1 = l.2) ∧ w.length ≤ t

def ratio (n : ℕ) (S : ℝ) (L : Finset (Input n)) :=
  (n:ℝ) / (S + ((n:ℝ) - logb 2 L.card) + 2)

theorem paper_time (η : ℝ) (hη : 0 < η) :
    ∃ R₀ : ℝ, ∀ {N T : ℕ} {Q : Type} [Fintype Q] (G : Graph (Fin N) Q)
      (b : Bool) (S : ℝ), (Fintype.card Q:ℝ) ≤ (2:ℝ)^S →
      count (fun x ↦ within G T x ∧ quartic N x ≠ b) ≤ (2:ℝ)^((1-η)*N) →
      ∀ L : Finset (Input N), L.Nonempty →
      (∀ x ∈ L, quartic N x = b ∧ within G T x) → R₀ ≤ ratio N S L →
      (N:ℝ) * log (log (ratio N S L)) ^ ((1:ℝ)/8) / (2:ℝ)^21 ≤ T := by
  rw [one_div,show (2:ℝ)^21 = 2097152 by norm_num]
  exact Eighth.time_bound η hη

theorem paper_pair {a : ℝ → ℝ} (ha : Tendsto a atTop atTop) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ {T : ℕ} {Q : Type} [Fintype Q] (G : Graph (Fin n) Q)
      (b : Bool) (S : ℝ), (T:ℝ) < (n:ℝ) * a n / (2:ℝ)^22 →
      (Fintype.card Q:ℝ) ≤ (2:ℝ)^S →
      count (fun x ↦ within G T x ∧ quartic n x ≠ b) ≤ (2:ℝ)^((1-η)*n) →
      (∃ x, quartic n x = b) ∧
      count (fun x ↦ quartic n x = b ∧ within G T x) / (2:ℝ)^n <
        (2:ℝ)^(S + 2 - (n:ℝ)/exp (exp ((a n / 2)^8))) ∧
      count (fun x ↦ quartic n x = b ∧ within G T x) / count (fun x ↦ quartic n x = b) <
        (2:ℝ)^(S + 6 - (n:ℝ)/exp (exp ((a n / 2)^8))) := by
  rw [show (2:ℝ)^22 = 4194304 by norm_num]
  filter_upwards [Eighth.rate_bound ha η hη] with n h
  intro T Q fq G b S t size bad
  obtain ⟨⟨x,hx⟩,v⟩ := h G b S t size bad
  exact ⟨⟨x,in_fiber.mp hx⟩,v⟩

theorem paper_slice {N : ℕ} (h : 4096 ≤ N/5) :
    ∃ i ∈ left N, ∀ b : Bool, ∃ (Q : Type) (_fq : Fintype Q)
      (G : Graph (Fin N) Q) (ρ : Q → ℕ),
      (∀ q e z, G.edge q e z → ρ z < ρ q) ∧ Fintype.card Q ≤ 8192*N^6 ∧
      (∀ x, G.Accepts x ↔ quartic N x = b) ∧
      (∀ x : Input N, ((∀ j ∈ left N, x j = true ↔ j = i) ∧ quartic N x = b) → within G N x) ∧
      (fiber N b).Nonempty ∧
      (2:ℝ)^(-((N/5:ℕ):ℝ)-3) ≤
        count (fun x ↦ quartic N x = b ∧ within G N x) / count (fun x ↦ quartic N x = b) := by
  exact Fast.finite_unit h

theorem paper_obstruction {c : ℝ} (hc : 1/5 ≤ c) :
    ∀ᶠ n : ℕ in atTop, ∀ b : Bool,
      ∃ (Q : Type) (_fq : Fintype Q) (G : Graph (Fin n) Q) (ρ : Q → ℕ),
        (∀ a l d, G.edge a l d → ρ d < ρ a) ∧ Fintype.card Q ≤ 73728*n^6 + 2 ∧
        (∀ x, G.Accepts x ↔ quartic n x = b) ∧ (fiber n b).Nonempty ∧
        (2:ℝ)^(-(c*n)) <
          count (fun x ↦ quartic n x = b ∧
            ¬ (G.Accepts x ∧ ∀ w, G.Walk G.source w G.sink → Fits x w →
              (n:ℝ)*log (log n)^((1:ℝ)/8)/2^22 ≤ (w.length:ℝ))) /
          count (fun x ↦ quartic n x = b) := by
  filter_upwards [eventually_ge_atTop 20480,
    (Eighth.limit.comp tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop 4194304)]
    with n hn high
  intro b
  have a : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have u : (n:ℝ) < Eighth.atRate Eighth.pace n := (lt_div_iff₀ (by norm_num : (0:ℝ)<4194304)).mpr
    (mul_lt_mul_of_pos_left high a)
  rw [one_div,show (2:ℝ)^22 = 4194304 by norm_num]
  exact Nine.endpoint hc (by omega) u b

open TraceBias.Cube Strong Branching.Program.Dyadic Review Witness.Graph

/-- Padding is internal. The multiplier and negative allowance refer to the unpadded h. -/
theorem paper_finite {N S t d h : ℕ} {Q : Type} [Fintype Q]
    (hn : 5 ≤ N) (G : Graph (Fin N) Q) (b : Bool) (size : Fintype.card Q ≤ 2^S)
    (ht : 2^20*(t+1) ≤ h)
    (good : ((2:Rat)^d)⁻¹ ≤ probability (G.Short (t*N)))
    (err : probability (fun x ↦ G.Accepts x ∧ quartic N x ≠ b) ≤ ((2:Rat)^(N/h))⁻¹) :
    ∃ m r p W : ℕ, Scales8 (h+2^360) m r p W ∧ N < W^32*(S+d+2) := by
  have e : ∃ m r p W, Scales8 (h+2^360) m r p W :=
    ⟨_,_,_,_,Nat.le_add_left _ _,rfl,rfl,rfl,rfl⟩
  obtain ⟨m,r,p,W,c⟩ := e
  refine ⟨_,_,_,_,c,finite_cube8 hn G b size c (ht.trans (Nat.le_add_right _ _)) good
    (err.trans ?_)⟩
  have le : N/(h+2^360) ≤ N/h :=
    Nat.div_le_div_left (Nat.le_add_right _ _) (by omega)
  rw [← one_div,← one_div]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) le)

end Branching.Program.Paper.DirectEighth
end
