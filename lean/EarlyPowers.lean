import ClockBudgets
noncomputable section
namespace Branching.Program.Paper.Time
open TraceBias Witness Witness.Graph Family.Canonical AnonymousAudit Strong
open Real Filter
open scoped Classical

variable {N T : ℕ} {Q : Type} [Fintype Q] {η S : ℝ}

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

/-- Failure includes rejection. For exact graphs this is precisely early acceptance. -/
def exceptions (G : Graph (Fin N) Q) (b : Bool) (u : ℝ) :=
  events (fun x ↦ quartic N x = b ∧
    ¬ (G.Accepts x ∧ ∀ w, G.Walk G.source w G.sink → Fits x w → u ≤ (w.length:ℝ)))

theorem strict_integer {u : ℝ} (pos : 0 < u) :
    (↑(⌈u⌉₊-1:ℕ) : ℝ) < u ∧ ∀ j : ℕ, (j:ℝ) < u ↔ j ≤ ⌈u⌉₊-1 := by
  have h := Nat.ceil_pos.mpr pos
  exact ⟨Nat.lt_ceil.mp (by omega), fun _ ↦ by rw [← Nat.lt_ceil]; omega⟩

end Branching.Program.Paper.Time
end
