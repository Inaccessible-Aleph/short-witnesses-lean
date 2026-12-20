import JointPower

/-! Direct interfaces at the hypotheses of the paper. The size bound itself
forces nonnegative space, and a sufficiently large ratio forces N ≥ 5. -/
noncomputable section
namespace Branching.Program.Paper.Joint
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
  obtain ⟨r,hr⟩ := time160 η pos
  refine ⟨max r 3,?_⟩
  intro N T Q fq G b S size err L ne ok ratio
  have a := space G size
  have d := deficit_nonneg L ne
  obtain ⟨big,h⟩ := max_le_iff.mp ratio
  unfold scale at h
  have z := (le_div_iff₀ (by linarith : 0 < S + deficit N L.card + 2)).mp h
  have n : (5:ℝ) ≤ N := by linarith
  exact hr G b S (by exact_mod_cast n) a size err L ne ok big

def U (n : ℕ) := exp ((log n)^((2:ℝ)^160)⁻¹)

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
  filter_upwards [rate_bound Joint.limit η pos,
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
  filter_upwards [at160,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)]
    with n h hn
  intro Q fq G b S size exactOn
  rw [show U n = window pace n from (window_eq hn).symm]
  exact h Q G b S (space G size) size exactOn

end Branching.Program.Paper.Joint
end
