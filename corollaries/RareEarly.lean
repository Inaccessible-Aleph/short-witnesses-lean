import HardInput
/- Review addendum. Uniform upper bound on the size of ANY set of early positives. -/
noncomputable section
namespace SecondLook
open Branching.Program Branching.Program.Witness Branching.Program.Family.Canonical
open Branching.Program.Paper Branching.Program.Paper.Time Real
open scoped Classical

theorem rare_early (η : ℝ) (pos : 0 < η) :
    ∃ R₀ : ℝ, ∀ {n : ℕ} {Q : Type} [Fintype Q] (G : Graph (Fin n) Q)
      (b : Bool) (S : ℝ), 5 ≤ n → R₀ ≤ n → 0 ≤ S → (Fintype.card Q : ℝ) ≤ (2:ℝ)^S →
      ((events (fun x ↦ G.Accepts x ∧ quartic n x ≠ b)).card:ℝ) ≤ (2:ℝ)^((1-η)*n) →
      ∀ L : Finset (Fin n → Bool),
      (∀ x ∈ L, quartic n x = b ∧ ∃ w, G.Walk G.source w G.sink ∧ Fits x w ∧
        (w.length:ℝ) < n * rate n / 52428800) →
      (L.card:ℝ) < (2:ℝ)^((n:ℝ) - √(n:ℝ) + S + 4) := by
  obtain ⟨r,hr⟩ := threshold ⌈1/η⌉₊
  refine ⟨r,?_⟩
  intro n Q fq G b S hn big hs sz err L one
  rcases L.eq_empty_or_nonempty with e | ne
  · rw [e,Finset.card_empty,Nat.cast_zero]
    positivity
  have card : (0:ℝ) < L.card := by exact_mod_cast Finset.card_pos.mpr ne
  apply (logb_lt_iff_lt_rpow (by norm_num : (1:ℝ)<2) card).mp
  by_contra! bad
  have h : S + deficit n L.card + 4 ≤ √(n:ℝ) := by unfold deficit; linarith
  obtain ⟨hx,hy⟩ := hr n big
  have pn : 0 < (n:ℝ) := by linarith
  obtain ⟨x,hx',hard⟩ := attain G ne ((n:ℝ) * rate n / 52428800) (by
    intro T short
    have a := finite_real hn pos G b hs sz err L ne (fun x hx ↦ ⟨(one x hx).1,short x hx⟩)
    have f : 2 ≤ factor n T η := big_factor
    have q := a.trans (mul_le_mul_of_nonneg_left h (show 0 ≤ factor n T η by linarith))
    have le : √(n:ℝ) ≤ factor n T η := by
      apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr pn)
      rwa [Real.mul_self_sqrt pn.le]
    exact invert_time hn hx hy (sqrt_le_iff.mp le).2)
  obtain ⟨_,w,p,f,c⟩ := one x hx'
  exact c.not_ge (hard w p f)

#print axioms rare_early
end SecondLook
