import PaperClockLayer

noncomputable section
namespace Branching.Program.Paper.ClockProof
open Finset Real Ordered History
open scoped Classical

/-! # The continuous clock proof of Lemma 4

The theorem at the end uses exactly the finite-sum statement of the separate
sampling check. No part of this import closure uses the discrete schedule.
-/

open Filter Model
open scoped Topology

def chance {n p : ℕ} (X : Cell (Fin n)) (U : Finset (Fin n))
    (f : Fin p → W n → ℕ) (B : Finset (Fin p)) (j : ℕ) :=
  (∑ x ∈ X, ((U.card.choose j:ℕ):Rat)⁻¹ *
    ∑ T ∈ U.powersetCard j,
      if (let y := fun i ↦ if i ∈ T then !(x i) else x i
          y ∈ X ∧ ∀ i ∉ B, f i y = f i x)
        then (1:Rat) else 0) / X.card

theorem real_chance {n p : ℕ} (M : Model n p) (B : List (Fin p)) (j : ℕ) :
    (chance M.X M.U M.f B.toFinset j : ℝ) = M.probability B j := by
  unfold chance probability av count
  push_cast
  congr 1
  apply sum_congr rfl
  intro x _
  congr 1
  apply sum_congr rfl
  intro T _
  unfold good Model.flip
  split_ifs <;> norm_num

theorem convert_exp {C j : ℕ} {z : ℝ} {v : Rat}
    (h : z ≤ C*log 2) (low : exp (-z*j) ≤ (v:ℝ)) : ((2:Rat)^(C*j))⁻¹ ≤ v := by
  have e : ((2:ℝ)^(C*j))⁻¹ ≤ (v:ℝ) := by
    have q := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) j)
    have y := exp_le_exp.mpr (show -((C*j:ℕ):ℝ)*log 2 ≤ -z*j by
      rw [Nat.cast_mul]; linarith)
    rw [neg_mul,exp_neg,exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2)] at y
    exact y.trans low
  apply (Rat.cast_le (K:=ℝ)).mp
  rw [Rat.cast_inv,Rat.cast_pow,Rat.cast_ofNat]
  exact e

/-- The two scale conclusions are uniform over all admissible choices of distance. -/
theorem squeeze {d b : ℕ → ℝ} {j : ℕ → ℕ} {c : ℝ}
    (cp : 0 < c) (neg : Tendsto b atTop atBot)
    (ok : ∀ᶠ n : ℕ in atTop, 0 ≤ d n ∧ 0 < j n ∧ (j n:ℝ) ≤ 2*n*exp (b n) ∧
      (d n + √n)*c ≤ j n*exp (b n)) :
    Tendsto (fun n ↦ (j n:ℝ)/n) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦ (d n + √n)/j n) atTop (𝓝 0) := by
  have lim : Tendsto (fun n ↦ exp (b n)) atTop (𝓝 0) := tendsto_exp_atBot.comp neg
  constructor
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun n ↦ 2*exp (b n)) atTop (𝓝 0) by simpa using lim.const_mul 2)
      (Eventually.of_forall fun n ↦ by positivity) ?_
    filter_upwards [ok,eventually_gt_atTop 0] with n h hn
    rw [div_le_iff₀ (by exact_mod_cast hn : (0:ℝ)<n)]
    linarith [h.2.2.1]
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun n ↦ exp (b n)/c) atTop (𝓝 0) by simpa using lim.div_const c)
      (ok.mono fun n h ↦ div_nonneg (add_nonneg h.1 (sqrt_nonneg _)) (Nat.cast_nonneg _)) ?_
    filter_upwards [ok] with n h
    have jp : (0:ℝ)<j n := by exact_mod_cast h.2.1
    rw [div_le_div_iff₀ jp cp,mul_comm (exp _)]
    exact h.2.2.2

/-- General ordered-label lemma, using the exponential clocks of §8.2. -/
theorem clock_lemma4 (K₀ δ : ℝ) (hk : 1 ≤ K₀) (pos : 0 < δ) (_max : δ < 1) :
    ∃ C : ℕ, 0 < C ∧
      ∀ (p : ℕ → ℕ) (Ω : ∀ n, Finset (Fin n → Bool)) (U : ∀ n, Finset (Fin n))
        (f : ∀ n, Fin (p n) → (Fin n → Bool) → ℕ) (c : ∀ n, Fin (p n) → ℕ → Fin n → Option Bool),
      Tendsto p atTop atTop →
      Tendsto (fun n : ℕ ↦ ((n:ℝ) - logb 2 (Ω n).card) / n) atTop (𝓝 0) →
      (∀ᶠ n in atTop, (Ω n).Nonempty ∧ n ≤ 2*(U n).card ∧
        (∀ i, ∀ x ∈ Ω n, ∀ v e, c n i (f n i x) v = some e → x v = e) ∧
        (∀ i, ∀ x ∈ Ω n, ∀ y ∈ Ω n, f n i x < f n i y →
          ∃ v e, c n i (f n i x) v = some e ∧ y v ≠ e) ∧
        ∀ x ∈ Ω n, ((∑ i, (Finset.univ.filter fun v ↦
          (c n i (f n i x) v).isSome).card : ℕ) : ℝ) ≤ K₀*(U n).card) →
      ∃ (B : ∀ n, Finset (Fin (p n))) (j : ℕ → ℕ),
        Tendsto (fun n ↦ (j n : ℝ)/n) atTop (𝓝 0) ∧
        Tendsto (fun n : ℕ ↦ ((n:ℝ) - logb 2 (Ω n).card + Real.sqrt n)/j n)
          atTop (𝓝 0) ∧
        ∀ᶠ n in atTop, ((B n).card : ℝ) ≤ δ*p n ∧ 0 < j n ∧ j n ≤ (U n).card ∧
          ((2:Rat)^(C*j n))⁻¹ ≤
            (∑ x ∈ Ω n, (((U n).card.choose (j n) : ℕ) : Rat)⁻¹ *
              ∑ T ∈ (U n).powersetCard (j n),
                (if (let y := fun i ↦ if i ∈ T then !(x i) else x i
                     y ∈ Ω n ∧ ∀ i ∉ B n, f n i y = f n i x)
                  then (1:Rat) else 0)) / (Ω n).card := by
  obtain ⟨P⟩ := prepare hk pos
  have l := log_pos (show (1:ℝ)<2 by norm_num)
  let C := ⌈(4/rate P.w)/log 2⌉₊
  have rp := P.rp
  have cp : 0 < C := Nat.ceil_pos.mpr (by positivity)
  have bound : 4/rate P.w ≤ C*log 2 := (div_le_iff₀ l).mp (Nat.le_ceil _)
  refine ⟨C,cp,?_⟩
  intro p Ω U f c many small raw
  let d := fun n : ℕ ↦ (n:ℝ)-bits (Ω n)
  let b := fun n : ℕ ↦ log ((d n + √n)/(U n).card)/4
  have neg : Tendsto b atTop atBot :=
    window d (fun n ↦ (U n).card) small (raw.mono fun n e ↦
      ⟨nonnegative _ e.1,e.2.1⟩)
  let ok := fun n (B : Finset (Fin (p n))) (j : ℕ) ↦
    ((B.card:ℝ) ≤ δ*p n ∧ 0 < j ∧ j ≤ (U n).card ∧
      ((2:Rat)^(C*j))⁻¹ ≤ chance (Ω n) (U n) (f n) B j) ∧
    ((j:ℝ) ≤ 2*n*exp (b n) ∧ (d n + √n)*lower P.w ≤ j*exp (b n))
  have event : ∀ᶠ n : ℕ in atTop, ∃ B j, ok n B j := by
    filter_upwards [raw,ready P pos many neg,eventually_gt_atTop 0] with n e v hn
    obtain ⟨ne,half,correct,later,total⟩ := e
    let M : Model n (p n) := ⟨Ω n,U n,f n,c n,ne,correct,later⟩
    obtain ⟨B,j,cardB,jp,ju,hi,lo,mass⟩ :=
      M.obtain_layer P pos hn (show 0 < (U n).card by omega) total v
    rw [← real_chance] at mass
    exact ⟨B.toFinset,j,⟨cardB,jp,ju,convert_exp bound mass⟩,hi,lo⟩
  have pick (n : ℕ) : ∃ B j, (∃ B j, ok n B j) → ok n B j := by
    by_cases h : ∃ B j, ok n B j
    · obtain ⟨B,j,u⟩ := h
      exact ⟨B,j,fun _ ↦ u⟩
    exact ⟨∅,0,fun e ↦ (h e).elim⟩
  choose B j hj using pick
  have ev : ∀ᶠ n in atTop, ok n (B n) (j n) := event.mono fun n e ↦ hj n e
  have sc := squeeze (d:=d) (j:=j) P.lp neg ((ev.and raw).mono fun n e ↦
    ⟨nonnegative _ e.2.1,e.1.1.2.1,e.1.2⟩)
  exact ⟨B,j,sc.1,sc.2,ev.mono fun _ e ↦ e.1⟩

end Branching.Program.Paper.ClockProof
