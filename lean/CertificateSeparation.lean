import InvisibleChanges
import LayerScale
import DensityRounding

/-!
# Lemma 4: many changes invisible to most lists

All constants are selected before the sequence of instances. The only cost
hypothesis counts all certificate literals at the realized input. The proof
uses a bounded number of groups and the discrete disclosure theorem.
-/
noncomputable section
namespace Branching.Program.Information.Invisible
open Filter Real Branching.Program Branching.Program.Dyadic
open scoped Topology Classical

private theorem rounded_density {n : ℕ} (X : Finset (Word n)) (ne : X.Nonempty) :
    2^n ≤ 2^⌈deficit n X.card⌉₊ * X.card := by
  let d := ⌈deficit n X.card⌉₊
  have v : 0 < (X.card:ℝ) := by exact_mod_cast ne.card_pos
  have e : (n:ℝ) - d ≤ logb 2 X.card := by
    have h : (n:ℝ) - logb 2 X.card ≤ d := Nat.le_ceil (deficit n X.card)
    linarith
  have u := (le_logb_iff_rpow_le (by norm_num : (1:ℝ)<2) v).mp e
  rw [rpow_sub (by norm_num : (0:ℝ)<2),rpow_natCast,rpow_natCast,
    div_le_iff₀ (by positivity),mul_comm] at u
  exact_mod_cast u

private theorem omitted_bound {D b p : ℕ} {δ : ℝ}
    (h : 1 / (D:ℝ) ≤ δ) (hd : 0 < D) (e : D*b ≤ p) :
    (b:ℝ) ≤ δ*p := by
  have d : 0 < (D:ℝ) := by exact_mod_cast hd
  have k : (D:ℝ)*b ≤ p := by exact_mod_cast e
  apply le_trans _ (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg p))
  rw [one_div,inv_mul_eq_div,le_div_iff₀ d,mul_comm]
  exact k

/-- General ordered-label lemma. The input set, coordinate set, number of
labels, class numbers and literal masks may all depend on the input length.
Class numbers implement an arbitrary finite linear order on the classes.
The returned B and j depend on the instance, never on either random draw. -/
theorem lemma4 (K₀ δ : ℝ) (pos : 0 < δ) :
    ∃ C : ℕ, 0 < C ∧
      ∀ (p : ℕ → ℕ) (Ω : ∀ n, Finset (Word n)) (U : ∀ n, Finset (Fin n))
        (f : ∀ n, Labels n (p n)) (c : ∀ n, Certificates n (p n)),
      Tendsto p atTop atTop →
      Tendsto (fun n : ℕ ↦ ((n:ℝ) - logb 2 (Ω n).card) / n) atTop (𝓝 0) →
      (∀ᶠ n in atTop, (Ω n).Nonempty ∧ n ≤ 2*(U n).card ∧
        Ordered (Ω n) (f n) (c n) ∧
        ∀ x ∈ Ω n, (totalLength (f n) (c n) x : ℝ) ≤ K₀*(U n).card) →
      ∃ (B : ∀ n, Finset (Fin (p n))) (j : ℕ → ℕ),
        Tendsto (fun n ↦ (j n : ℝ)/n) atTop (𝓝 0) ∧
        Tendsto (fun n : ℕ ↦ ((n:ℝ) - logb 2 (Ω n).card + Real.sqrt n)/j n)
          atTop (𝓝 0) ∧
        ∀ᶠ n in atTop, ((B n).card : ℝ) ≤ δ*p n ∧ 0 < j n ∧ j n ≤ (U n).card ∧
          ((2:Rat)^(C*j n))⁻¹ ≤ probability (Ω n) (U n) (f n) (B n) (j n) := by
  obtain ⟨r,hr⟩ := exists_nat_one_div_lt pos
  let D := r+1
  have hd : 0 < D := Nat.succ_pos _
  have cut : 1/(D:ℝ) ≤ δ := by simpa [D] using hr.le
  let K := ⌈K₀⌉₊
  let A := 2*D*(8192*K+1)
  have ha : 1 ≤ A := by change 0 < A; unfold A; positivity
  let q := slotCount A
  let b := blueCount A
  let S := spacing (q+7)
  let M : ℕ := 2^(height q)
  have hs : 0 < S := Nat.mul_pos (p2 _) (Nat.succ_pos _)
  have hb : 0 < b := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 1024) ha) (p2 _)
  have plan : Schedule q b := initialSchedule ha
  have room : 2*D*(8192*K+1)*b ≤ q := (slot_eq A).symm.le
  refine ⟨3*S,Nat.mul_pos (by decide : 0 < 3) hs,?_⟩
  intro p Ω U f c many small orig
  let Δ := fun n ↦ deficit n (Ω n).card
  have dn : ∀ᶠ n in atTop, 0 ≤ Δ n :=
    orig.mono fun n hn ↦ deficit_nonneg (Ω n) hn.1
  obtain ⟨l,bounds,lim⟩ := scales Δ (16*q+16+S) M dn small
  let ok := fun n (B : Finset (Fin (p n))) (s : ℕ) ↦
    ((B.card:ℝ) ≤ δ*p n) ∧ 0 < s ∧ l n ≤ S*s ∧ s ≤ M*l n ∧ s ≤ (U n).card ∧
      tiny (3*S*s) ≤ probability (Ω n) (U n) (f n) B s
  have w : ∀ᶠ n in atTop, ∃ B s, ok n B s := by
    filter_upwards [orig,bounds,many.eventually (eventually_ge_atTop q)] with n data h hp
    obtain ⟨ne,u,ord,total⟩ := data
    have budget (x : Word n) (hx : x ∈ Ω n) :
        totalLength (f n) (c n) x ≤ K*(U n).card := by
      have v := (total x hx).trans
        (mul_le_mul_of_nonneg_right (Nat.le_ceil K₀) (Nat.cast_nonneg (U n).card))
      exact_mod_cast v
    have lower : 16*(⌈Δ n⌉₊+q)+16 ≤ l n := by omega
    have sep : S ≤ l n := by omega
    have upper : M*l n ≤ (U n).card := by
      have z := h.2
      rw [Nat.mul_assoc] at z
      omega
    obtain ⟨B,s,v,sp,a,b',c',d'⟩ :=
      finite (Ω n) (U n) (f n) (c n) ne ord budget plan hb hp room (rounded_density _ ne)
        lower sep upper
    exact ⟨B,s,omitted_bound cut hd v,sp,a,b',c',d'⟩
  have pick (n : ℕ) : ∃ B s, (∃ B s, ok n B s) → ok n B s := by
    by_cases h : ∃ B s, ok n B s
    · obtain ⟨B,s,h⟩ := h
      exact ⟨B,s,fun _ ↦ h⟩
    · exact ⟨∅,0,fun e ↦ (h e).elim⟩
  choose B j hj using pick
  have good : ∀ᶠ n in atTop, ok n (B n) (j n) := w.mono fun n hn ↦ hj n hn
  have limits := lim j S (good.mono fun _ e ↦ ⟨e.2.1,e.2.2.1,e.2.2.2.1⟩)
  exact ⟨B,j,limits.1,limits.2,good.mono fun _ e ↦ ⟨e.1,e.2.1,e.2.2.2.2⟩⟩

end Branching.Program.Information.Invisible
