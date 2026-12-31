import SylvesterCharges

/-! In the squared-slope graph two neighbourhoods coincide or are disjoint.
A large neighbourhood is either an independent set or a complete component. -/
noncomputable section
namespace Branching.Program.Encoded.Sylvester
open Finset Real
open scoped Classical
set_option maxHeartbeats 1400000

variable {n : ℕ} {K : Type} [Field K]

def neighbours (g : Fin n → K) (w : K) (i : Fin n) : Finset (Fin n) :=
  univ.filter fun j ↦ (g j)^2 * (g i)^2 = w

def volume (g : Fin n → K) (w : K) : ℝ :=
  ∑ i, ((neighbours g w i).card : ℝ)

private theorem twoParts (C : Finset (Fin n)) (f : Fin n → ℝ)
    (a b : ℝ) (inC : ∀ i ∈ C, f i ≤ a) (out : ∀ i ∈ Cᶜ, f i ≤ b) :
    ∑ i, f i ≤ C.card*a + ((n:ℝ)-C.card)*b := by
  have h : ((Cᶜ.card:ℕ):ℝ) = (n:ℝ) - C.card := by
    rw [card_compl, Fintype.card_fin, Nat.cast_sub (by simpa using card_le_univ C)]
  rw [← sum_add_sum_compl C]
  simpa only [sum_const, nsmul_eq_mul,h] using add_le_add (sum_le_sum inC) (sum_le_sum out)

/-- A concentrated compatible component is the only case in which the
unweighted estimate can exceed five eighths of the square. -/
theorem concentration (g : Fin n → K) {w : K} (hw : w ≠ 0) :
    volume g w ≤ 5/8*(n:ℝ)^2 ∨
    ∃ z : K, z^2 = w ∧
      let C := univ.filter fun i ↦ (g i)^2 = z
      3*n < 4*C.card ∧ volume g w ≤ (C.card:ℝ)^2 + ((n:ℝ)-C.card)^2 := by
  by_cases h : ∀ i, ((neighbours g w i).card:ℝ) ≤ 5/8*n
  · left
    have y := sum_le_sum (s:=univ) fun i _ ↦ h i
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at y
    unfold volume
    linarith only [y]
  push Not at h
  obtain ⟨a,ha⟩ := h
  have positive : 0 < ((neighbours g w a).card : ℝ) :=
    lt_of_le_of_lt (by positivity) ha
  obtain ⟨j,hj⟩ := card_pos.mp (Nat.cast_pos.mp positive)
  let z := g j ^ 2
  have mult : z * g a ^ 2 = w := (mem_filter.mp hj).2
  have za : g a ^ 2 ≠ 0 := by
    intro e
    rw [e,mul_zero] at mult
    exact hw mult.symm
  let C := univ.filter fun i ↦ (g i)^2 = z
  have eq : neighbours g w a = C := by
    ext i
    simp only [neighbours,C,mem_filter,mem_univ,true_and]
    exact ⟨fun t ↦ mul_right_cancel₀ za (t.trans mult.symm), fun t ↦ by rw [t,mult]⟩
  rw [eq] at ha
  have bound : (C.card : ℝ) ≤ n := by
    exact_mod_cast (show C.card ≤ n by simpa using card_le_univ C)
  have le (s : Finset (Fin n)) (hs : s ⊆ Cᶜ) : (s.card:ℝ) ≤ (n:ℝ) - C.card := by
    have u := card_le_card hs
    rw [card_compl,Fintype.card_fin] at u
    have hc : C.card ≤ n := by simpa using card_le_univ C
    exact le_sub_iff_add_le.mpr (by exact_mod_cast (show s.card + C.card ≤ n by omega))
  by_cases matchable : z^2 = w
  · have nz : z ≠ 0 := by intro e; rw [← matchable,e] at hw; simp at hw
    have inside (i) (hi : i ∈ C) : ((neighbours g w i).card:ℝ) ≤ C.card := by
      apply Nat.cast_le.mpr
      apply card_le_card
      intro k hk
      have e := (mem_filter.mp hk).2
      rw [(mem_filter.mp hi).2, ← matchable, pow_two z] at e
      exact mem_filter.mpr ⟨mem_univ _, mul_right_cancel₀ nz e⟩
    have outside (i) (hi : i ∈ Cᶜ) : ((neighbours g w i).card:ℝ) ≤ (n:ℝ)-C.card := by
      apply le
      intro k hk
      apply mem_compl.mpr
      intro hc
      have e := (mem_filter.mp hk).2
      rw [(mem_filter.mp hc).2, ← matchable, pow_two z] at e
      exact mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _,mul_left_cancel₀ nz e⟩)
    have cap : volume g w ≤ (C.card:ℝ)^2 + ((n:ℝ)-C.card)^2 := by
      simpa only [volume,pow_two] using twoParts C (fun i ↦ ((neighbours g w i).card:ℝ))
        C.card ((n:ℝ)-C.card) inside outside
    by_cases size : 3*n < 4*C.card
    · exact Or.inr ⟨z,matchable,size,cap⟩
    left
    have up : 4*(C.card:ℝ) ≤ 3*n := by exact_mod_cast le_of_not_gt size
    nlinarith only [cap, mul_nonneg (show (0:ℝ) ≤ 3*n-4*(C.card:ℝ) by linarith only [up])
      (show (0:ℝ) ≤ 4*(C.card:ℝ)-n by linarith only [ha,bound])]
  · left
    have inside (i) (hi : i ∈ C) : ((neighbours g w i).card:ℝ) ≤ (n:ℝ)-C.card := by
      apply le
      intro k hk
      apply mem_compl.mpr
      intro hc
      have e := (mem_filter.mp hk).2
      rw [(mem_filter.mp hc).2,(mem_filter.mp hi).2,← pow_two] at e
      exact matchable e
    have outside (i) (_ : i ∈ Cᶜ) : ((neighbours g w i).card:ℝ) ≤ n := by
      exact_mod_cast (show (neighbours g w i).card ≤ n by simpa using card_le_univ (neighbours g w i))
    have cap := twoParts C (fun i ↦ ((neighbours g w i).card:ℝ)) ((n:ℝ)-C.card) n inside outside
    unfold volume
    nlinarith only [cap, mul_self_le_mul_self (by positivity : 0 ≤ (5:ℝ)/8*n) ha.le,
      _root_.sq_nonneg (n:ℝ)]

end Branching.Program.Encoded.Sylvester
end
