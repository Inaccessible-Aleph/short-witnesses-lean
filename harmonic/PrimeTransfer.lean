import DigitErrors

noncomputable section
namespace Branching.Program.Paper.Encoded.HarmonicBound
open Finset Witness TraceBias Real Filter Coding
open scoped Classical Topology

/-- Exact statement used from Baker, Harman and Pintz (2001), Theorem 1.
This is a proposition, with no proof or postulated constant in this library. -/
def PrimeInterval : Prop :=
  ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ x-x^((21:ℝ)/40) ≤ p ∧ (p:ℝ) ≤ x

theorem digit_scale {δ ε : ℝ} (l : 21/40 < δ) (h : δ < 1) (ep : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∃ k : ℕ, k ≤ d ∧ 1 ≤ k ∧
      10 ≤ ε*((d:ℝ)+1) ∧ (k:ℝ)+3 ≤ δ*((d:ℝ)+1) ∧ δ*((d:ℝ)+1) ≤ (k:ℝ)+4 ∧
      ((d:ℝ)+1)*(21/40) ≤ ((k-1:ℕ):ℝ) := by
  obtain ⟨m,large⟩ := eventually_atTop.mp ((eventual_cost (c:=10) ep).and
    (eventual_cost (c:=6) (sub_pos.mpr l)))
  filter_upwards [eventually_ge_atTop m] with d hd
  obtain ⟨u,v⟩ := large d hd
  let t := ⌊δ*((d:ℝ)+1)⌋₊
  have a : (t:ℝ) ≤ δ*((d:ℝ)+1) := Nat.floor_le (mul_nonneg (by linarith) (by positivity))
  have b : δ*((d:ℝ)+1) < (t:ℝ)+1 := Nat.lt_floor_add_one _
  have td : t ≤ d := by
    have z : (t:ℝ) < (d:ℝ)+1 := by nlinarith [Nat.cast_nonneg (α:=ℝ) d]
    exact Nat.lt_succ_iff.mp (by exact_mod_cast z)
  have big : 4 ≤ t := by
    have z : (4:ℝ) ≤ t := by linarith [Nat.cast_nonneg (α:=ℝ) d]
    exact_mod_cast z
  refine ⟨t-3,by omega,by omega,by linarith,?_⟩
  rw [Nat.cast_sub (by omega : 3 ≤ t),Nat.cast_sub (by omega : 1 ≤ t-3),
    Nat.cast_sub (by omega : 3 ≤ t)]
  push_cast
  constructor
  · linarith
  constructor <;> linarith

theorem select_prime (bhp : PrimeInterval) :
    ∀ᶠ d : ℕ in atTop, ∀ k : ℕ, k ≤ d → 1 ≤ k →
      ((d:ℝ)+1)*(21/40) ≤ ((k-1:ℕ):ℝ) →
      ∃ q : ℕ, q.Prime ∧ 2^d < q ∧ q ≤ 2^d+2^k ∧ 2^(k-1) ≤ q-2^d := by
  obtain ⟨x₀,spec⟩ := eventually_atTop.mp bhp
  obtain ⟨m,b⟩ := exists_nat_gt x₀
  filter_upwards [eventually_ge_atTop m] with d hd
  intro k kd kp scale
  let X := 2^d + 2^k
  have dX : m < X := hd.trans_lt ((Nat.lt_two_pow_self (n:=d)).trans_le (Nat.le_add_right _ _))
  obtain ⟨q,prime,l,h⟩ := spec (X:ℝ) (b.le.trans (Nat.cast_le.mpr dX.le))
  have u : q ≤ X := by exact_mod_cast h
  have top : X ≤ 2^(d+1) := by
    have := Nat.pow_le_pow_right (by decide : 0<2) kd
    unfold X; rw [pow_succ]; omega
  have r : (X:ℝ)^((21:ℝ)/40) ≤ (2:ℝ)^(k-1) := by
    refine (Real.rpow_le_rpow (Nat.cast_nonneg X) (show (X:ℝ) ≤ (2:ℝ)^(d+1) by
      exact_mod_cast top) (by norm_num : (0:ℝ) ≤ 21/40)).trans ?_
    rw [← rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; exact scale)
  have e : X ≤ q+2^(k-1) := by
    have e' : (X:ℝ) ≤ (q:ℝ)+2^(k-1) := by linarith
    exact_mod_cast e'
  have pow : (2:ℕ)^k = 2^(k-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel kp]
  have pos : 0 < 2^(k-1) := by positivity
  unfold X at e
  exact ⟨q,prime,by omega,u,by omega⟩

/-- All steps from the published short-interval statement to the binary
graph bounds. The error branch itself is independent of PrimeInterval. -/
theorem binary_partial (bhp : PrimeInterval) (δ η ε : ℝ)
    (dl : 21/40 < δ) (du : δ < 1) (hp : 0 < η) (ep : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, let n := 2^d
      ∃ (q : ℕ) (_prime : Fact q.Prime), n < q ∧ q < 2*n ∧
        BinaryAchieved q n δ η (1-δ+ε) True ∧
        BinaryAchieved q n δ η (min (1-δ) η+ε) (1-δ ≤ η) := by
  have err : ∀ᶠ d : ℕ in atTop, η < 1-δ → ∀ q : ℕ, ∀ [Fact q.Prime],
      2^d < q → q ≤ 2*2^d → BinaryAchieved q (2^d) δ η (η+ε) False := by
    by_cases h : η < 1-δ
    · filter_upwards [error_digits δ η ε hp (by linarith) (by linarith) ep] with d a
      exact fun _ ↦ a
    · exact Eventually.of_forall (fun _ e ↦ (h e).elim)
  filter_upwards [digit_scale dl du ep,select_prime bhp,err,eventually_ge_atTop 3] with d s p e hd
  obtain ⟨k,kd,kp,size,fee,useful,scale⟩ := s
  obtain ⟨q,prime,lo,hi,g⟩ := p k kd kp scale
  let : Fact q.Prime := ⟨prime⟩
  have dn : d < 2^d := Nat.lt_two_pow_self
  have top : q < 2*2^d := by
    have a := Nat.pow_le_pow_right (by decide : 0<2) kd
    by_contra! b
    have z : 2^(d+1)=q := by rw [pow_succ]; omega
    have v := (prime.pow_eq_iff.mp z).2
    omega
  have ex := zero_digits (η:=η) rfl (by omega) lo g hi kd size fee useful
  refine ⟨q,inferInstance,lo,top,ex,?_⟩
  by_cases l : 1-δ ≤ η
  · rw [min_eq_left l,eq_true l]; exact ex
  · rw [min_eq_right (lt_of_not_ge l).le,eq_false l]
    exact e (lt_of_not_ge l) q lo top.le

end Branching.Program.Paper.Encoded.HarmonicBound
end
