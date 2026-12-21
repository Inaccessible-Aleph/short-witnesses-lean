import ZeroBits

noncomputable section
namespace Branching.Program.Paper.Encoded.HarmonicBound
open Finset Witness TraceBias Real Filter Coding Reconstruction
open scoped Classical Topology


def harmonicSum (q : ℕ) : ℝ := ∑ j ∈ range q, (((j:ℝ)+1)⁻¹)

theorem harmonic_log {q : ℕ} (hq : 0 < q) : harmonicSum q ≤ 1 + log q := by
  induction q with
  | zero => omega
  | succ q ih =>
    by_cases z : q = 0
    · simp [z,harmonicSum]
    have p : (0:ℝ) < q := Nat.cast_pos.mpr (by omega)
    have l := one_sub_inv_le_log_of_pos (div_pos (by linarith : 0 < (q:ℝ)+1) p)
    rw [log_div (by linarith) p.ne', inv_div] at l
    have h : ((q:ℝ)+1)⁻¹ = 1 - (q:ℝ)/(q+1) := by field_simp; ring
    unfold harmonicSum at *
    rw [sum_range_succ,Nat.cast_succ,h]
    linarith [ih (by omega)]

variable {n q w : ℕ} [Fact q.Prime] {V : Type}

theorem harm_residue :
    (∑ x : ZMod q, (((q-x.val : ℕ) : ℝ)⁻¹)) = harmonicSum q := by
  apply sum_bij (fun x _ ↦ q-1-x.val)
  · intro x _
    exact mem_range.mpr (by have := ZMod.val_lt x; omega)
  · intro x _ y _ h
    exact ZMod.val_injective q (by have := ZMod.val_lt x; have := ZMod.val_lt y; omega)
  · intro b hb
    have h := mem_range.mp hb
    refine ⟨↑(q-1-b),mem_univ _,?_⟩
    rw [ZMod.val_natCast_of_lt (by omega : q-1-b < q)]
    omega
  · intro x _
    have r := ZMod.val_lt x
    rw [← Nat.cast_one (R:=ℝ),← Nat.cast_add,show q-1-x.val+1=q-x.val by omega]

theorem volume (A : Fin n → Fin n → ZMod q) (G : Graph (Fin n × Fin w) V) (T : ℕ)
    (x : Fin n → ZMod q) (hx : x ∈ light A Prod.fst binary G T) :
    ∏ i, (q - (x i).val) ≤ q*2^T := by
  obtain ⟨s,l,p⟩ := (mem_filter.mp hx).2
  rw [ZMod.card] at p
  have c : (∑ i, (tests s i).card) ≤ T :=
    (sum_card_fiberwise_eq_card_filter s univ Prod.fst).le.trans ((card_filter_le ..).trans l)
  apply (prod_le_prod (fun i _ ↦ side_bound s x i)).trans
  rw [prod_mul_distrib,prod_pow_eq_pow_sum,mul_comm]
  exact Nat.mul_le_mul p (Nat.pow_le_pow_right (by decide) c)

theorem slice_count (L : Finset (Fin n → ZMod q)) (B : ℕ)
    (h : ∀ x ∈ L, ∏ i, (q-(x i).val) ≤ B) (i : Fin n) (y : Rest i → ZMod q) :
    ((L.filter fun x ↦ (fun j : Rest i ↦ x j.val) = y).card:ℝ) ≤
      (B:ℝ) * ∏ j, (((q-(y j).val:ℕ):ℝ)⁻¹) := by
  let D := ∏ j, (q-(y j).val)
  have dp : 0 < D := prod_pos (fun j _ ↦ Nat.sub_pos_of_lt (ZMod.val_lt _))
  rw [prod_inv_distrib,← Nat.cast_prod,← div_eq_mul_inv,le_div_iff₀ (Nat.cast_pos.mpr dp)]
  rw [← Nat.cast_mul,Nat.cast_le,← Nat.le_div_iff_mul_le dp,← card_range (B / D)]
  apply card_le_card_of_injOn (fun x ↦ q - 1 - (x i).val)
  · intro x hx
    obtain ⟨u,v⟩ := mem_filter.mp hx
    have w := h x u
    rw [← mul_prod_erase _ _ (mem_univ i),prod_subtype _ (fun _ ↦ Iff.rfl)] at w
    have vv : D = ∏ j : Rest i, (q - (x j.val).val) := by unfold D; rw [← v]
    have m := ZMod.val_lt (x i)
    apply mem_range.mpr
    rw [← Nat.succ_le_iff, Nat.le_div_iff_mul_le dp,vv,show (q-1-(x i).val).succ = q-(x i).val by omega]
    exact w
  · intro x hx z hz e
    funext j
    by_cases f : j = i
    · subst j
      dsimp only at e
      exact ZMod.val_injective q (by have := ZMod.val_lt (x i); have := ZMod.val_lt (z i); omega)
    · exact congrFun ((mem_filter.mp hx).2.trans (mem_filter.mp hz).2.symm)
        (⟨j,mem_erase.mpr ⟨f,mem_univ _⟩⟩ : Rest i)

theorem harmonic_count (L : Finset (Fin n → ZMod q)) (B : ℕ)
    (h : ∀ x ∈ L, ∏ i, (q-(x i).val) ≤ B) (i : Fin n) :
    (L.card:ℝ) ≤ B * (harmonicSum q)^(n-1) := by
  have c := sum_le_sum (s:=univ) (fun y _ ↦ slice_count L B h i y)
  rw [← Nat.cast_sum, sum_card_fiberwise_eq_card_filter,← mul_sum,← Fintype.prod_sum
    (fun (_ : Rest i) (x : ZMod q) ↦ (((q-x.val : ℕ):ℝ)⁻¹))] at c
  simpa [harm_residue,Rest,card_erase_of_mem] using c

theorem ordinary [Nonempty (Fin n)] (A : Fin n → Fin n → ZMod q)
    (G : Graph (Fin n × Fin w) V) (T : ℕ)
    (zero : ∀ i, A i i = 0) (mix : ∀ i j, i ≠ j → A i j + A j i ≠ 0) :
    ((correct A Prod.fst binary G T).card:ℝ) ≤ (q:ℝ)*2^T*(harmonicSum q)^(n-1) +
      factor n q * (errors A Prod.fst binary G T).card := by
  have h := split_count A Prod.fst binary G T zero mix
  rw [ZMod.card,Fintype.card_fin] at h
  refine h.trans (add_le_add_left ?_ _)
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
    harmonic_count _ _ (volume A G T) (Classical.arbitrary (Fin n))

/-- Explicit in n, including the singleton charges. -/
theorem factor_rate {n q : ℕ} (big : 4 ≤ n) (nq : n ≤ q) :
    factor n q ≤ 32*(n:ℝ)^2 / (log n)^2 := by
  have b : (4:ℝ) ≤ n := by exact_mod_cast big
  have c : (n:ℝ) ≤ q := by exact_mod_cast nq
  have p : (0:ℝ) < n := by linarith
  have l := log_pos (show (1:ℝ) < n by linarith)
  have y : log n ≤ logb 2 q := by
    apply (log_le_log p c).trans
    rw [logb,le_div_iff₀ (log_pos (by norm_num))]
    nlinarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
      log_pos (show (1:ℝ) < q by linarith)]
  have u := log_le_sub_one_of_pos (sqrt_pos.mpr (sqrt_pos.mpr p))
  rw [log_sqrt (sqrt_nonneg _),log_sqrt p.le] at u
  have t : (log n)^2 ≤ 16 * √(n:ℝ) := by
    nlinarith [sq_sqrt (sqrt_nonneg (n:ℝ)),sqrt_nonneg (√(n:ℝ))]
  have z : 2 ≤ √(n:ℝ) := by nlinarith [sqrt_nonneg (n:ℝ),sq_sqrt p.le]
  have h : (log n)^2 ≤ 32 * gain q := by
    unfold gain
    rcases le_total ((logb 2 q)^2/4) (√(q:ℝ)-1) with e|e
    · rw [min_eq_left e]; nlinarith
    · rw [min_eq_right e]; linarith [sqrt_le_sqrt c]
  have d : (log n)^2 ≤ 16 * (n:ℝ) := by nlinarith [sq_sqrt p.le]
  have f : ((n-1:ℕ):ℝ) ≤ n := Nat.cast_le.mpr (Nat.sub_le _ _)
  have g := gain_pos (show 1 < q by omega)
  have h₁ : (n:ℝ) ≤ 16*(n:ℝ)^2 / (log n)^2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left d p.le]
  have h₂ : (n:ℝ) * ((n-1:ℕ):ℝ) / (2*gain q) ≤ 16*(n:ℝ)^2 / (log n)^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have v : (n:ℝ) * ((n-1:ℕ):ℝ) ≤ (n:ℝ)^2 := by nlinarith
    nlinarith only [mul_le_mul v h (by positivity) (by positivity)]
  unfold factor
  exact (add_le_add h₁ h₂).trans (by apply le_of_eq; ring)

end Branching.Program.Paper.Encoded.HarmonicBound
end
