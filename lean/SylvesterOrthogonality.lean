import EncodedRate

/-! The signs use the same binary indices as the field matrix. Orthogonality
is over the reals, before the diagonal of the Sylvester matrix is erased. -/

noncomputable section
namespace Branching.Program.Encoded.Sylvester
open Finset Real
open scoped Classical

/-- Walsh character of a binary row evaluated at a binary column. -/
def sign (i j : ℕ) : ℝ := (-1 : ℝ) ^ (Nat.digits 2 (i &&& j)).sum

private theorem digitSum (k : ℕ) :
    (Nat.digits 2 k).sum = k % 2 + (Nat.digits 2 (k/2)).sum := by
  by_cases h : k = 0
  · simp [h]
  rw [Nat.digits_def' (by decide : 1 < 2) (by omega : 0 < k), List.sum_cons]

private theorem lowerBit (i j : ℕ) :
    sign i j = (if i % 2 = 1 ∧ j % 2 = 1 then -1 else 1) * sign (i/2) (j/2) := by
  unfold sign
  rw [digitSum, Nat.and_div_two, pow_add]
  by_cases h : (i &&& j) % 2 = 1
  · rw [ite_eq_left (Nat.and_mod_two_eq_one.mp h), h, pow_one]
  · rw [ite_eq_right (mt Nat.and_mod_two_eq_one.mpr h), show (i &&& j) % 2 = 0 by omega, pow_zero]

private theorem adjacent (f : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ range (2*m), f i = ∑ i ∈ range m, (f (2*i) + f (2*i+1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1) = 2*m+1+1 by omega, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, add_assoc]

private theorem blocks (i j k : ℕ) :
    sign (2*i) j * sign (2*i) k + sign (2*i+1) j * sign (2*i+1) k =
      if j%2 = k%2 then 2 * (sign i (j/2) * sign i (k/2)) else 0 := by
  rw [lowerBit (2*i) j, lowerBit (2*i) k, lowerBit (2*i+1) j, lowerBit (2*i+1) k]
  rw [show 2*i/2 = i by omega, show (2*i+1)/2 = i by omega,
    show 2*i%2 = 0 by omega, show (2*i+1)%2 = 1 by omega]
  rcases show j%2 = 0 ∨ j%2 = 1 by omega with hj|hj <;>
    rcases show k%2 = 0 ∨ k%2 = 1 by omega with hk|hk <;>
    norm_num [hj,hk] <;> ring

private theorem columnSum (d j k : ℕ) (hj : j < 2^d) (hk : k < 2^d) :
    ∑ i ∈ range (2^d), sign i j * sign i k = if j = k then ((2^d : ℕ) : ℝ) else 0 := by
  induction d generalizing j k with
  | zero =>
    have a : j = 0 := by simpa using hj
    have b : k = 0 := by simpa using hk
    simp [a,b,sign]
  | succ d ih =>
    rw [pow_succ'] at hj hk ⊢
    rw [adjacent (fun i ↦ sign i j * sign i k)]
    simp_rw [blocks]
    by_cases e : j%2 = k%2
    · simp_rw [ite_eq_left e]
      rw [← mul_sum, ih (j/2) (k/2) (by omega) (by omega)]
      by_cases h : j = k
      · subst k
        simp
      · rw [ite_eq_right h, ite_eq_right (show j/2 ≠ k/2 by omega), mul_zero]
    · have h : j ≠ k := by omega
      simp [e,h]

/-- Orthogonality of the columns in the actual integer order of the code. -/
theorem orthogonality {n : ℕ} (d : ℕ) (hn : n = 2^d) (j k : Fin n) :
    ∑ i : Fin n, sign i.val j.val * sign i.val k.val = if j = k then (n:ℝ) else 0 := by
  subst n
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ sign i j.val * sign i k.val)]
  simpa [Fin.val_inj] using columnSum d j.val k.val j.isLt k.isLt

/-- Parseval's identity for the unnormalized sign matrix. -/
theorem sumSquares {n : ℕ} (d : ℕ) (hn : n = 2^d) (f : Fin n → ℝ) :
    ∑ i : Fin n, (∑ j : Fin n, sign i.val j.val * f j)^2 =
      (n : ℝ) * ∑ j, (f j)^2 := by
  have row (i : Fin n) :
      (∑ j : Fin n, sign i.val j.val * f j)^2 =
      ∑ j : Fin n, ∑ k : Fin n, sign i.val j.val * sign i.val k.val * (f j * f k) := by
    rw [pow_two, sum_mul]
    apply sum_congr rfl
    intro j _
    rw [mul_sum]
    apply sum_congr rfl
    intro k _
    ring
  simp_rw [row]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  simp_rw [← sum_mul, orthogonality d hn]
  simp [ite_mul, pow_two]

/-- Bound a signed correlation by the mean of the two squared norms.
This normalization makes the estimate additive over field symbols. -/
theorem correlation {n : ℕ} (d : ℕ) (hn : n = 2^d) (a b : Fin n → ℝ) :
    2 * (∑ i, ∑ j, sign i.val j.val * (a i * b j)) ≤
      √(n:ℝ) * ((∑ i, a i ^ 2) + ∑ j, b j ^ 2) := by
  have pos : 0 < (n:ℝ) := Nat.cast_pos.mpr (by rw [hn]; positivity)
  let y (i : Fin n) := ∑ j : Fin n, sign i.val j.val * b j
  have hyp (i : Fin n) : 2 * √(n:ℝ) * (∑ j, sign i.val j.val * (a i * b j)) ≤
      (n:ℝ) * a i ^ 2 + y i ^ 2 := by
    have t : (∑ j, sign i.val j.val * (a i * b j)) = a i * y i := by
      unfold y
      rw [mul_sum]
      apply sum_congr rfl
      intros
      ring
    rw [t]
    nlinarith only [_root_.sq_nonneg (√(n:ℝ) * a i - y i),
      congrArg (fun v : ℝ ↦ v * a i ^ 2) (Real.sq_sqrt pos.le)]
  have t := sum_le_sum (s:=univ) fun i _ ↦ hyp i
  have norm : ∑ i, y i ^ 2 = (n:ℝ) * ∑ j, b j ^ 2 := sumSquares d hn b
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, norm, ← mul_add] at t
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr pos)
  rw [← mul_assoc, ← mul_assoc, Real.mul_self_sqrt pos.le, mul_comm _ (2:ℝ)]
  exact t

/-- A signed pair of coordinate vectors. In particular the zero field
element maps to zero, even when a division has a zero denominator. -/
def axis {K : Type} [Field K] (a t : K) : ℝ :=
  (if a = t then 1 else 0) - (if -a = t then 1 else 0)

variable {K : Type} [Field K] [Fintype K]

private theorem inner (a b : K) :
    ∑ t, axis a t * axis b t =
      2 * ((if a = b then (1:ℝ) else 0) - (if a = -b then 1 else 0)) := by
  have h : ∑ t, axis a t * axis b t = axis b a - axis b (-a) := by
    simp only [axis, sub_mul, ite_mul, zero_mul, one_mul, sum_sub_distrib]
    simp
  rw [h]
  simp only [axis, neg_eq_iff_eq_neg, neg_neg]
  rw [show b = a ↔ a = b from eq_comm, show b = -a ↔ a = -b by rw [eq_comm,neg_eq_iff_eq_neg]]
  ring

private theorem energy (a : K) : ∑ t, axis a t ^ 2 ≤ 2 := by
  simp_rw [pow_two]
  rw [inner]
  split_ifs <;> norm_num

/-- A field equation on a charged pair forces an extremal signed
inner product. On an uncharged pair the same expression is nonnegative. -/
private theorem agreement (two : (2:K) ≠ 0) (a b : K) (i j : ℕ) :
    (if a ≠ 0 ∧ a = (-1:K) ^ (Nat.digits 2 (i &&& j)).sum * b then (4:ℝ) else 0)
    ≤ 2 + sign i j * (∑ t, axis a t * axis b t) := by
  have disjoint (x : a ≠ 0) (h : a = b) (k : a = -b) : False := by
    apply mul_ne_zero two x
    rw [two_mul]
    exact (congrArg (a + ·) (k.trans (congrArg Neg.neg h.symm))).trans (add_neg_cancel a)
  rw [inner,sign]
  rcases Nat.even_or_odd (Nat.digits 2 (i &&& j)).sum with h|h
  · rw [h.neg_one_pow, h.neg_one_pow, one_mul]
    split_ifs <;> norm_num <;> grind
  · rw [h.neg_one_pow, h.neg_one_pow, neg_one_mul]
    split_ifs <;> norm_num <;> grind

/-- Count solutions of the signed matching equation, with the diagonal
included. The two lists of field labels may be arbitrary. -/
theorem matchingBound {n : ℕ} (d : ℕ) (hn : n = 2^d)
    (two : (2:K) ≠ 0) (a b : Fin n → K) :
    ∑ i : Fin n, ∑ j : Fin n,
       (if a i ≠ 0 ∧ a i = (-1:K) ^ (Nat.digits 2 (i.val &&& j.val)).sum * b j
         then (1:ℝ) else 0) ≤ ((n:ℝ)^2 + n * √(n:ℝ)) / 2 := by
  let W (i j : Fin n) (t : K) := sign i.val j.val * (axis (a i) t * axis (b j) t)
  have norm (f : Fin n → K) : ∑ t, ∑ i, axis (f i) t ^ 2 ≤ 2 * (n:ℝ) := by
    rw [sum_comm]
    simpa [mul_comm] using sum_le_sum (s:=univ) (fun i _ ↦ energy (f i))
  have total : 2 * (∑ i, ∑ j, ∑ t, W i j t) ≤ √(n:ℝ) * (2*n + 2*n) := by
    have step := sum_le_sum (s:=univ) fun t _ ↦
      correlation d hn (fun i ↦ axis (a i) t) (fun j ↦ axis (b j) t)
    rw [← mul_sum, ← mul_sum, sum_add_distrib] at step
    have swap : (∑ i, ∑ j, ∑ t, W i j t) = (∑ t, ∑ i, ∑ j, W i j t) := by
      simp_rw [show ∀ i, (∑ j, ∑ t, W i j t) = ∑ t, ∑ j, W i j t from fun _ ↦ sum_comm]
      rw [sum_comm]
    rw [swap]
    exact step.trans (mul_le_mul_of_nonneg_left (add_le_add (norm a) (norm b)) (sqrt_nonneg _))
  have bound (i j : Fin n) :
      4 * (if a i ≠ 0 ∧ a i = (-1:K) ^ (Nat.digits 2 (i.val &&& j.val)).sum * b j
        then (1:ℝ) else 0) ≤ 2 + ∑ t, W i j t := by
    unfold W
    rw [← mul_sum, mul_ite, mul_one, mul_zero]
    exact agreement two (a i) (b j) i.val j.val
  have h := sum_le_sum (s:=univ) fun i _ ↦ sum_le_sum (s:=univ) fun j _ ↦ bound i j
  simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h
  linarith only [h,total]

end Branching.Program.Encoded.Sylvester
end
