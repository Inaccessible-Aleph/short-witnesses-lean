import SylvesterCharges

/-! Only nonzero slopes with equal squares can contribute to the sign match.
The Walsh estimate therefore pays for compatible entries rather than the whole matrix. -/
noncomputable section
namespace Branching.Program.Encoded.Sylvester
open Finset Real
open scoped Classical
set_option maxHeartbeats 1500000

variable {K : Type} [Field K] [Fintype K]

private theorem signedInner (a b : K) :
    ∑ t, axis a t * axis b t =
      2 * ((if a = b then (1:ℝ) else 0) - (if a = -b then 1 else 0)) := by
  have h : ∑ t, axis a t * axis b t = axis b a - axis b (-a) := by
    simp only [axis, sub_mul, ite_mul, zero_mul, one_mul, sum_sub_distrib]
    simp
  rw [h]
  simp only [axis, neg_eq_iff_eq_neg, neg_neg]
  rw [show b = a ↔ a = b from eq_comm, show b = -a ↔ a = -b by rw [eq_comm,neg_eq_iff_eq_neg]]
  ring

private theorem normAxis (a : K) : ∑ t, axis a t ^ 2 ≤ 2 := by
  simp_rw [pow_two]
  rw [signedInner]
  split_ifs <;> norm_num

/-- A field equation on a charged pair forces an extremal signed
inner product. On an uncharged pair the same expression is nonnegative. -/
private theorem agreementClass (two : (2:K) ≠ 0) (a b : K) (i j : ℕ) :
    (if a ≠ 0 ∧ a = (-1:K) ^ (Nat.digits 2 (i &&& j)).sum * b then (4:ℝ) else 0)
    ≤ 2 * (if a ≠ 0 ∧ a^2 = b^2 then 1 else 0) + sign i j * (∑ t, axis a t * axis b t) := by
  have disjoint (x : a ≠ 0) (h : a = b) (k : a = -b) : False := by
    apply mul_ne_zero two x
    rw [two_mul]
    exact (congrArg (a + ·) (k.trans (congrArg Neg.neg h.symm))).trans (add_neg_cancel a)
  have sq : a^2 = b^2 ↔ a = b ∨ a = -b := sq_eq_sq_iff_eq_or_eq_neg
  rw [signedInner,sign,sq]
  rcases Nat.even_or_odd (Nat.digits 2 (i &&& j)).sum with h|h
  · rw [h.neg_one_pow, h.neg_one_pow, one_mul]
    split_ifs <;> norm_num <;> grind
  · rw [h.neg_one_pow, h.neg_one_pow, neg_one_mul]
    split_ifs <;> norm_num <;> grind

/-- Count solutions of the signed matching equation, with the diagonal
included. The two lists of field labels may be arbitrary. -/
theorem compatibleBound {n : ℕ} (d : ℕ) (hn : n = 2^d)
    (two : (2:K) ≠ 0) (a b : Fin n → K) :
    ∑ i : Fin n, ∑ j : Fin n,
       (if a i ≠ 0 ∧ a i = (-1:K) ^ (Nat.digits 2 (i.val &&& j.val)).sum * b j
         then (1:ℝ) else 0) ≤
      ((∑ j, ((univ.filter fun i ↦ a i ≠ 0 ∧ (a i)^2 = (b j)^2).card : ℝ)) +
        n * √(n:ℝ)) / 2 := by
  let W (i j : Fin n) (t : K) := sign i.val j.val * (axis (a i) t * axis (b j) t)
  have norm (f : Fin n → K) : ∑ t, ∑ i, axis (f i) t ^ 2 ≤ 2 * (n:ℝ) := by
    rw [sum_comm]
    simpa [mul_comm] using sum_le_sum (s:=univ) (fun i _ ↦ normAxis (f i))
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
        then (1:ℝ) else 0) ≤ 2 * (if a i ≠ 0 ∧ (a i)^2 = (b j)^2 then 1 else 0) + ∑ t, W i j t := by
    unfold W
    rw [← mul_sum, mul_ite, mul_one, mul_zero]
    exact agreementClass two (a i) (b j) i.val j.val
  have h := sum_le_sum (s:=univ) fun i _ ↦ sum_le_sum (s:=univ) fun j _ ↦ bound i j
  simp only [← mul_sum, sum_add_distrib] at h
  have card : (∑ i, ∑ j, if a i ≠ 0 ∧ a i ^ 2 = b j ^ 2 then (1:ℝ) else 0) =
      ∑ j, ((univ.filter fun i ↦ a i ≠ 0 ∧ (a i)^2 = (b j)^2).card : ℝ) := by
    rw [sum_comm]
    simp only [sum_boole]
  rw [card] at h
  linarith only [h,total]

end Branching.Program.Encoded.Sylvester
end
