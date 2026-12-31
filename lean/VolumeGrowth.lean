import CodeVolume

/-! The logarithmic loss depends on how many words must be replaced
to finance the two completion words. All comparisons are integral. -/
noncomputable section
namespace Branching.Program.Encoded.Optimum
open Finset
open scoped Classical
set_option maxHeartbeats 1700000
variable {K : Type} [Fintype K] (c : K → ℕ)

theorem replaceOne (b : K) (m t a : ℕ) (room : m * (c b + (a-1)) ≤ t) :
    volume c m (t+a) 0 ≤ (1 + m * Fintype.card K) * volume c m t 0 := by
  let B := ball (Fin m) c t 0
  let U : Finset (Fin m × K) := univ
  let add (p : Fin m × K) := B.image fun y ↦ Function.update y p.1 p.2
  have sub : ball (Fin m) c (t+a) 0 ⊆ B ∪ U.biUnion add := by
    intro x hx
    by_cases h : ∑ i, c (x i) ≤ t
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,by simpa using h⟩)
    obtain ⟨i,hi⟩ : ∃ i, c b + a ≤ c (x i) := by
      by_contra! e
      have l := sum_le_sum (s:=univ) (g:=fun _ ↦ c b + (a-1))
        (f:=fun j ↦ c (x j)) fun j _ ↦ by have := e j; omega
      simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at l
      exact h (l.trans room)
    let y := Function.update x i b
    have hy : y ∈ B := by
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      have e : ∑ j ∈ univ.erase i, c (y j) = ∑ j ∈ univ.erase i, c (x j) := by
        exact sum_congr rfl fun j hj ↦ by simp [y,(mem_erase.mp hj).1]
      have d := (mem_filter.mp hx).2
      have u := sum_erase_add univ (fun j ↦ c (x j)) (mem_univ i)
      rw [← sum_erase_add univ (fun j ↦ c (y j)) (mem_univ i), e,
        show y i = b by simp [y]]
      omega
    apply mem_union_right
    apply mem_biUnion.mpr
    exact ⟨(i,x i),mem_univ _,mem_image.mpr ⟨y,hy,by simp [y]⟩⟩
  have v := card_biUnion_le (s:=U) (t:=add)
  have d : ∑ p ∈ U, (add p).card ≤ ∑ _p ∈ U, B.card := sum_le_sum fun _ _ ↦ card_image_le
  have h := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (v.trans d) _))
  simpa [U,B,volume,add_mul] using h

theorem replaceWords (b : K) (m t a k : ℕ) (room : m * (c b + (a-1)) ≤ t) :
    volume c m (t+k*a) 0 ≤ (1+m*Fintype.card K)^k * volume c m t 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← add_assoc, pow_succ', mul_assoc]
    exact (replaceOne c b m _ a (by omega)).trans (Nat.mul_le_mul_left _ ih)

theorem gap (b : K) (m T w a k : ℕ)
    (room : m*(c b + (a-1)) + 2*w ≤ T) (paid : 2*w ≤ k*a)
    (size : m+2 ≤ Fintype.card K) (width : Fintype.card K ≤ 2^w) :
    (m+2) * Fintype.card K * volume c (m+1) T 0 ≤
      2^((3+2*k)*w) * volume c m T (2*w) := by
  let q := Fintype.card K
  have del : volume c (m+1) T 0 ≤ q * volume c m T 0 := by
    have h := deleteBound c T (0 : Fin (m+1)) (ball (Fin (m+1)) c T 0) (by
      intro x hx
      let : DecidableEq (Fin (m+1)) := fun x y ↦ Classical.propDecidable (x = y)
      exact (sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
        (fun _ _ _ ↦ Nat.zero_le _)).trans (by simpa using (mem_filter.mp hx).2))
    rw [Fintype.card_fin,Nat.add_sub_cancel] at h
    exact h
  have shift : volume c m T (2*w) = volume c m (T-2*w) 0 := by
    unfold volume
    congr 1
    ext x
    simp only [ball,mem_filter,mem_univ,true_and]
    omega
  have mono : volume c m T 0 ≤ volume c m (T-2*w+k*a) 0 := by
    apply card_le_card
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,le_trans (mem_filter.mp hx).2 (by omega)⟩
  have cost := mono.trans (replaceWords c b m (T-2*w) a k (by omega))
  have coeff : (m+2)*q*q*(1+m*q)^k ≤ 2^((3+2*k)*w) := by
    have h : 1+m*q ≤ q^2 := by change m+2 ≤ q at size; nlinarith
    calc
      _ ≤ q*q*q*(q^2)^k := Nat.mul_le_mul
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ size)) (Nat.pow_le_pow_left h _)
      _ = q^(3+2*k) := by rw [pow_add,pow_mul]; ring
      _ ≤ (2^w)^(3+2*k) := Nat.pow_le_pow_left width _
      _ = _ := by rw [← pow_mul,Nat.mul_comm w]
  rw [shift]
  have h := Nat.mul_le_mul_left ((m+2)*q) (del.trans (Nat.mul_le_mul_left q cost))
  simp only [← mul_assoc] at h
  exact h.trans (Nat.mul_le_mul_right _ coeff)

theorem nearMinimum (b : K) (m T w : ℕ)
    (room : m*c b + 2*w ≤ T)
    (size : m+2 ≤ Fintype.card K) (width : Fintype.card K ≤ 2^w) :
    (m+2)*Fintype.card K*volume c (m+1) T 0 ≤
      2^((3+4*w)*w)*volume c m T (2*w) := by
  simpa [show 2*(2*w) = 4*w by omega] using gap c b m T w 1 (2*w)
    (by simpa using room) (by simp) size width

theorem linearSlack (b : K) (m T w u : ℕ) (pos : 1 ≤ u)
    (length : 4*u ≤ m+2) (slack : (m+2)*w + u*((m+2)*c b) ≤ u*T)
    (size : m+2 ≤ Fintype.card K) (width : Fintype.card K ≤ 2^w) :
    (m+2)*Fintype.card K*volume c (m+1) T 0 ≤
      2^((3+8*u)*w)*volume c m T (2*w) := by
  let a := w/(2*u)+1
  have lo : 2*u*(a-1) ≤ w := by simpa [a] using Nat.mul_div_le w (2*u)
  have hi : w < a*(2*u) := by
    rw [Nat.mul_comm a]
    simpa [a] using Nat.lt_mul_div_succ w (show 0 < 2*u by omega)
  have pay : 2*w ≤ 4*u*a := by nlinarith
  have room : m*(c b+(a-1))+2*w ≤ T := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*u by omega)
    nlinarith only [slack,Nat.mul_le_mul_left m lo,Nat.mul_le_mul_right w length,
      Nat.zero_le (u*c b),Nat.zero_le w]
  simpa [show 2*(4*u)=8*u by omega] using gap c b m T w a (4*u) room pay size width

end Branching.Program.Encoded.Optimum
end
