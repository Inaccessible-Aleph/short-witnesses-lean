import BitEntropy

/-! Storing the old j-coordinate and one bit suffices to invert the
    two-coordinate completion used here. -/
noncomputable section
namespace Branching.Program.Paper.Encoded.Coding
open Finset Witness TraceBias Real Filter
open scoped Classical Topology

variable {I K : Type} [Fintype I] [Field K]
theorem adjust (A : I → I → K) (x : I → K) (i j : I) (z : A j j = 0)
    (ne : A i j + A j i ≠ 0) :
    ∃ (y : I → K) (b : Bool), quad A y = 0 ∧
      ∀ r, r ≠ j → y r = x r + (if b then spike i 1 r else 0) := by
  by_cases h : quad A (x+spike j 1)-quad A x = 0
  · have v : quad A (x+spike i 1+spike j 1)-quad A (x+spike i 1) ≠ 0 := by
      have d := difference A x i j 1 1
      rw [one_mul,one_mul] at d
      intro eq
      exact ne (by linear_combination -d + eq - h)
    obtain ⟨v,e⟩ := solve A _ j z v
    exact ⟨_,true,e,fun r a ↦ by simp [spike,a]⟩
  obtain ⟨v,e⟩ := solve A _ j z h
  exact ⟨_,false,e,fun r a ↦ by simp [spike,a]⟩

theorem density [Fintype K] (A : I → I → K) (i j : I) (z : A j j = 0)
    (ne : A i j + A j i ≠ 0) :
    Fintype.card K ^ Fintype.card I ≤ (pos A).card * (2*Fintype.card K) := by
  choose f b good keep using fun x ↦ adjust A x i j z ne
  let encode : (I → K) → ↥(pos A) × Bool × K :=
    fun x ↦ (⟨f x,mem_filter.mpr ⟨mem_univ _,good x⟩⟩,b x,x j)
  have inj : Function.Injective encode := by
    intro x y h
    funext r
    by_cases hr : r = j
    · subst r; exact congrArg (fun p ↦ p.2.2) h
    have s : b x = b y := congrArg (fun p ↦ p.2.1) h
    have a : f x r = f y r := congrArg (fun p ↦ p.1.val r) h
    rw [keep x r hr,keep y r hr,s] at a
    exact add_right_cancel a
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective encode inj

theorem labelCost {n q w : ℕ} (nq : n ≤ q) (hi : q ≤ 2^w) :
    n + n.choose 2 ≤ 2^(2*w) := by
  have u : n + n.choose 2 ≤ n^2 := by
    rw [Nat.choose_two_right]
    cases n with
    | zero => simp
    | succ n =>
      rw [Nat.succ_sub_one]
      nlinarith [Nat.div_le_self ((n+1)*n) 2]
  rw [mul_comm, pow_mul]
  exact u.trans (Nat.pow_le_pow_left (nq.trans hi) _)

theorem denominator {q n w P : ℕ} (hi : q ≤ 2^w) (lo : 2^w ≤ 2*q)
    (d : q^n ≤ P*(2*q)) :
    2^(n*w) ≤ P*2^(w+n+1) := calc
  _ = (2^w)^n := by rw [mul_comm n,pow_mul]
  _ ≤ (2*q)^n := Nat.pow_le_pow_left lo _
  _ = q^n * 2^n := by rw [mul_pow,mul_comm]
  _ ≤ P * (2 * 2^w) * 2^n := Nat.mul_le_mul_right _
    (d.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hi)))
  _ = _ := by rw [pow_succ,pow_add]; ring

theorem width_bound {q : ℕ} (hq : 1 < q) : 2^Nat.clog 2 q ≤ 2*q := by
  have w := Nat.clog_pos (by decide : 1<2) hq
  calc
    _ = 2 * 2^(Nat.clog 2 q).pred := by
      rw [mul_comm,← pow_succ,show (Nat.clog 2 q).pred + 1 = Nat.clog 2 q from Nat.succ_pred_eq_of_pos w]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_pred_clog_lt_self (by decide) hq).le

end Branching.Program.Paper.Encoded.Coding
end
