import FiniteRates
import LogRoom

/-! Both upper bounds with quantifiers uniform in the field and the graph. -/
noncomputable section
namespace Branching.Program.Paper.Encoded.Coding
open Finset Witness TraceBias Real Filter
open scoped Classical Topology

theorem pay {ε : ℝ} (ep : 0 < ε) : ∃ N : ℕ, 3 ≤ N ∧
    ∀ n w : ℕ, N ≤ n → n ≤ 2^w →
      3*(w:ℝ) + n + 2 + n*logb 2 (w+1) ≤ ε*(n*w:ℕ) := by
  have a : 0 < ε/3 := by positivity
  obtain ⟨k,h⟩ := eventually_atTop.mp
    ((overhead a).and (eventual_cost (c:=5) a))
  have pw : 0 < 2^k := by positivity
  refine ⟨3+k+2^k,by omega,fun n w hn e ↦ ?_⟩
  have big : k ≤ w := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    ((show 2^k ≤ n by omega).trans e)
  have r := (h n (by omega)).2
  obtain ⟨o,u⟩ := h w big
  have b : (3:ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
  rw [Nat.cast_mul]
  linarith [mul_le_mul_of_nonneg_right r (Nat.cast_nonneg (α:=ℝ) w),
    mul_le_mul_of_nonneg_right u (Nat.cast_nonneg (α:=ℝ) n),
    mul_le_mul_of_nonneg_left o (Nat.cast_nonneg (α:=ℝ) n),Nat.cast_nonneg (α:=ℝ) w]

theorem binary_injective {q w : ℕ} [Fact q.Prime] (room : q ≤ 2^w) :
    Function.Injective (fun x : ZMod q ↦ fun i : Fin w ↦ x.val.testBit i.val) := by
  intro x y h
  apply ZMod.val_injective
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases l : j < w
  · exact congrFun h ⟨j,l⟩
  have u := room.trans (Nat.pow_le_pow_right (by decide) (le_of_not_gt l))
  rw [Nat.testBit_lt_two_pow ((ZMod.val_lt x).trans_le u),
      Nat.testBit_lt_two_pow ((ZMod.val_lt y).trans_le u)]

theorem ordinary (η ε δ : ℝ) (ep : 0 < ε) :
    ∃ N : ℕ, ∀ {n q w : ℕ} [Fact q.Prime] {V : Type}
      (G : Graph (Fin n × Fin w) V) (T : ℕ),
      N ≤ n → n ≤ q → w = Nat.clog 2 q → (T:ℝ) ≤ δ*(n*w:ℕ) →
      ((errors (sylvester q n) Prod.fst binary G T).card:ℝ) ≤ (2:ℝ)^((1-η)*(n*w:ℕ)) →
      0 < (pos (sylvester q n)).card ∧
      ((correct (sylvester q n) Prod.fst binary G T).card:ℝ)/(pos (sylvester q n)).card ≤
        (2:ℝ)^((-min (1-δ) η + ε)*(n*w:ℕ)) := by
  obtain ⟨N,h,l⟩ := pay ep
  refine ⟨N,?_⟩
  intro n q w prime V G T big nq width low err
  obtain ⟨p,u⟩ := binary_bound η δ G T width (by omega) nq (by omega) low err
  refine ⟨p,u.trans (rpow_le_rpow_of_exponent_le (by norm_num) ?_)⟩
  linarith [l n w big (nq.trans (by rw [width]; exact Nat.le_pow_clog (by decide) _))]

theorem arbitrary_code (η ε δ : ℝ) (dl : 0 < δ) (du : δ < 1/2) (ep : 0 < ε) :
    ∃ N : ℕ, ∀ {n q w : ℕ} [Fact q.Prime] {J V : Type} [Fintype J]
      (owner : J → Fin n) (code : J → ZMod q → Bool) (G : Graph J V) (T : ℕ),
      N ≤ n → n ≤ q → w = Nat.clog 2 q → Fintype.card J = n*w → (T:ℝ) ≤ δ*(n*w:ℕ) →
      ((errors (sylvester q n) owner code G T).card:ℝ) ≤ (2:ℝ)^((1-η)*(n*w:ℕ)) →
      0 < (pos (sylvester q n)).card ∧
      ((correct (sylvester q n) owner code G T).card:ℝ)/(pos (sylvester q n)).card ≤
        (2:ℝ)^((-min (1-Hbits δ) η + ε)*(n*w:ℕ)) := by
  obtain ⟨N,h,l⟩ := pay ep
  refine ⟨N,?_⟩
  intro n q w prime J V fin owner code G T big nq width size low err
  obtain ⟨p,u⟩ := arbitrary_bound η δ dl du owner code G T size width (by omega) nq (by omega) low err
  refine ⟨p,u.trans (rpow_le_rpow_of_exponent_le (by norm_num) ?_)⟩
  linarith [l n w big (nq.trans (by rw [width]; exact Nat.le_pow_clog (by decide) _)),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (logb_nonneg (by norm_num : (1:ℝ)<2)
      (by simp : 1 ≤ (w:ℝ)+1))]

end Branching.Program.Paper.Encoded.Coding
end
