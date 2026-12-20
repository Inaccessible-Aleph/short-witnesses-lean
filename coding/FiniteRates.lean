import DensityLine
import BinaryCells

/-! Uniform finite exponents. Errors count distinct field inputs. -/
noncomputable section
namespace Branching.Program.Paper.Encoded.Coding
open Finset Witness TraceBias Real Filter
open scoped Classical Topology

theorem normalizeCounts {M P L E v : ℕ} {D κ η b : ℝ}
    (up : 2^M ≤ P*2^v) (total : (L:ℝ) ≤ (2:ℝ)^b * (D + E))
    (err : (E:ℝ) ≤ (2:ℝ)^((1-η)*M)) (sparse : D ≤ (2:ℝ)^(κ*M)) :
    0 < P ∧ (L:ℝ)/P ≤ (2:ℝ)^(-min (1-κ) η*M + b + v + 1) := by
  have pp : 0 < P := Nat.pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) up)
  let x := min (1-κ) η
  let S := (2:ℝ)^((1-x)*M)
  have a : D ≤ S := sparse.trans (rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_right (by unfold x; linarith [min_le_left (1-κ) η]) (Nat.cast_nonneg _)))
  have c : (E:ℝ) ≤ S := err.trans (rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_right (sub_le_sub_left (min_le_right _ _) _) (Nat.cast_nonneg _)))
  have lower : (2:ℝ)^((M:ℝ)-v) ≤ P := by
    rw [rpow_sub (by norm_num : (0:ℝ)<2)]
    apply (div_le_iff₀ (by positivity)).mpr
    rw [rpow_natCast,rpow_natCast]
    exact_mod_cast up
  refine ⟨pp,(div_le_iff₀ (Nat.cast_pos.mpr pp)).mpr ?_⟩
  apply (total.trans (mul_le_mul_of_nonneg_left (add_le_add a c) (by positivity))).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left lower (by positivity))
  change _ ≤ (2:ℝ)^(-x*M+b+v+1) * _
  rw [← two_mul,show 2*S = (2:ℝ)^((1-x)*M+1) by
    rw [rpow_add (by norm_num : (0:ℝ)<2),rpow_one,mul_comm],
    ← rpow_add (by norm_num : (0:ℝ)<2),← rpow_add (by norm_num : (0:ℝ)<2)]
  exact le_of_eq (by congr 1; ring)

variable {n q w : ℕ} [Fact q.Prime] {J V : Type} [Fintype J]

theorem data_bound (big : 2 ≤ n) (hq : 2 < q) (width : w = Nat.clog 2 q) :
    2^(n*w) ≤ (pos (sylvester q n)).card * 2^(w+n+1) := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have d := density (sylvester q n) i j (by simp [sylvester]) (sylvester_mix hq i j (by simp [i,j]))
  rw [Fintype.card_fin,ZMod.card] at d
  subst w
  exact denominator (Nat.le_pow_clog (by decide) _) (width_bound (by omega)) d

theorem sqCost {q n w : ℕ} (nq : n ≤ q) (hi : q ≤ 2^w) :
    (n:ℝ)*q ≤ (2:ℝ)^(2*(w:ℝ)) ∧ (n+n.choose 2:ℝ) ≤ (2:ℝ)^(2*(w:ℝ)) := by
  rw [show 2*(w:ℝ) = ((2*w:ℕ):ℝ) by push_cast; rfl,rpow_natCast]
  constructor
  · have u := Nat.mul_le_mul (nq.trans hi) hi
    rw [← pow_two,← pow_mul,mul_comm w] at u
    exact_mod_cast u
  · exact_mod_cast labelCost nq hi

theorem arbitrary_bound (η δ : ℝ) (dl : 0 < δ) (du : δ < 1/2)
    (owner : J → Fin n) (code : J → ZMod q → Bool) (G : Graph J V) (T : ℕ)
    (size : Fintype.card J = n*w) (width : w = Nat.clog 2 q)
    (big : 2 ≤ n) (nq : n ≤ q) (hq : 2 < q)
    (low : (T:ℝ) ≤ δ*(n*w:ℕ))
    (err : ((errors (sylvester q n) owner code G T).card:ℝ) ≤ (2:ℝ)^((1-η)*(n*w:ℕ))) :
    0 < (pos (sylvester q n)).card ∧
    ((correct (sylvester q n) owner code G T).card:ℝ)/(pos (sylvester q n)).card ≤
      (2:ℝ)^(-min (1-Hbits δ) η*(n*w:ℕ) + 3*w+n+2) := by
  let : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have c := (le_min_iff.mp (Reconstruction.sharp (sylvester q n) owner code G T
    (by simp [sylvester]) (sylvester_mix hq))).2
  rw [ZMod.card,Fintype.card_fin,size] at c
  have sc := sqCost nq (show q ≤ 2^w by rw [width]; exact Nat.le_pow_clog (by decide) _)
  have b : (q:ℝ) ≤ (2:ℝ)^(2*(w:ℝ)) :=
    (Nat.cast_le.mpr (show q ≤ n*q from Nat.le_mul_of_pos_left _ (by omega))).trans
      (by push_cast; exact sc.1)
  have j := normalizeCounts (b:=2*(w:ℝ)) (L:=(correct (sylvester q n) owner code G T).card)
      (data_bound big hq width) (by
        apply (Nat.cast_le.mpr c).trans
        rw [mul_add]
        push_cast
        exact add_le_add (mul_le_mul_of_nonneg_right b (by positivity))
          (mul_le_mul_of_nonneg_right sc.2 (by positivity))) err (entropy_bound _ _ dl du low)
  push_cast at j
  refine ⟨j.1,j.2.trans_eq ?_⟩
  congr 1
  push_cast
  ring

theorem binary_bound (η δ : ℝ)
    (G : Graph (Fin n × Fin w) V) (T : ℕ)
    (width : w = Nat.clog 2 q)
    (big : 2 ≤ n) (nq : n ≤ q) (hq : 2 < q)
    (low : (T:ℝ) ≤ δ*(n*w:ℕ))
    (err : ((errors (sylvester q n) Prod.fst binary G T).card:ℝ) ≤ (2:ℝ)^((1-η)*(n*w:ℕ))) :
    0 < (pos (sylvester q n)).card ∧
    ((correct (sylvester q n) Prod.fst binary G T).card:ℝ)/(pos (sylvester q n)).card ≤
      (2:ℝ)^(-min (1-δ) η*(n*w:ℕ) + 3*w+n+2 + n*logb 2 (w+1)) := by
  let : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have c := binary_finite (sylvester q n) G T (by simp [sylvester]) (sylvester_mix hq)
  have sc := sqCost nq (show q ≤ 2^w by rw [width]; exact Nat.le_pow_clog (by decide) _)
  let b := 2*(w:ℝ)+n*logb 2 (w+1)
  have f : (2:ℝ)^b = (2:ℝ)^(2*(w:ℝ)) * ((w:ℝ)+1)^n := by
    unfold b
    rw [rpow_add (by norm_num : (0:ℝ)<2),mul_comm (n:ℝ),rpow_mul_natCast (by norm_num),rpow_mul_natCast (by norm_num),
      rpow_logb (by norm_num) (by norm_num) (by positivity)]
  have u : (n:ℝ)*q*((w:ℝ)+1)^(n-1) ≤ (2:ℝ)^b := by
    rw [f]
    exact mul_le_mul sc.1 (pow_le_pow_right₀ (by simp) (by omega)) (by positivity) (by positivity)
  have v := sc.2.trans (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (show 2*(w:ℝ) ≤ b from le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _)
      (logb_nonneg (by norm_num) (by simp)))))
  have z : (2:ℝ)^T ≤ (2:ℝ)^(δ*(n*w:ℕ)) := by
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le (by norm_num) low
  have j := normalizeCounts (b:=b) (L:=(correct (sylvester q n) Prod.fst binary G T).card)
      (data_bound big hq width) (by
        apply (Nat.cast_le.mpr c).trans
        rw [mul_add]
        push_cast
        exact add_le_add (mul_le_mul_of_nonneg_right u (by positivity))
          (mul_le_mul_of_nonneg_right v (by positivity))) err z
  push_cast at j
  refine ⟨j.1,j.2.trans_eq ?_⟩
  unfold b
  congr 1
  push_cast
  ring

end Branching.Program.Paper.Encoded.Coding
end
