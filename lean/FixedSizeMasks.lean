import LayerChoice
import FixedLayerGrid

/-! The previous clock on the selected fixed layer, including the original
read budget, the actual grid length and the terminal time. -/
noncomputable section
namespace Branching.Program.ClockEntropy.Model
open Finset Real Ordered History
open scoped Classical
variable {n p : ℕ} (M : Model n p)

theorem fixed_grid {H z : ℝ} {j m : ℕ} (ph : 0 < H)
    (bu : M.Budget H) (lo : 0 < j) (hi : j ≤ M.U.card)
    (low : 8*M.delta ≤ j)
    (hz : 0 < z) (zu : z ≤ 1/2) (tiny : 66*z ≤ exp (-(64+(m:ℝ)))/128)
    (g : ∀ i ≤ m, M.layerG j (rapidTime H i) ≤ z^2) :
    exp (-(64+(m:ℝ))) ≤ M.layerF j (rapidTime H m) := by
  let F := fun i ↦ M.layerF j (rapidTime H i)
  have init : 1/2 ≤ F 0 := by
    have a := M.layer_start (grid_growth ph 0).1.le lo hi bu
    have e : 3*rapidTime H 0*H = 3/20 := by rw [rapidTime]; field_simp
    rw [e] at a
    exact (le_div_iff₀ (by positivity : 0 < (j:ℝ))).mpr (by linarith)
  apply FixedLayerGrid.any_grid F init _ m le_rfl
  intro i hi'
  let q := z
  have hq : 0 < q := hz
  have qu : q ≤ 1/2 := zu
  let s := rapidTime H i
  let y := (64:ℝ)+i
  let h := 2*s/(15*y)
  let r := 9*y/(4*s)
  have ps : 0 < s := (grid_growth ph i).1
  have py : 0 < y := by unfold y; positivity
  have ph : 0 ≤ h := by unfold h; positivity
  have pr : 0 ≤ r := by unfold r; positivity
  have e := M.layer_step ps.le pr ph (show 1/2 ≤ 1-q by linarith) (by linarith) lo hi
  have a : 2*(h*r) = 3/5 := by unfold h r; field_simp; ring
  have b : -(s*r)/2 = -(9*y/8) := by unfold r; field_simp; ring
  rw [a,b] at e
  have l := Strong.half_two
  have v : 32/log 2 ≤ 64 := (div_le_iff₀ (by linarith : 0 < log 2)).mpr (by linarith)
  have w : exp (-(64+(m:ℝ))) ≤ exp (-y) :=
    exp_le_exp.mpr (neg_le_neg (add_le_add le_rfl (Nat.cast_le.mpr hi'.le)))
  have small : (2+32/log 2)*q ≤ exp (-y)/128 := by
    change 66*q ≤ _ at tiny
    linarith [mul_le_mul_of_nonneg_right v hq.le]
  have nxt : rapidTime H (i+1) = s+h := by
    rw [rapidTime]
    unfold h y s
    ring
  unfold F
  rw [nxt]
  have price := (errs8 hq qu (g i hi'.le)).trans small
  dsimp only [s,y] at price e ⊢
  linarith

theorem fixed_layer {H : ℝ} {a b m : ℕ}
    (large : 2^20 ≤ H) (steps : (m:ℝ) = H^150)
    (bu : M.Budget H) (pa : 0 < a) (ab : a ≤ b) (limit : b ≤ M.U.card)
    (low : 8*M.delta ≤ a) (slots : 64 ≤ (p:ℝ))
    (weight : (2:ℝ)^(-(p:ℝ)/8) ≤ exp (-(64+(m:ℝ))))
    (wide : ((m+1:ℕ):ℝ) < (2:ℝ)^(-(p:ℝ))*(log (b:ℝ)-log a)) :
    2*exp (-rapidTime H m) ≤ 1/H ∧
    ∃ j, a < j ∧ j ≤ b ∧ exp (-(64+(m:ℝ))) * j ≤ M.layerH j (rapidTime H m) := by
  have ph : 0 < H := by linarith
  have d := FixedLayerGrid.fixed_slack slots weight
  let z := (2:ℝ)^(-(p:ℝ)/2)
  have sq : z^2 = (2:ℝ)^(-(p:ℝ)) := by
    unfold z
    rw [pow_two,← rpow_add (by norm_num : (0:ℝ) < 2)]
    ring_nf
  have qu : z ≤ 1/2 := by
    have h := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
      (show -(p:ℝ)/2 ≤ -1 by linarith)
    exact h.trans_eq (by rw [rpow_neg_one,one_div])
  refine ⟨FixedLayerGrid.fixed_stop large steps,?_⟩
  obtain ⟨j,l,u,g⟩ := M.common_layer (rapidTime H) (fun i ↦ (grid_growth ph i).1.le)
    (by positivity) pa ab limit wide
  rw [← sq] at g
  have pj := pa.trans l
  have f := M.fixed_grid ph bu pj (u.trans limit) (low.trans (Nat.cast_le.mpr l.le))
    (by unfold z; positivity) qu d g
  exact ⟨j,l,u,(le_div_iff₀ (by positivity : 0 < (j:ℝ))).mp f⟩

end Branching.Program.ClockEntropy.Model
end
