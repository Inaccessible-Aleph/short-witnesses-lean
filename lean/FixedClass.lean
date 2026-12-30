import LayerInterval
import FixedBlue
import VariableClockBounds

noncomputable section
namespace Branching.Program.Strong
open Branching.TraceBias Branching.TraceBias.Cube Branching.Program.Dyadic
open Certificate Sample Information Witness Witness.Graph Branching.Program ClockEntropy
open scoped Classical
open Real

variable {K : Type} {n p h a l u b d : ℕ}

theorem interval_entropy (M : Model n p) (hh : 2^18 ≤ h)
    (hp : p = slotCount h) (hb : p = h*b) (pa : 0 < l)
    (hu : u = 2^height p*l) (limit : u ≤ M.U.card)
    (bu : M.Budget (4*(h:ℝ))) (low : 8*M.delta ≤ l) :
    ∃ (B : List (Fin p)) (j : ℕ), B.toFinset.card ≤ b ∧ l < j ∧ j ≤ u ∧
      (j:ℝ) ≤ 4*(2:ℝ)^p*M.fixedH j B := by
  let H := 4*(h:ℝ)
  let m := (4*h)^150
  let y := 64+H^150
  let s := rapidTime H m
  have step : H^150 = (m:ℝ) := by simp [H,m]
  have slot : p = 1024*h^2*2^(4*(1024*h^2)) := by
    rw [hp,slotCount,batchSize,blockIndex,Nat.mul_assoc 1024 h h,← pow_two]
  have sm : 16*h*(66+m) ≤ p := Model.fixed_slots hh slot rfl
  have h0 : 0 < h := by omega
  have live : 16*(66+m) ≤ b := by
    apply Nat.le_of_mul_le_mul_left _ h0
    rw [← hb,← mul_assoc,mul_comm h]
    exact sm
  have big : 16*(y+2) ≤ b := by
    have e : (16:ℝ)*(66+m) ≤ b := by exact_mod_cast live
    unfold y
    rw [step]
    linarith
  obtain ⟨stop,j,lo,hi,high⟩ := M.interval_clock hh slot hu pa limit bu low
  have ph : 0 < (h:ℝ) := by positivity
  have ps := (grid_growth (by unfold H; positivity : 0 < H) m).1
  change 2*exp (-s) ≤ 1/(4*(h:ℝ)) at stop
  have qs : exp (-s)*p ≤ (b:ℝ)/8 := by
    rw [hb,Nat.cast_mul]
    have z := (le_div_iff₀ (by positivity : 0 < 4*(h:ℝ))).mp stop
    linarith [mul_le_mul_of_nonneg_right z (Nat.cast_nonneg (α:=ℝ) b)]
  obtain ⟨B,cap,g⟩ := M.fix_blue (s:=s) ps.le qs big (pa.trans lo) (hi.trans limit) high
  have w : (2:ℝ)^(-(p:ℝ)) ≤ exp (-y) := by
    unfold y
    rw [step]
    refine le_trans ?_ (Model.fixed_reserve hh sm).2
    exact rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) p])
  rw [rpow_neg (by norm_num : (0:ℝ) ≤ 2),rpow_natCast] at w
  have v := (mul_le_mul_of_nonneg_right w (Nat.cast_nonneg (α:=ℝ) j)).trans
    (show exp (-y)*j ≤ 2*M.fixedH j B by linarith)
  rw [inv_mul_eq_div] at v
  have e := (div_le_iff₀ (by positivity : (0:ℝ) < 2^p)).mp v
  exact ⟨B,j,cap,lo,hi,by linarith [Nat.cast_nonneg (α:=ℝ) j]⟩

theorem interval_class (D : Slice K p) (hh : 2^18 ≤ h) (hp : p = slotCount h)
    (hb : p = h*b) (pa : 0 < l) (hu : u = 2^height p*l) (limit : u ≤ D.us.length)
    (budget : Budget D.T (indices p) D.ls D.all a)
    (cap : p*a ≤ 4*h*D.us.length)
    (density : big D.all.length ≤ big d*card D.ls) (low : 16*d+16 ≤ l) :
    ∃ (B : List (Fin p)) (j : ℕ), B.toFinset.card ≤ b ∧ l < j ∧ j ≤ u ∧
      (j:ℝ) ≤ 4*(2:ℝ)^p*D.model.fixedH j B := by
  have len : D.model.U.card = D.us.length := D.rc
  have total : D.model.Budget (4*(h:ℝ)) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    rw [len]
    exact_mod_cast (D.total budget _ (List.mem_toFinset.mp hy)).trans cap
  refine interval_entropy D.model hh hp hb pa hu (by rw [len]; exact limit) total ?_
  have d0 := (density_iff D).mp density
  have hi : 8*(d:ℝ) ≤ l := by exact_mod_cast (show 8*d ≤ l by omega)
  linarith

end Branching.Program.Strong
end
