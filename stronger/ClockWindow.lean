import ClockGrid
import ClockCounts
noncomputable section
namespace Branching.Program.Strong
open Branching.TraceBias Branching.TraceBias.Cube Branching.Program.Dyadic
open Certificate Sample Information Witness Witness.Graph Paper Paper.ClockProof
open scoped Classical

open Real
variable {H m D p E N u d S : ℕ}

namespace Scales
variable (c : Scales H m D p E)
include c

theorem margin (large : E^32*(S+d+2) ≤ N) :
    p ≤ N ∧ 0 < N ∧ E^12 ≤ √(N:ℝ) ∧ (d+S*p+1)*E^12 ≤ N := by
  obtain ⟨h,hp,pe,_⟩ := c.enough
  have ep : 0 < E := by omega
  have small : E^32 ≤ N := (Nat.le_mul_of_pos_right _ (by omega : 0 < S+d+2)).trans large
  have x := (Nat.le_self_pow (by decide : 32 ≠ 0) E).trans small
  refine ⟨by omega,by omega,?_,?_⟩
  · apply (le_sqrt (by positivity) (by positivity)).mpr
    rw [← pow_mul]
    exact_mod_cast (Nat.pow_le_pow_right ep (show 12*2 ≤ 32 by decide)).trans small
  have a : d+S*p+1 ≤ E*(S+d+2) := by
    have y := Nat.mul_le_mul_left S pe
    have l := Nat.le_mul_of_pos_left d ep
    nlinarith only [y,l,ep]
  calc
    _ ≤ E*(S+d+2)*E^12 := Nat.mul_le_mul_right _ a
    _ = E^13*(S+d+2) := by ring
    _ ≤ E^32*(S+d+2) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right ep (by decide))
    _ ≤ N := large

theorem sliver {Δ : ℝ} (large : E^32*(S+d+2) ≤ N)
    (rows : N ≤ 9*u) (dn : 0 ≤ Δ) (bound : Δ ≤ (d+S*p+1:ℕ)) :
    p ≤ √(N:ℝ) ∧ log ((Δ+√N)/u)/4 ≤ -2*log E := by
  obtain ⟨_,n,root,defi⟩ := c.margin large
  obtain ⟨hh,hp,pe,_⟩ := c.enough
  have pos : 0 < u := by omega
  have ep : 0 < E := by omega
  have pp : (p:ℝ) ≤ E := Nat.cast_le.mpr pe
  have eq : (1:ℝ) ≤ E := by exact_mod_cast ep
  have nn : (0:ℝ) < N := by exact_mod_cast n
  have eu : (0:ℝ) < u := by exact_mod_cast pos
  have ep' : (0:ℝ) < E := by linarith
  refine ⟨pp.trans ((le_self_pow₀ eq (by decide : 12 ≠ 0)).trans root),?_⟩
  have v : Δ*E^12 ≤ (N:ℝ) :=
    (mul_le_mul_of_nonneg_right bound (by positivity)).trans (by exact_mod_cast defi)
  have a := mul_le_mul_of_nonneg_left root (sqrt_nonneg (N:ℝ))
  rw [mul_self_sqrt nn.le] at a
  have b : (18:ℝ) ≤ (E:ℝ)^4 :=
    le_trans (by exact_mod_cast (show 18 ≤ E by omega)) (le_self_pow₀ eq (by decide))
  have r : (N:ℝ) ≤ 9*u := by exact_mod_cast rows
  have z : (Δ+√N)/u ≤ 1/(E:ℝ)^8 := by
    rw [div_le_div_iff₀ eu (by positivity),one_mul]
    apply le_of_mul_le_mul_right _ (show 0 < (E:ℝ)^4 by positivity)
    rw [mul_assoc,← pow_add]
    norm_num
    linarith only [v,a,r,mul_le_mul_of_nonneg_left b eu.le]
  have y := log_le_log (by positivity) z
  rw [log_div one_ne_zero (by positivity),log_one,log_pow] at y
  norm_num at y
  linarith

set_option maxHeartbeats 800000 in
theorem extract {K : Type} (A : Slice K p)
    (large : E^32*(S+d+2) ≤ A.all.length) (rows : A.all.length ≤ 9*A.us.length)
    (density : big A.all.length ≤ big (d+S*p+1)*card A.ls)
    {a : ℕ} (budget : Budget A.T (indices p) A.ls A.all a)
    (cap : p*a ≤ H*A.us.length) :
    ∃ (B : List (Fin p)) (j : ℕ), B.toFinset.card*H ≤ p ∧
      A.all.length ≤ j^2 ∧ j*E^2 ≤ 2*A.all.length ∧
      big A.all.length ≤ big (p*j)*card A.ls ∧
      tiny (p*j)*card A.ls ≤ separated A.us A.T (Slice.reds B) A.ls j (j/2) := by
  have n := (c.margin large).2.1
  obtain ⟨hh,hp,pe,_⟩ := c.enough
  have ph : (0:ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have ep : (0:ℝ) < E := by exact_mod_cast (show 0 < E by omega)
  have u : A.model.U.card = A.us.length := A.rc
  have dn : 0 ≤ A.model.delta := ClockProof.nonnegative _ A.model.ne
  obtain ⟨root,z⟩ := c.sliver large rows dn ((density_iff A).mp density)
  have e : A.model.edge ≤ -2*log E := by rw [Model.edge,u]; exact z
  have tail : (p:ℝ)^4 ≤ -A.model.edge := by
    rw [← c.logE] at e
    linarith [mul_le_mul_of_nonneg_left half_two (by positivity : 0 ≤ (p:ℝ)^4)]
  have small : exp A.model.edge*(E:ℝ)^2 ≤ 1 := by
    rw [← exp_log (pow_pos ep 2),← exp_add,exp_le_one_iff,log_pow]
    norm_num
    linarith
  obtain ⟨ready,cost,low⟩ := c.prepared root tail small
  have total : A.model.Budget H := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    rw [u]
    exact_mod_cast (A.total budget _ (List.mem_toFinset.mp hy)).trans cap
  obtain ⟨B,j,blue,_,ju,up,lo,good⟩ := A.model.obtain_layer _ (by positivity) n
    (by omega) total ready
  have gap : A.model.delta+√A.all.length ≤ (j:ℝ) := by
    apply le_of_mul_le_mul_right _ (exp_pos A.model.edge)
    exact (mul_le_mul_of_nonneg_left low (add_nonneg dn (sqrt_nonneg _))).trans lo
  refine ⟨B,j,?_,?_,?_,?_,?_⟩
  · rw [one_div,inv_mul_eq_div] at blue
    exact_mod_cast (le_div_iff₀ ph).mp blue
  · have le : √(A.all.length:ℝ) ≤ j := by linarith
    exact_mod_cast (sqrt_le_iff.mp le).2
  · have y := mul_le_mul_of_nonneg_right up (_root_.sq_nonneg (E:ℝ))
    rw [mul_assoc] at y
    have x := mul_le_mul_of_nonneg_left small
      (show 0 ≤ 2*(A.all.length:ℝ) by positivity)
    rw [mul_one] at x
    exact_mod_cast y.trans x
  · apply (density_iff A).mpr
    apply le_trans _ (Nat.cast_le.mpr (Nat.le_mul_of_pos_left j (by omega : 0 < p)))
    linarith [sqrt_nonneg (A.all.length:ℝ)]
  · apply A.bulk (u ▸ ju)
    apply convert_exp cost
    exact (real_chance A.model B j).symm ▸ good

end Scales
end Branching.Program.Strong
end
