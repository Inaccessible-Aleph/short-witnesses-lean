import QuarticScale
import MaskPropagation
import LogDistance

/-! Terminal entropy, a single set of blue segments, and a positive distance. -/
noncomputable section
namespace Branching.Program.Strong
open Branching.TraceBias Branching.TraceBias.Cube Branching.Program.Dyadic
open Certificate Sample Information Witness Witness.Graph Branching.Program ClockEntropy
open scoped Classical

namespace Slice
variable {K : Type} {p : ℕ} (D : Slice K p)

theorem bulkAt {z : ℕ} {B : List (Fin p)} {j : ℕ} (hj : j ≤ D.us.length)
    (v : tiny z ≤ ClockEntropy.chance D.words D.rows D.label B.toFinset j) :
    tiny z*card D.ls ≤ separated D.us D.T (reds B) D.ls j (j/2) := by
  have cp : 0 < (D.words.card:Rat) := by
    rw [D.wc]
    exact_mod_cast List.length_pos_of_ne_nil D.ne
  unfold ClockEntropy.chance at v
  have b := (le_div_iff₀ cp).mp v
  rw [D.wc,D.rc,binom,words,Finset.sum_image D.winj] at b
  let f := fun x ↦ (ways D.us.length j)⁻¹ * Mass.count (choices D.us j) (D.tally B j x)
  have w : 0 ≤ (ways D.us.length j)⁻¹ := by rw [← binom]; positivity
  have nn : ∀ x z, 0 ≤ D.tally B j x z :=
    fun _ _ ↦ (Mass.count _).nonneg (fun _ ↦ ind_pos _)
  have h := embedSum D.ls.toFinset D.ls f id (Function.injective_id.injOn)
    (fun _ h ↦ List.mem_toFinset.mp h) (fun x ↦
      mul_nonneg w ((Mass.count _).nonneg (nn x)))
  have e : Mass.count D.ls f = separated D.us D.T (reds B) D.ls j (j/2) := by
    unfold f
    rw [(Mass.count _).scale, Mass.commute_count, separated,layer_eval hj]
    rfl
  rw [← e]
  refine b.trans (le_trans ?_ h)
  apply Finset.sum_le_sum
  intro x hx
  apply mul_le_mul_of_nonneg_left _ w
  refine le_trans ?_ (embedSum _ _ _ _ (D.pulls j) (fun _ h ↦ D.chosen h) (nn x))
  apply Finset.sum_le_sum
  intro C hc
  split
  · exact D.point B (List.mem_toFinset.mp hx) hc (by assumption)
  · exact nn _ _

end Slice

open Real
variable {H m D p E N u d S : ℕ}

namespace QuarticScales
variable (c : QuarticScales H m D p E)
include c

set_option maxHeartbeats 1700000

theorem terminal (M : Model N p) (pos : 0 < N) (all : 0 < M.U.card)
    (budget : M.Budget H) (tail : M.edge ≤ -2*log E)
    (tiny : exp M.edge ≤ 1/8) :
    ∃ x ∈ Set.Ioo (2*M.edge) M.edge, ∃ s : ℝ, 0 ≤ s ∧ 2*exp (-s) ≤ 1/(H:ℝ) ∧
      exp (-(16*(m:ℝ)^2)) ≤ M.F s (exp x) := by
  have hh : (2:ℝ)^40 ≤ H := by
    have := c.hh
    exact_mod_cast (show 2^40 ≤ H by omega)
  have hm : (H:ℝ) ≤ m := by exact_mod_cast c.scales.1
  have ph : 0 < (H:ℝ) := by linarith
  have width : 2^48*((D:ℝ)^2) ≤ -M.edge := by
    rw [← c.logE] at tail
    linarith only [tail,mul_le_mul_of_nonneg_left half_two (show 0 ≤ (D:ℝ)^2 by positivity)]
  rw [c.hd,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at width
  let U := √(m:ℝ)
  have e : U^2 = m := sq_sqrt (Nat.cast_nonneg _)
  have r : U^4 = (m:ℝ)^2 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,e]
  have big : 65536 ≤ U := (le_sqrt (by norm_num) (Nat.cast_nonneg _)).mpr (by linarith)
  have z : 0 < (m:ℝ)^2 := by have j : 0 < (m:ℝ) := ph.trans_le hm; exact pow_pos j _
  have neg : M.edge < 0 := by nlinarith
  have room : U^4 < 1/(2^40*U^4)*(5*M.edge/4 - 7*M.edge/4) := by
    rw [r,one_div,inv_mul_eq_div,lt_div_iff₀ (by positivity)]
    linarith only [width,mul_pos z z]
  have ini : 8*M.delta ≤ M.size (exp (7*M.edge/4)) := by
    have b := (M.window_bounds pos all neg (x:=7*M.edge/4) ⟨by linarith,by linarith⟩).1
    have a : 0 ≤ M.size (exp (7*M.edge/4)) := by unfold Model.size; positivity
    linarith only [b,mul_le_mul_of_nonneg_left tiny a,sqrt_nonneg (N:ℝ)]
  obtain ⟨x,hx,s,hs,q,f⟩ := M.sweep all ph big (by linarith) (by linarith) room budget ini
  rw [r] at f
  refine ⟨x,⟨by linarith [hx.1],by linarith [hx.2]⟩,s,hs,?_,f⟩
  rw [exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) ph,one_mul]
  apply (log_le_iff_le_exp (by positivity)).mp
  apply le_trans _ q
  rw [e,le_div_iff₀ (by positivity),c.hm,distance]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right (Nat.le_ceil (log (2*(H:ℝ)))) ph.le,
    mul_nonneg ph.le (Nat.cast_nonneg (α:=ℝ) ⌈log (2*(H:ℝ))⌉₊)]

theorem separation (M : Model N p) (pos : 0 < N) (all : 0 < M.U.card)
    (budget : M.Budget H) (tail : M.edge ≤ -2*log E)
    (root : p ≤ √(N:ℝ)) (sml : exp M.edge * E^2 ≤ (1:ℝ)) :
    ∃ (B : List (Fin p)) (j : ℕ), (B.toFinset.card:ℝ) ≤ 1/(H:ℝ)*p ∧
      j ≤ M.U.card ∧ (j:ℝ) ≤ 2*N*exp M.edge ∧
      M.delta + √N ≤ j ∧ exp (-((D:ℝ)/2)*j) ≤ M.probability B j := by
  let w := exp (-(16*(m:ℝ)^2))
  have wp : 0 < w := exp_pos _
  have hl : 0 < log 2 := by linarith [half_two]
  have rp : 0 < Model.rate w := by unfold Model.rate; positivity
  obtain ⟨a,c₁,e,_⟩ := c.enough
  obtain ⟨hm,md,dp,_,_⟩ := c.scales
  have h : (1024:ℝ) ≤ H := by exact_mod_cast a
  have hp : (H:ℝ) ≤ p := by exact_mod_cast c₁
  have pe : (p:ℝ) ≤ E := by exact_mod_cast e
  have hd : (1024:ℝ) ≤ D := by exact_mod_cast (show 1024 ≤ D by omega)
  have d : (D:ℝ) ≤ p := by exact_mod_cast dp
  have dh : 0 < (D:ℝ) := by linarith
  have pp : 0 < (p:ℝ) := by linarith
  have hh : 0 < (H:ℝ) := by linarith
  have ep : 0 < (E:ℝ) := by linarith
  have small : exp M.edge ≤ 1/8 := by
    have y : (8:ℝ) ≤ (E:ℝ)^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left y (exp_pos M.edge).le]
  have neg : M.edge < 0 := exp_lt_one_iff.mp (by linarith)
  have mass : 16*(H:ℝ)^2 ≤ p*w := c.weight
  have pw : 16384 ≤ p*w := by nlinarith [_root_.sq_nonneg ((H:ℝ)-1024)]
  have pr : 256 ≤ Model.rate w*p := by
    unfold Model.rate
    linarith [mul_le_mul_of_nonneg_right half_two (mul_pos pp wp).le]
  obtain ⟨x,hx,s,hs,last,ent⟩ := c.terminal M pos all budget tail small
  have ht := exp_pos x
  have tu := exp_le_one_iff.mpr (hx.2.trans neg).le
  have m₀ : 0 < M.size (exp x) := by unfold Model.size; positivity
  obtain ⟨b,z⟩ := M.window_bounds pos all neg hx
  have dn : 0 ≤ M.delta := ClockEntropy.nonnegative _ M.ne
  have rt : (p:ℝ) ≤ M.size (exp x) := by
    linarith [mul_le_mul_of_nonneg_left small m₀.le]
  have pen : exp (-((D:ℝ)/2)) ≤ Model.rate w/4 := by
    have low : 16 ≤ exp ((D:ℝ)/2-16*(m:ℝ)^2) := by
      have l : (D:ℝ) = 128*(m:ℝ)^2 := by exact_mod_cast c.hd
      linarith [add_one_le_exp ((D:ℝ)/2-16*(m:ℝ)^2)]
    have f := mul_le_mul_of_nonneg_left low (exp_pos (-((D:ℝ)/2))).le
    rw [← exp_add,show -((D:ℝ)/2) + ((D:ℝ)/2-16*(m:ℝ)^2) = -(16*(m:ℝ)^2) by ring] at f
    change _ ≤ w at f
    unfold Model.rate
    linarith [mul_le_mul_of_nonneg_right half_two wp.le]
  have many : 16 ≤ (1/(H:ℝ))^2*p*w := by field_simp; linarith
  obtain ⟨B,j,hB,ju,lo,up,good⟩ := M.logExtraction (by positivity) pen hs ht.le tu
    (by positivity) m₀ wp
    ((show 8 ≤ (p:ℝ)*w by linarith).trans (mul_le_mul_of_nonneg_right rt wp.le))
    ((show 4 ≤ Model.rate w*p by linarith).trans (mul_le_mul_of_nonneg_left rt rp.le))
    many last ent
  refine ⟨B,j,hB,ju,by linarith,b.trans ((mul_le_mul_of_nonneg_left ?_ m₀.le).trans
    (by rw [mul_comm]; exact lo)),good⟩
  have er : 256 ≤ Model.rate w*E := pr.trans (mul_le_mul_of_nonneg_left pe rp.le)
  apply le_of_mul_le_mul_right _ (show 0 < (E:ℝ)^2 by positivity)
  apply sml.trans
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right er ep.le,d,pe,ep]

set_option maxHeartbeats 1200000 in
theorem extract {K : Type} (A : Slice K p)
    (large : E^32*(S+d+2) ≤ A.all.length) (rows : A.all.length ≤ 9*A.us.length)
    (density : big A.all.length ≤ big (d+S*p+1)*card A.ls)
    {a : ℕ} (budget : Budget A.T (indices p) A.ls A.all a)
    (cap : p*a ≤ H*A.us.length) :
    ∃ (B : List (Fin p)) (j : ℕ), B.toFinset.card*H ≤ p ∧
      A.all.length ≤ j^2 ∧ j*E^2 ≤ 2*A.all.length ∧
      big A.all.length ≤ big (D*j)*card A.ls ∧
      tiny (D*j)*card A.ls ≤ separated A.us A.T (Slice.reds B) A.ls j (j/2) := by
  have n := (c.margin large).2.1
  obtain ⟨hh,hp,pe,_⟩ := c.enough
  have ph : (0:ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have ep : (0:ℝ) < E := by exact_mod_cast (show 0 < E by omega)
  have u : A.model.U.card = A.us.length := A.rc
  have dn : 0 ≤ A.model.delta := ClockEntropy.nonnegative _ A.model.ne
  obtain ⟨root,z⟩ := c.sliver large rows dn ((density_iff A).mp density)
  have e : A.model.edge ≤ -2*log E := by rw [Model.edge,u]; exact z
  have small : exp A.model.edge*(E:ℝ)^2 ≤ 1 := by
    rw [← exp_log (pow_pos ep 2),← exp_add,exp_le_one_iff,log_pow]
    norm_num
    linarith
  have total : A.model.Budget H := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    rw [u]
    exact_mod_cast (A.total budget _ (List.mem_toFinset.mp hy)).trans cap
  obtain ⟨B,j,blue,ju,up,gap,good⟩ := c.separation A.model n (by omega) total e root small
  have cost : (D:ℝ)/2 ≤ D*log 2 := by
    linarith [mul_le_mul_of_nonneg_left half_two (Nat.cast_nonneg (α:=ℝ) D)]
  have hD := c.scales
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
    apply le_trans _ (Nat.cast_le.mpr (Nat.le_mul_of_pos_left j (by omega : 0 < D)))
    linarith [sqrt_nonneg (A.all.length:ℝ)]
  · apply A.bulkAt (u ▸ ju)
    apply convert_exp cost
    exact (real_chance A.model B j).symm ▸ good

end QuarticScales
end Branching.Program.Strong
end
