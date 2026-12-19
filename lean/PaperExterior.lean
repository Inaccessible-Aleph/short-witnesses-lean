import PaperMarginal

noncomputable section
namespace Branching.Program.Paper.ClockProof
open Finset Real Ordered History
open scoped Classical

/-! Entropy after exposing all exterior bits. -/
variable {n p : ℕ}

theorem baseLog : logb 2 2 = 1 :=
  div_self (log_pos (by norm_num : (1:ℝ)<2)).ne'

theorem half_price : cost (1/2) (1/2) ≤ 3 := by
  have a : (1-(1:ℝ)/2)^((1:ℝ)/2) ≤ 3/4 := by
    rw [← Real.sqrt_eq_rpow]
    exact sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have b : (1:ℝ)/4 ≤ 1-(1-(1:ℝ)/2)^((1:ℝ)/2) := by linarith
  have l := Real.log_pos (show (1:ℝ)<2 by norm_num)
  have z := div_le_div_of_nonneg_right (Real.log_le_log (by norm_num) b) l.le
  change logb 2 (1/4) ≤ logb 2 _ at z
  have eq : logb 2 (1/4) = -2 := by
    rw [show (4:ℝ) = 2*2 by norm_num,logb_div (by norm_num) (by norm_num),
      logb_mul (by norm_num) (by norm_num),logb_one,baseLog]
    norm_num
  rw [eq] at z
  rw [cost,logb_div one_ne_zero (by norm_num : (2:ℝ) ≠ 0),logb_one,baseLog]
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<1-1/2)]
  linarith

def extCell (X : Cell (Fin n)) (D : List (Fin n)) := cell X (fun _ ↦ (0:ℕ)) D

theorem exterior (X : Cell (Fin n)) (ne : X.Nonempty) (D : List (Fin n)) (nd : D.Nodup) :
    (D.length:ℝ) - (n - bits X) ≤ av X (fun x ↦ bits (extCell X D x)) := by
  let R := (univ : Finset (Fin n)) \ D.toFinset
  let f := fun (x : W n) (k : R) ↦ x k
  let N : ℝ := 2^R.card
  let Y := extCell X D
  have pos : 0 < N := by unfold N; positivity
  have px : (0:ℝ)<X.card := by exact_mod_cast ne.card_pos
  have m (x) (hx : x ∈ X) : (Y x).Nonempty := ⟨x,inside _ _ hx⟩
  have fibers (x : W n) : X.filter (fun y ↦ f y = f x) = Y x := by
    ext y
    simp only [Y,extCell,cell,mem_filter,true_and]
    refine and_congr_right fun _ ↦ ⟨fun e k h ↦ ?_,fun e ↦ ?_⟩
    · exact congrFun e ⟨k,by simp [R,h]⟩
    · funext k
      exact e k (fun h ↦ (mem_sdiff.mp k.property).2 (List.mem_toFinset.mpr h))
  let w := fun x ↦ (X.card:ℝ)/N / (Y x).card
  have mass : ∑ x ∈ X, w x ≤ ∑ _ ∈ X, (1:ℝ) := by
    rw [← sum_fiberwise_of_maps_to (t:=X.image f) (g:=f) (fun x hx ↦ mem_image_of_mem f hx) w]
    have v (j) (hj : j ∈ X.image f) :
        ∑ x ∈ X.filter (fun y ↦ f y = j), w x = (X.card:ℝ)/N := by
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
      have a : ((Y x).card:ℝ) ≠ 0 := by exact_mod_cast (m x hx).card_pos.ne'
      rw [fibers]
      calc
        _ = ∑ _ ∈ Y x, (X.card:ℝ)/N/(Y x).card :=
          sum_congr rfl fun y hy ↦ by unfold w; rw [show Y y = Y x from same hy]
        _ = _ := by rw [sum_const,nsmul_eq_mul,mul_div_cancel₀ _ a]
    rw [sum_congr rfl v,sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul,mul_one]
    have b : (X.image f).card ≤ 2^R.card := by
      simpa [Fintype.card_fun] using card_le_univ (X.image f)
    have t : ((X.image f).card:ℝ) ≤ N := by unfold N; exact_mod_cast b
    exact (mul_le_mul_of_nonneg_right t (by positivity : 0 ≤ (X.card:ℝ)/N)).trans_eq
      (mul_div_cancel₀ _ pos.ne')
  have wp (x) (hx : x ∈ X) : 0 < w x :=
    div_pos (div_pos px pos) (by exact_mod_cast (m x hx).card_pos)
  have h := logsum X (fun _ ↦ 1) w (fun _ _ ↦ one_pos) wp mass
  have eq (x) (hx : x ∈ X) : info 1 (w x) =
      bits (Y x) - ((D.length:ℝ) - (n - bits X)) := by
    have yc : ((Y x).card:ℝ) ≠ 0 := by exact_mod_cast (m x hx).card_pos.ne'
    have size : R.card + D.length = n := by
      rw [← List.toFinset_card_of_nodup nd]
      simpa [R] using card_sdiff_add_card_eq_card (subset_univ D.toFinset)
    have sz : (R.card:ℝ)+D.length = n := by exact_mod_cast size
    have price : logb 2 N = (R.card:ℝ) := by
      unfold N
      rw [← rpow_natCast,logb_rpow_eq_mul_logb_of_pos (by norm_num),baseLog,mul_one]
    unfold w
    rw [info,logb_one,logb_div (div_pos px pos).ne' yc,logb_div px.ne' pos.ne',price]
    unfold bits
    linarith
  rw [sum_congr rfl eq] at h
  have b : 0 ≤ av X (fun x ↦ bits (Y x) - ((D.length:ℝ) - (n - bits X))) :=
    div_nonneg h px.le
  rw [av_sub,av_const ne] at b
  exact sub_nonneg.mp b

end Branching.Program.Paper.ClockProof
