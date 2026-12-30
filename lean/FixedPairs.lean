import PairCost
import FixedBlue

noncomputable section
namespace Branching.Program.Strong
open Branching.TraceBias Branching.TraceBias.Cube Branching.Program.Dyadic
open Certificate Sample Information Witness Witness.Graph Branching.Program ClockEntropy
open scoped Classical
open Real

namespace Slice
variable {K : Type} {p j t : ℕ} (D : Slice K p)

theorem fixed_sum (B : List (Fin p)) (hj : j ≤ D.us.length) (t : ℕ) :
    ∑ C ∈ D.rows.powersetCard j, ∑ x ∈ D.ls.toFinset, D.farMass B t x (D.pull C) ≤
    (D.us.length.choose j:Rat) * separated D.us D.T (reds B) D.ls j t := by
  let f (xs : List K) := Mass.count D.ls (fun x ↦ D.farMass B t x xs)
  have nn (xs) : 0 ≤ f xs := (Mass.count _).nonneg (fun x ↦ D.far_nn B t x xs)
  have a : separated D.us D.T (reds B) D.ls j t =
      (D.us.length.choose j:Rat)⁻¹ * Mass.count (choices D.us j) f := by
    rw [binom,separated,layer_eval hj]
    rfl
  have c : (D.us.length.choose j:Rat) ≠ 0 := by exact_mod_cast (Nat.choose_pos hj).ne'
  rw [a,← mul_assoc,mul_inv_cancel₀ c,one_mul]
  refine le_trans ?_ (embedSum _ _ f _ (D.pulls j) (fun _ h ↦ D.chosen h) nn)
  exact Finset.sum_le_sum (fun C _ ↦ embedSum D.ls.toFinset D.ls
    (fun x ↦ D.farMass B t x (D.pull C)) id (Function.injective_id.injOn)
      (fun _ h ↦ List.mem_toFinset.mp h) (fun _ ↦ D.far_nn _ _ _ _))

theorem fixed_price (B : List (Fin p)) (hj : j ≤ D.us.length)
    (bound : j ≤ 2*spacing (p+7)*t) :
    D.model.fixedH j B ≤ (radiusCost (p+7) t:ℝ) +
      2*(separated D.us D.T (reds B) D.ls j t:ℝ)/D.ls.length := by
  let cost := (radiusCost (p+7) t:ℝ)
  let R := D.rows.powersetCard j
  let f (C : Finset (Fin D.all.length)) (x : Bits K) := (D.farMass B t x (D.pull C):ℝ)
  have pr : 0 < (R.card:ℝ) := by
    unfold R
    rw [Finset.card_powersetCard,D.rc]
    exact_mod_cast Nat.choose_pos hj
  have pl : 0 < (D.ls.length:ℝ) := by exact_mod_cast List.length_pos_iff.mpr D.ne
  have y : D.model.fixedH j B ≤ av R (fun C ↦ cost +
      2*((∑ x ∈ D.ls.toFinset, f C x)/D.ls.length)) := by
    apply av_le
    intro C hc
    have e : D.model.raw C.toList B ≤ av D.ls.toFinset (fun x ↦ cost+2*f C x) := by
      unfold Model.raw av
      change (∑ x ∈ D.words, ClockEntropy.bits (D.model.Y C.toList B x)) / (D.words.card:ℝ) ≤ _
      rw [D.wc,words,Finset.sum_image D.winj,List.toFinset_card_of_nodup D.nx]
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x h ↦
        D.fixed_point B (List.mem_toFinset.mp h) hc bound)) pl.le
    apply e.trans_eq
    have ne : D.ls.toFinset.Nonempty := by
      apply Finset.card_pos.mp
      rw [List.toFinset_card_of_nodup D.nx]
      exact List.length_pos_iff.mpr D.ne
    rw [av_add,av_const ne,av_mul,av,List.toFinset_card_of_nodup D.nx]
  apply y.trans
  have ne : R.Nonempty := Finset.card_pos.mp (by exact_mod_cast pr)
  rw [av_add,av_const ne,av_mul]
  apply add_le_add le_rfl
  have w : (∑ C ∈ R, ∑ x ∈ D.ls.toFinset, f C x) ≤
      (R.card:ℝ)*(separated D.us D.T (reds B) D.ls j t:ℝ) := by
    dsimp only [R,f]
    rw [Finset.card_powersetCard,D.rc]
    exact_mod_cast D.fixed_sum B hj t
  rw [av,← Finset.sum_div]
  field_simp
  linarith

theorem fixed_pairs (B : List (Fin p)) (hj : j ≤ D.us.length)
    (room : spacing (p+7) ≤ j) (high : (j:ℝ) ≤ 4*(2:ℝ)^p*D.model.fixedH j B) :
    ∃ t, 0 < t ∧ spacing (p+7)*t ≤ j ∧ j ≤ 2*spacing (p+7)*t ∧
      card D.ls ≤ separated D.us D.T (reds B) D.ls j t := by
  obtain ⟨t,b,u,v⟩ := division_scale room
  refine ⟨t,b,u,v,?_⟩
  have k := cost_margin u b
  rw [big_cast] at k
  have w : 4*(2:ℝ)^p*((radiusCost (p+7) t:ℝ)+2) ≤ j := by exact_mod_cast k
  have h := (mul_le_mul_iff_right₀ (by positivity : 0 < 4*(2:ℝ)^p)).mp (w.trans high)
  have d := D.fixed_price B hj v
  have pl : 0 < (D.ls.length:ℝ) := by exact_mod_cast List.length_pos_iff.mpr D.ne
  have e := (le_div_iff₀ pl).mp (show (2:ℝ) ≤
      2*(separated D.us D.T (reds B) D.ls j t:ℝ)/D.ls.length by linarith)
  unfold card
  exact_mod_cast (show (D.ls.length:ℝ) ≤ (separated D.us D.T (reds B) D.ls j t:ℝ) by linarith)

end Slice
end Branching.Program.Strong
end
