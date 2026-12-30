import VariableClockBounds

noncomputable section
namespace Branching.Program.Strong
open Branching.TraceBias Branching.TraceBias.Cube Branching.Program.Dyadic
open Certificate Sample Information Witness Witness.Graph Branching.Program ClockEntropy
open scoped Classical
open Real

theorem log_charge {x z : ℝ} (a : ℕ) (x0 : 0 < x) (z0 : 0 ≤ z)
    (cap : x ≤ 2^a+z) : logb 2 x ≤ a+2*z := by
  have p : (0:ℝ) < 2^a := by positivity
  have j := log_le_sub_one_of_pos (div_pos x0 p)
  rw [log_div x0.ne' p.ne',log_pow] at j
  have w := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=a)
  have v : x/2^a ≤ z+1 := (div_le_iff₀ p).mpr (by
    linarith [mul_le_mul_of_nonneg_left w z0])
  apply (div_le_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))).mpr
  linarith [mul_le_mul_of_nonneg_right half_two z0]

variable {K : Type} {n p j t : ℕ}
namespace Slice
variable (D : Slice K p)

theorem inside_card (B : List (Fin p)) {x} (hx : x ∈ D.ls)
    {C : Finset (Fin D.all.length)} (hc : C ∈ D.rows.powersetCard j) :
    (D.model.Y C.toList B (D.word x)).card ≤ (cell D.T (reds B) (D.pull C) D.ls x).length := by
  let Y := (cell D.T (reds B) (D.pull C) D.ls x).toFinset
  have inc : D.model.Y C.toList B (D.word x) ⊆ Y.image D.word := by
    intro y hy
    have hx' : D.word x ∈ D.model.X := Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hx)
    obtain ⟨mem,ag,fix⟩ := (D.model.memY hx').mp hy
    change y ∈ D.words at mem
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp mem
    have h := List.mem_toFinset.mp hz
    refine Finset.mem_image.mpr ⟨z,List.mem_toFinset.mpr ((cell_mem _ _ _ _).mpr ⟨h,?_,?_⟩),rfl⟩
    · intro k hk
      by_cases e : k ∈ D.all
      · obtain ⟨i,rfl⟩ := List.mem_iff_get.mp e
        have a : i ∉ C.toList := by
          intro b
          apply hk
          rw [← List.mem_toFinset,D.pull_eq hc]
          exact Finset.mem_image_of_mem _ (Finset.mem_toList.mp b)
        exact fix i a
      exact D.fixed z h x hx k e
    · exact D.split B x z hx h (fun i hi ↦ ag i (mt List.mem_toFinset.mpr hi))
  exact (Finset.card_le_card inc).trans (Finset.card_image_le.trans (List.toFinset_card_le _))

def farMass (B : List (Fin p)) (t : ℕ) (x : Bits K) (xs : List K) :=
  Mass.count D.ls (distant D.us D.T (reds B) t D.ls xs x)

theorem far_nn (B : List (Fin p)) (t : ℕ) (x : Bits K) (xs : List K) :
    0 ≤ D.farMass B t x xs := (Mass.count _).nonneg fun _ ↦ ind_pos _

theorem fixed_point (B : List (Fin p)) {x} (hx : x ∈ D.ls)
    {C : Finset (Fin D.all.length)} (hc : C ∈ D.rows.powersetCard j)
    (bound : j ≤ 2*spacing (p+7)*t) :
    ClockEntropy.bits (D.model.Y C.toList B (D.word x)) ≤
      (radiusCost (p+7) t:ℝ) + 2*(D.farMass B t x (D.pull C):ℝ) := by
  have m := mem_choices.mp (D.chosen hc)
  have u : (D.pull C).length ≤ 2*spacing (p+7)*t := m.2.trans_le bound
  have l := cell_split D.us D.T (reds B) D.nx (D.sub.nodup D.nd) m.1 u x
  rw [card,big_cast] at l
  have hx' : D.word x ∈ D.model.X := Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hx)
  apply log_charge
  · exact_mod_cast Finset.card_pos.mpr (show (D.model.Y C.toList B (D.word x)).Nonempty
      from ⟨_,inside _ _ hx'⟩)
  · exact_mod_cast D.far_nn B t x (D.pull C)
  · apply (Nat.cast_le.mpr (D.inside_card B hx hc)).trans
    exact_mod_cast l

end Slice
end Branching.Program.Strong
end
