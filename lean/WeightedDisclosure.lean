import EntropyEnvelope
import RelativeEntropy

/-! Conditional entropy under a positive likelihood on the original domain. -/
noncomputable section
namespace Branching.Program.Protection
open ClockEntropy Ordered History Finset Real
open scoped Classical

variable {n p : ℕ}

/-- A finite class of Boolean inputs. -/
abbrev Domain (n : ℕ) := Cell (Fin n)

/-- Unnormalized weights on the Boolean cube. -/
abbrev Weights (n : ℕ) := W n → ℝ

/-- Every input has positive weight. -/
def Pos (w : Weights n) := ∀ x, 0 < w x

/-- Total weight of an input class. -/
def vol (w : Weights n) (X : Domain n) := ∑ x ∈ X, w x

/-- The part of a class with the prescribed bit value. -/
def side (X : Domain n) (k : Fin n) (b : Bool) := X.filter fun x ↦ x k = b

/-- Marginal probability of a bit value in the weighted class. -/
def prob (w : Weights n) (X : Domain n) (k : Fin n) (b : Bool) :=
  vol w (side X k b) / vol w X

/-- Binary information of one input conditional on its class. -/
def remH (w : Weights n) (X : Domain n) (x : W n) :=
  logb 2 (vol w X) - logb 2 (w x)

/-- Binary information of the observed value in one coordinate. -/
def bitH (w : Weights n) (X : Domain n) (k : Fin n) (x : W n) :=
  -logb 2 (prob w X k (x k))

/-- The unnormalized integral against the input weights. -/
def sumW (w : Weights n) (X : Domain n) (f : W n → ℝ) := ∑ x ∈ X, w x * f x

variable {w : Weights n} {X : Domain n} (hw : Pos w) (ne : X.Nonempty)

/-- Split a weighted integral along the two possible bit values. -/
theorem partition (w : Weights n) (X : Domain n) (k : Fin n) (f : W n → ℝ) :
    sumW w X f = sumW w (side X k false) f + sumW w (side X k true) f := by
  simp only [sumW,side,sum_filter,← sum_add_distrib]
  exact sum_congr rfl fun x _ ↦ by cases x k <;> simp

/-- Opposite bit classes account for the whole mass. -/
theorem vol_sides (w : Weights n) (X : Domain n) (k : Fin n) (b : Bool) :
    vol w (side X k b) + vol w (side X k (!b)) = vol w X := by
  have h := partition w X k (fun _ ↦ 1)
  simp only [sumW,mul_one] at h
  cases b <;> simp only [Bool.not_true,Bool.not_false,vol] <;> linarith

include hw ne in
/-- A nonempty class has positive mass. -/
theorem vp : 0 < vol w X := sum_pos (fun x _ ↦ hw x) ne

include hw in
/-- Both values of a live bit have positive mass. -/
theorem sp {k : Fin n} (hk : k ∈ live X) (b : Bool) : 0 < vol w (side X k b) := by
  obtain ⟨x,hx,h⟩ := frozen_freq ((mem_filter.mp hk).2 b)
  exact vp hw ⟨x,mem_filter.mpr ⟨hx,h⟩⟩

include hw ne in
/-- The two marginal probabilities sum to one. -/
theorem prob_sides (k : Fin n) (b : Bool) :
    prob w X k b + prob w X k (!b) = 1 := by
  rw [prob,prob,← add_div,vol_sides,div_self (vp hw ne).ne']

/-- Product of the live marginals, extended by fair bits off the live set. -/
def law (hw : Pos w) (ne : X.Nonempty) : Product (Fin n) where
  prob k b := if k ∈ live X then prob w X k b else 1/2
  pos k b := by
    split
    · next h => exact div_pos (sp hw h b) (vp hw ne)
    · norm_num
  total k := by
    split
    · next h => simpa [h] using prob_sides hw ne k false
    · next h => norm_num [h]

include hw ne in
/-- Revealing a label tuple costs at most a divergence charge and its literal prices. -/
theorem split (M : Model n p) (sub : X ⊆ M.X) (B : List (Fin p))
    {a : ℝ} (ha : 0 < a) (hu : a < 1) :
    sumW w X (remH w X) -
      sumW w X (fun x ↦ remH w (X.filter fun y ↦ M.tag B y = M.tag B x) x) ≤
    a/(1-a) * ((∑ k ∈ live X, sumW w X (bitH w X k)) - sumW w X (remH w X)) +
      ∑ k ∈ live X, sumW w X (fun x ↦ literal a (law hw ne) k (M.stamp B (M.tag B x) k)) := by
  let z := M.tag B
  let q := law hw ne
  let I := X.image z
  let Y := fun j ↦ X.filter fun x ↦ z x = j
  let W₀ := vol w X
  let t := fun x ↦ w x / W₀
  have hp : 0 < W₀ := vp hw ne
  have occ (j) (hj : j ∈ I) : (Y j).Nonempty := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    exact ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  have parts (g : W n → ℝ) : ∑ j ∈ I, ∑ x ∈ Y j, g x = ∑ x ∈ X, g x :=
    sum_fiberwise_of_maps_to (fun x hx ↦ mem_image_of_mem z hx) _
  have one : (∑ j ∈ I, ∑ x ∈ Y j, t x) = 1 := by
    rw [parts]
    simp only [t,← sum_div]
    exact div_self hp.ne'
  have avg (f : ℕ → ℝ) : ∑ j ∈ I, (∑ x ∈ Y j, t x)*f j =
      ∑ x ∈ X, t x * f (z x) := by
    rw [← parts]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [sum_mul]
    exact sum_congr rfl fun x hx ↦ by rw [(mem_filter.mp hx).2]
  have h := certificate_cost q ha hu (live X) I Y (M.stamp B)
    (M.ordered B sub _ (fun _ hx _ hy _ h ↦ frozen h hx hy)) t occ
    (fun _ _ x _ ↦ div_pos (hw x) hp) one
  dsimp only at h
  rw [avg,parts,avg] at h
  have e (x : W n) (hx : x ∈ X) :
      logb 2 (∑ y ∈ Y (z x), t y) = logb 2 (vol w (Y (z x))) - logb 2 W₀ := by
    simp only [t,← sum_div]
    exact logb_div (vp hw (occ _ (mem_image_of_mem z hx))).ne' hp.ne'
  have j : -(∑ x ∈ X, t x * logb 2 (∑ y ∈ Y (z x), t y)) =
      (sumW w X (remH w X) - sumW w X (fun x ↦ remH w (Y (z x)) x))/W₀ := by
    rw [sumW,sumW,← sum_sub_distrib,sum_div,← sum_neg_distrib]
    refine sum_congr rfl fun x hx ↦ ?_
    rw [e x hx]; unfold remH t W₀; ring
  have f : (∑ x ∈ X, Ordered.info (t x) (atom q (live X) x)) =
      ((∑ k ∈ live X, sumW w X (bitH w X k))-sumW w X (remH w X))/W₀ := by
    simp only [sumW]
    rw [sum_comm (s:=live X),← sum_sub_distrib,sum_div]
    refine sum_congr rfl fun x _ ↦ ?_
    have m : logb 2 (atom q (live X) x) = - ∑ k ∈ live X, bitH w X k x := by
      rw [atom,logb_prod _ _ (fun k _ ↦ (q.pos k _).ne'),← sum_neg_distrib]
      exact sum_congr rfl fun k hk ↦ by simp [q,law,hk,bitH]
    rw [Ordered.info,m,← mul_sum]
    unfold t remH
    rw [logb_div (hw x).ne' hp.ne']
    unfold W₀
    ring
  rw [j,f,← mul_div_assoc] at h
  have g (F : W n → Fin n → ℝ) : (∑ x ∈ X, t x * ∑ k ∈ live X, F x k) =
      (∑ k ∈ live X, sumW w X (fun x ↦ F x k))/W₀ := by
    simp only [sumW,t,div_mul_eq_mul_div,← sum_div]
    rw [sum_comm (s:=live X)]
    simp only [mul_sum]
  rw [g (fun x k ↦ literal a q k (M.stamp B (z x) k)),← add_div] at h
  exact (div_le_div_iff_of_pos_right hp).mp h

end Branching.Program.Protection
end
