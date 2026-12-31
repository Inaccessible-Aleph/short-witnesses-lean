import WeightedDisclosure
import LiteralSurplus

/-! Averaging the two literal prices within a weighted observation class. -/

noncomputable section
namespace Branching.Program.Protection
open Real Finset ClockEntropy Ordered History
open scoped Classical
variable {n p : ℕ} {w : Weights n} {X : Domain n} {k : Fin n} {s r h a : ℝ}

/-- Pointwise surplus of the observed bit value. -/
def bx (z : ℝ) (w : Weights n) (X : Domain n) (k : Fin n) (x : W n) :=
  bump z (-log (prob w X k (x k)))

/-- Weighted marginal entropy of a coordinate. -/
def margW (w : Weights n) (X : Domain n) (k : Fin n) := sumW w X (bitH w X k)

/-- Total weighted surplus at a coordinate. -/
def over (z : ℝ) (w : Weights n) (X : Domain n) (k : Fin n) := sumW w X (bx z w X k)

set_option maxHeartbeats 1300000 in
/-- Integrate a function of a bit by splitting along its signs. -/
theorem bySigns (w : Weights n) (X : Domain n) (k : Fin n) (f : Bool → ℝ) (b : Bool) :
    sumW w X (fun x ↦ f (x k)) =
    vol w (side X k b)*f b + vol w (side X k (!b))*f (!b) := by
  have e (j) : sumW w (side X k j) (fun x ↦ f (x k)) = vol w (side X k j)*f j := by
    rw [sumW,vol,sum_mul]
    exact sum_congr rfl fun x hx ↦ by rw [(mem_filter.mp hx).2]
  rw [partition,e,e]
  cases b <;> simp [add_comm]

set_option maxHeartbeats 1300000 in
/-- Marginal entropy equals binary entropy times the mass of the class. -/
theorem bit_eq (hw : Pos w) (ne : X.Nonempty) (k : Fin n) (b : Bool) :
    vol w X*binary (prob w X k b) = margW w X k := by
  unfold margW bitH
  rw [bySigns w X k (fun j ↦ -logb 2 (prob w X k j)) b,binary,
    show 1-prob w X k b = prob w X k (!b) by linarith [prob_sides hw ne k b]]
  simp only [prob]
  have t := vp hw ne
  field_simp
  ring

variable (M : Model n p)

/-- Probability that new disclosures visit the coordinate in the given input. -/
def seen (h : ℝ) (k : Fin n) (x : W n) :=
  E (exp (-h)) (allL p) fun I ↦ if M.Hit I x k then (1:ℝ) else 0

set_option maxHeartbeats 1300000 in
/-- Bound the weighted charge for one value of a live coordinate. -/
theorem oneSign (hw : Pos w) (ne : X.Nonempty) (hk : k ∈ live X)
    (B : List (Fin p)) (miss : ∀ x ∈ X, ¬ M.Hit B x k)
    (hr : 0 ≤ r) (hh : 0 ≤ h) (ha : 1/2 ≤ a) (hu : a < 1) (b : Bool) (A : ℝ) :
    sumW w (side X k b) (seen M h k)*cost a (prob w X k b) ≤
      h*r*((1+2*(1-a))*margW w X k +
        2/log 2*(vol w (side X k (!b))*bump (1-a) (-log (prob w X k (!b))))) +
      1/log 2*(exp (-A)*vol w X+(A+2)*sumW w (side X k b) (fun x ↦ M.due r B x k)) := by
  let Y := side X k b
  let U := fun x ↦ M.due r B x k
  let V := seen M h k
  have t := vp hw ne
  have lo (x) : 0 ≤ V x := by
    rw [← con (exp (-h)) (allL p) 0]
    exact monoE (exp_pos _).le (surv_le hh) _ fun _ _ ↦ by split <;> norm_num
  have hi (x) : V x ≤ 1 := by
    rw [← con (exp (-h)) (allL p) 1]
    exact monoE (exp_pos _).le (surv_le hh) _ fun _ _ ↦ by split <;> norm_num
  have un : 0 ≤ sumW w Y U := sum_nonneg fun x _ ↦ mul_nonneg (hw x).le (M.due_nonneg _ _ _ _)
  have vn : 0 ≤ sumW w Y V := sum_nonneg fun x _ ↦ mul_nonneg (hw x).le (lo x)
  have uq : sumW w Y U ≤ vol w Y := sum_le_sum fun x _ ↦
    mul_le_of_le_one_right (hw x).le (by unfold U Model.due; split <;> norm_num)
  have hit : sumW w Y V ≤ h*r * vol w Y + sumW w Y U := by
    rw [vol,mul_sum,sumW,sumW,← sum_add_distrib]
    refine sum_le_sum fun x hx ↦ ?_
    rw [mul_comm (h*r),← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hw x).le
    by_cases d : r < M.degree x k
    · simp only [U,Model.due,d,miss x (mem_filter.mp hx).1,not_false_eq_true,and_self,ite_true]
      exact (hi x).trans (le_add_of_nonneg_left (by positivity))
    simp only [U,Model.due,d,false_and,ite_false,add_zero]
    exact (M.light_prob hh x k).trans (mul_le_mul_of_nonneg_left (le_of_not_gt d) hh)
  have qp : 0 < prob w X k b := div_pos (sp hw hk b) t
  have qu : prob w X k b < 1 := by
    linarith [prob_sides hw ne k b,show 0 < prob w X k (!b) from div_pos (sp hw hk _) t]
  have g := charge qp qu ha hu (div_nonneg vn t.le) (mul_nonneg hh hr) (div_nonneg un t.le)
    (div_le_div_of_nonneg_right uq t.le) (by
      rw [prob,← mul_div_assoc,← add_div]
      exact div_le_div_of_nonneg_right hit t.le) A
  rw [show 1-prob w X k b = prob w X k (!b) by linarith [prob_sides hw ne k b]] at g
  rw [← bit_eq hw ne k b]
  have e := mul_le_mul_of_nonneg_left g t.le
  unfold U V Y prob at e
  unfold prob
  field_simp at e
  first | exact e | (field_simp; linarith only [e])

set_option maxHeartbeats 1300000 in
/-- Combine the charges of the two values of a live coordinate. -/
theorem cost_live (hw : Pos w) (ne : X.Nonempty) (sub : X ⊆ M.X) (hk : k ∈ live X)
    (B : List (Fin p)) (miss : ∀ x ∈ X, ¬ M.Hit B x k)
    (hr : 0 ≤ r) (hh : 0 ≤ h) (ha : 1/2 ≤ a) (hu : a < 1) (A : ℝ) :
    E (exp (-h)) (allL p) (fun I ↦ sumW w X
        (fun x ↦ literal a (law hw ne) k (M.stamp I (M.tag I x) k))) ≤
      2*(h*r)*(1+2*(1-a))*margW w X k + (h*r*(2/log 2))*over (1-a) w X k +
      1/log 2*(2*exp (-A)*vol w X+(A+2)*sumW w X (fun x ↦ M.due r B x k)) := by
  have e (b : Bool) : E (exp (-h)) (allL p) (fun I ↦ sumW w (side X k b)
        (fun x ↦ literal a (law hw ne) k (M.stamp I (M.tag I x) k))) =
      sumW w (side X k b) (seen M h k)*cost a (prob w X k b) := by
    simp only [sumW,liftSum,times,sum_mul]
    refine sum_congr rfl fun x hx ↦ ?_
    rw [mul_assoc,seen,← scale]
    congr 1
    apply eqE
    intro I _
    rw [M.stamp_eq (sub (mem_filter.mp hx).1)]
    split <;> simp [literal,law,hk,(mem_filter.mp hx).2]
  simp_rw [partition w X k (fun x ↦ literal a (law hw ne) k _)]
  rw [plus,e,e,partition w X k (fun x ↦ M.due r B x k)]
  unfold over bx
  rw [bySigns w X k (fun b ↦ bump (1-a) (-log (prob w X k b))) false]
  have u := oneSign M hw ne hk B miss hr hh ha hu true A
  have v := oneSign M hw ne hk B miss hr hh ha hu false A
  simp only [Bool.not_true,Bool.not_false] at u v ⊢
  linarith only [u,v]

set_option maxHeartbeats 1300000 in
/-- A fixed bit contributes neither marginal entropy nor surplus. -/
theorem dead (hw : Pos w) (ne : X.Nonempty) (hk : k ∉ live X) (z : ℝ) :
    margW w X k = 0 ∧ over z w X k = 0 := by
  have e (x) (hx : x ∈ X) : prob w X k (x k) = 1 := by
    rw [prob,side,filter_true_of_mem (fun y hy ↦ frozen hk hy hx),div_self (vp hw ne).ne']
  constructor
  · exact sum_eq_zero fun x hx ↦ by simp [bitH,e x hx]
  · exact sum_eq_zero fun x hx ↦ by simp [bx,e x hx,bump]

/-- Refinement of an observation class by one more tuple of labels. -/
def out (X : Domain n) (I : List (Fin p)) (x : W n) :=
  X.filter fun y ↦ M.tag I y = M.tag I x

set_option maxHeartbeats 1300000 in
/-- Bound the expected entropy loss in a class for arbitrary positive input weights. -/
theorem weightedPrice (hw : Pos w) (D : List (Fin n)) (B : List (Fin p))
    {x : W n} (hx : x ∈ M.X) (hr : 0 ≤ r) (hh : 0 ≤ h) (ha : 1/2 ≤ a)
    (hu : a < 1) {A : ℝ} (hA : 0 ≤ A) :
    let Y := M.Y D B x
    sumW w Y (remH w Y) - E (exp (-h)) (allL p)
        (fun I ↦ sumW w Y (fun y ↦ remH w (out M Y I y) y)) ≤
      a/(1-a)*((∑ k ∈ D.toFinset, margW w Y k) - sumW w Y (remH w Y)) +
      ∑ k ∈ D.toFinset, (2*(h*r)*(1+2*(1-a))*margW w Y k +
        h*r*(2/log 2)*over (1-a) w Y k +
        1/log 2*(2*exp (-A)*vol w Y+(A+2)*sumW w Y (fun y ↦ M.due r B y k))) := by
  intro Y
  have sub : Y ⊆ M.X := fun _ h ↦ (cell_iff.mp h).1
  have ne : Y.Nonempty := ⟨x,inside _ _ hx⟩
  have v : live Y ⊆ D.toFinset := M.live_sub D B hx
  have z := monoE (exp_pos _).le (surv_le hh) (allL p) fun I _ ↦
    split hw ne M sub I (by linarith : 0 < a) hu
  rw [minus,con,plus,con,liftSum] at z
  have e : (∑ k ∈ live Y, sumW w Y (bitH w Y k)) = ∑ k ∈ D.toFinset, margW w Y k :=
    sum_subset v fun _ _ hk ↦ (dead hw ne hk 0).1
  rw [e] at z
  apply z.trans
  apply add_le_add le_rfl
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg v ?_)
  · apply sum_le_sum
    intro k hk
    apply cost_live M hw ne sub hk B _ hr hh ha hu
    intro y hy
    have eq : M.Y D B y = Y := same hy
    exact (M.live_spec D B (sub hy) (eq.symm ▸ hk : k ∈ live (M.Y D B y))).2
  intro k _ hk
  rw [(dead hw ne hk (1-a)).1,(dead hw ne hk (1-a)).2,mul_zero,mul_zero,add_zero,zero_add]
  have du : 0 ≤ sumW w Y (fun y ↦ M.due r B y k) :=
    sum_nonneg fun y _ ↦ mul_nonneg (hw y).le (M.due_nonneg _ _ _ _)
  have := vp hw ne
  have := log_pos (show (1:ℝ)<2 by norm_num)
  positivity
end Branching.Program.Protection
end
