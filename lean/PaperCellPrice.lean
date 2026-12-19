import PaperSurvival

noncomputable section
namespace Branching.Program.Paper.ClockProof
open Finset Real Ordered History
open scoped Classical

/-! Integrate the new labels on a fixed disclosure class. -/
namespace Model
variable {n p : ℕ} (M : Model n p) {a h r : ℝ}

def bill (a : ℝ) (q : Product (Fin n)) (X : Cell (Fin n)) (h : ℝ) (k : Fin n) :=
  E (exp (-h)) (allL p) fun I ↦ av X fun x ↦ literal a q k (M.stamp I (M.tag I x) k)

theorem bill_eq {X : Cell (Fin n)} (sub : X ⊆ M.X) (a h : ℝ)
    (q : Product (Fin n)) (k : Fin n) :
    M.bill a q X h k =
      M.claim X k false h * cost a (q.prob k false) +
      M.claim X k true h * cost a (q.prob k true) := by
  rw [bill,eav,claim,claim,← av_scale,← av_scale,← av_add]
  apply av_eq
  intro x hx
  have e : E (exp (-h)) (allL p) (fun I ↦ literal a q k (M.stamp I (M.tag I x) k)) =
      E (exp (-h)) (allL p) (fun I ↦ if M.Hit I x k then 1 else 0) *
        cost a (q.prob k (x k)) := by
    rw [← scale]
    apply eqE
    intro I _
    rw [M.stamp_eq (sub hx)]
    split <;> simp [literal]
  rw [e]
  cases x k <;> simp

def loss (s r a : ℝ) (v : ℝ) :=
  (1/log 2)*(2*exp (-(s*r)/2) + exp (s*r/2)*v) + 2*((16/log 2)*(1-a))

theorem loss_pos (s r : ℝ) (ha : a < 1) {v : ℝ} (hv : 0 ≤ v) : 0 ≤ loss s r a v := by
  have := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have := sub_pos.mpr ha
  unfold loss
  positivity

theorem charge_live {X : Cell (Fin n)} (ne : X.Nonempty) (sub : X ⊆ M.X)
    (B : List (Fin p)) (k : Fin n) (hk : k ∈ live X)
    (miss : ∀ x ∈ X, ¬ M.Hit B x k) (s : ℝ) (hr : 0 ≤ r) (hh : 0 ≤ h)
    (ha : 1/2 ≤ a) (hu : a < 1) :
    M.bill a (refLaw X ne) X h k ≤
      2*(h*r)*Hbit X k + loss s r a (av X fun x ↦ M.due r B x k) := by
  rw [M.bill_eq sub]
  simp only [refLaw,hk,ite_true]
  have e : av X (fun x ↦ M.due r B x k) =
      M.unpaid X k false r B + M.unpaid X k true r B := by
    rw [unpaid,unpaid,← av_add]
    exact av_eq fun x _ ↦ by cases x k <;> simp
  rw [e,loss]
  linarith [M.price_symbol (s:=s) ha hu hh hr ne B k miss false,
    M.price_symbol (s:=s) ha hu hh hr ne B k miss true]

theorem averaged_price {X : Cell (Fin n)} (ne : X.Nonempty) (sub : X ⊆ M.X)
    (q : Product (Fin n)) (S : Finset (Fin n))
    (fix : ∀ x ∈ X, ∀ y ∈ X, ∀ k ∉ S, x k = y k) (ha : 0 < a) (hu : a < 1)
    (hh : 0 ≤ h) :
    bits X - E (exp (-h)) (allL p)
      (fun I ↦ av X fun x ↦ bits (X.filter fun y ↦ M.tag I y = M.tag I x)) ≤
      a/(1-a)*((∑ k ∈ S, expectLog X q k) - bits X) + ∑ k ∈ S, M.bill a q X h k := by
  have b (I : List (Fin p)) (_ : I.Sublist (allL p)) :=
    splitPrice X ne q ha hu S (M.tag I) (M.stamp I) (M.ordered I sub S fix)
  have e := monoE (exp_pos (-h)).le (surv_le hh) _ b
  simp only [minus,con,plus,av_sum,liftSum] at e
  exact e

def raw (D : List (Fin n)) (B : List (Fin p)) := av M.X fun x ↦ bits (M.Y D B x)

def totalDue (D : List (Fin n)) (B : List (Fin p)) (r : ℝ) :=
  av M.X fun x ↦ ∑ k ∈ D.toFinset, M.due r B x k

def expense (s r a : ℝ) (m v : ℝ) :=
  (1/log 2)*(2*exp (-(s*r)/2)*m + exp (s*r/2)*v) + 2*((16/log 2)*(1-a))*m

theorem cell_price (D : List (Fin n)) (B : List (Fin p)) {x : W n} (hx : x ∈ M.X)
    (s : ℝ) (hr : 0 ≤ r) (hh : 0 ≤ h) (ha : 1/2 ≤ a) (hu : a < 1) :
    let X := M.Y D B x
    bits X - E (exp (-h)) (allL p)
      (fun I ↦ av X fun y ↦ bits (X.filter fun w ↦ M.tag I w = M.tag I y)) ≤
      a/(1-a)*(marg X D - bits X) + 2*(h*r)*marg X D +
        expense s r a D.toFinset.card (av X fun y ↦ ∑ k ∈ D.toFinset, M.due r B y k) := by
  intro X
  have sub : X ⊆ M.X := fun _ h ↦ (cell_iff.mp h).1
  have ne : X.Nonempty := ⟨x,inside _ _ hx⟩
  have v : live X ⊆ D.toFinset := M.live_sub D B hx
  have step := M.averaged_price ne sub (refLaw X ne) (live X)
    (fun _ hy _ hw _ hk ↦ frozen hk hy hw) (by linarith : 0 < a) hu hh
  rw [price_marg ne v] at step
  let F := fun k ↦ 2*(h*r)*Hbit X k + loss s r a (av X fun y ↦ M.due r B y k)
  have b : ∑ k ∈ live X, M.bill a (refLaw X ne) X h k ≤ ∑ k ∈ D.toFinset, F k := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg v (f:=F) ?_)
    · apply sum_le_sum
      intro k hk
      apply M.charge_live ne sub B k hk _ s hr hh ha hu
      intro y hy
      have e : M.Y D B y = X := same hy
      exact (M.live_spec D B (sub hy) (e.symm ▸ hk : k ∈ live (M.Y D B y))).2
    intro k _ hk
    unfold F
    rw [silent ne hk,mul_zero,zero_add]
    exact loss_pos _ _ hu (av_nonneg _ _ fun y _ ↦ M.due_nonneg _ _ _ _)
  apply step.trans
  apply (add_le_add le_rfl b).trans_eq
  unfold F loss expense marg
  rw [av_sum]
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  ring

end Model
end Branching.Program.Paper.ClockProof
