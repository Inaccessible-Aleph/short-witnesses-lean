import PaperCellPrice

noncomputable section
namespace Branching.Program.Paper.ClockProof
open Finset Real Ordered History
open scoped Classical

namespace Model
variable {n p : ℕ} (M : Model n p) {s h r a t : ℝ}

def sumH (D : List (Fin n)) (B : List (Fin p)) := av M.X fun x ↦ marg (M.Y D B x) D

theorem lift_step (D : List (Fin n)) (B : List (Fin p)) (s : ℝ)
    (hr : 0 ≤ r) (hh : 0 ≤ h) (ha : 1/2 ≤ a) (hu : a < 1) :
    M.raw D B - E (exp (-h)) (allL p) (fun I ↦ M.raw D (meet B I)) ≤
      a/(1-a)*(M.sumH D B - M.raw D B) + 2*(h*r)*M.sumH D B +
        expense s r a D.toFinset.card (M.totalDue D B r) := by
  have step := av_le (X:=M.X) fun x hx ↦ M.cell_price D B hx s hr hh ha hu
  let F := fun (V : Cell (Fin n)) (I : List (Fin p)) (y : W n) ↦
    bits (V.filter fun w ↦ M.tag I w = M.tag I y)
  have e : av M.X (fun x ↦ E (exp (-h)) (allL p)
      fun I ↦ av (M.Y D B x) (F (M.Y D B x) I)) =
      E (exp (-h)) (allL p) (fun I ↦ M.raw D (meet B I)) := by
    rw [← eav]
    apply eqE
    intro I _
    refine (tower M.X (M.tag B) D (fun V ↦ F V I)).trans ?_
    exact av_eq fun x hx ↦ congrArg bits (M.merge hx D B I)
  have d : av M.X (fun x ↦ av (M.Y D B x) (fun y ↦ ∑ k ∈ D.toFinset, M.due r B y k)) =
      M.totalDue D B r :=
    tower M.X (M.tag B) D (fun _ y ↦ ∑ k ∈ D.toFinset, M.due r B y k)
  simp only [expense,av_sub,av_add,av_mul,av_const M.ne] at step
  rw [e,d] at step
  exact step

def clockH (D : List (Fin n)) (s : ℝ) := E (exp (-s)) (allL p) (M.raw D)
def clockSum (D : List (Fin n)) (s : ℝ) := E (exp (-s)) (allL p) (M.sumH D)

theorem missed (hs : 0 ≤ s) (D : List (Fin n)) (r : ℝ) :
    E (exp (-s)) (allL p) (fun B ↦ M.totalDue D B r) ≤
      (D.toFinset.card:ℝ)*exp (-(s*r)) := by
  unfold totalDue
  rw [eav]
  apply av_bound M.ne
  intro x _
  rw [liftSum]
  simpa using sum_le_sum (s:=D.toFinset) fun k _ ↦ M.due_bound hs r x k

theorem clock_step (D : List (Fin n)) (nd : D.Nodup) (hs : 0 ≤ s)
    (hr : 0 ≤ r) (hh : 0 ≤ h) (ha : 1/2 ≤ a) (hu : a < 1) :
    M.clockH D s - M.clockH D (s+h) ≤
      a/(1-a)*(M.clockSum D s - M.clockH D s) + 2*(h*r)*M.clockSum D s +
      (3/log 2*exp (-(s*r)/2) + 2*((16/log 2)*(1-a)))*D.length := by
  have b := monoE (exp_pos _).le (surv_le hs) (allL p) fun B _ ↦ M.lift_step D B s hr hh ha hu
  rw [minus,compose _ _ _ (allND p) (M.raw D)] at b
  simp only [expense,plus,minus,times,con] at b
  rw [clockH,clockH,clockSum,neg_add,exp_add]
  apply b.trans
  apply add_le_add le_rfl
  have m := M.missed hs D r
  rw [List.toFinset_card_of_nodup nd] at m ⊢
  have l := Real.log_pos (show (1:ℝ)<2 by norm_num)
  have v := mul_le_mul_of_nonneg_left m (show 0 ≤ 1/log 2*exp (s*r/2) by positivity)
  have id : exp (s*r/2)*exp (-(s*r)) = exp (-(s*r)/2) := by rw [← exp_add]; congr 1; ring
  rw [show 3/log 2 = 3*(1/log 2) by ring]
  linarith [congrArg (fun t ↦ (1/log 2)*D.length*t) id]

end Model
end Branching.Program.Paper.ClockProof
