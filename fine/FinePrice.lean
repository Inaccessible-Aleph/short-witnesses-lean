import OctaveGrid

/-! A tangent to the entropy cost keeps the full survival exponent. -/
noncomputable section
namespace Disclosure
open Real Finset

private theorem log_atom {q : ℝ} (p : 0 ≤ q) : -q*log q ≤ 1-q := by
  rcases p.eq_or_lt with h|h
  · subst q; simp
  have a := log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [log_inv] at a
  have b := mul_le_mul_of_nonneg_left a h.le
  rw [mul_sub,mul_inv_cancel₀ h.ne'] at b
  linarith

theorem tangent {A : ℝ} (hA : 0 ≤ A) {p u q r c ε : ℝ} (p0 : 0 ≤ p) (pq : p ≤ q) (q1 : q ≤ 1)
    (u0 : 0 ≤ u) (uq : u ≤ q) (r0 : 0 ≤ r)
    (hit : p ≤ r*q + u) (err : |q*c - binary q| ≤ ε) :
    p*c ≤ r*binary q + 1/log 2*(exp (-A)+A*u) + ε := by
  have ep := (abs_nonneg _).trans err
  have l := log_pos (show (1:ℝ) < 2 by norm_num)
  have hn (x : ℝ) (hx : x ≤ 1) (px : 0 ≤ x) : 0 ≤ -x * logb 2 x :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith)
      (div_nonpos_of_nonpos_of_nonneg (log_nonpos px hx) l.le)
  have a : 0 ≤ binary q := by
    unfold binary
    linarith [hn q q1 (p0.trans pq),hn (1-q) (by linarith) (by linarith)]
  rcases (p0.trans pq).eq_or_lt with h|h
  · have v : p = 0 := by linarith
    rw [v,zero_mul]
    positivity
  have L : binary q ≤ (1/log 2)*(q*(1-log q)) := by
    have m := log_atom (sub_nonneg.mpr q1)
    unfold binary logb
    field_simp
    linarith
  have t := log_le_sub_one_of_pos (show 0 < exp (-A)/q by positivity)
  rw [log_div (exp_pos _).ne' h.ne', log_exp] at t
  have t' := (le_div_iff₀ h).mp (show 1-log q-A ≤ exp (-A)/q by linarith)
  have z : u*(q*(1-log q)) ≤ q*(exp (-A)+A*u) := by
    linarith [mul_le_mul_of_nonneg_left t' u0,
      mul_le_mul_of_nonneg_right uq (exp_pos (-A)).le]
  have b : u*binary q ≤ q*(1/log 2*(exp (-A)+A*u)) := by
    apply le_trans (mul_le_mul_of_nonneg_left L u0)
    linarith [mul_le_mul_of_nonneg_left z (show 0 ≤ 1/log 2 by positivity)]
  apply (mul_le_mul_iff_right₀ h).mp
  linarith [mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) err) p0,
    mul_le_mul_of_nonneg_right pq ep,mul_le_mul_of_nonneg_right hit a]

end Disclosure

namespace Branching.Program.Paper.ClockProof
open Finset Real Ordered History
open scoped Classical

namespace Model
variable {n p : ℕ} (M : Model n p) {s h r a t : ℝ}

theorem fine_price_symbol (hs : 0 ≤ s) (ha : 1/2 ≤ a) (hu : a < 1) (hh : 0 ≤ h) (hr : 0 ≤ r)
    {X : Cell (Fin n)} (ne : X.Nonempty) (B : List (Fin p)) (k : Fin n)
    (miss : ∀ x ∈ X, ¬ M.Hit B x k) (b : Bool) :
    M.claim X k b h * cost a (freq X k b) ≤
    h*r*Hbit X k + (1/log 2)*(exp (-(s*r)) +
      (s*r)*M.unpaid X k b r B) + (16/log 2)*(1-a) := by
  let V := fun x ↦ E (exp (-h)) (allL p) (fun I ↦ if M.Hit I x k then 1 else 0)
  have lo (x : W n) : 0 ≤ V x := by
    rw [← con (exp (-h)) (allL p) 0]
    exact monoE (exp_pos _).le (surv_le hh) _ fun _ _ ↦ by split <;> norm_num
  have hi (x : W n) : V x ≤ 1 := by
    rw [← con (exp (-h)) (allL p) 1]
    exact monoE (exp_pos _).le (surv_le hh) _ fun _ _ ↦ by split <;> norm_num
  have e : freq X k b = av X (fun x ↦ if x k = b then 1 else 0) :=
    (av_filter X (fun x ↦ x k = b)).symm
  have pc : 0 ≤ M.claim X k b h :=
    av_nonneg _ _ fun x _ ↦ by split; exact lo x; exact le_rfl
  have pq : M.claim X k b h ≤ freq X k b := by
    rw [e]
    exact av_le fun x _ ↦ by split; exact hi x; exact le_rfl
  have uc : 0 ≤ M.unpaid X k b r B :=
    av_nonneg _ _ fun x _ ↦ by split; exact M.due_nonneg _ _ _ _; exact le_rfl
  have uq : M.unpaid X k b r B ≤ freq X k b := by
    rw [e]
    apply av_le
    intro x _
    simp only [due]
    split_ifs <;> norm_num
  have hit : M.claim X k b h ≤ h*r*freq X k b + M.unpaid X k b r B := by
    rw [e,unpaid,← av_mul,← av_add]
    apply av_le
    intro x hx
    by_cases z : x k = b
    · by_cases d : r < M.degree x k
      · simp only [z,ite_true,due,d,miss x hx,not_false_eq_true,and_self,mul_one]
        exact (hi x).trans (le_add_of_nonneg_left (mul_nonneg hh hr))
      · simp only [z,ite_true,due,d,false_and,ite_false,mul_one,add_zero]
        exact (M.light_prob hh x k).trans (mul_le_mul_of_nonneg_left (le_of_not_gt d) hh)
    simp [z]
  have bnd := Disclosure.tangent (mul_nonneg hs hr) pc pq (freq1 ne k b) uc uq (mul_nonneg hh hr) hit
    (uniform_cost ha hu (freq0 X k b) (freq1 ne k b))
  rw [hbit_eq ne k b]
  exact bnd

def fine_loss (s r a : ℝ) (v : ℝ) :=
  (1/log 2)*(2*exp (-(s*r)) + (s*r)*v) + 2*((16/log 2)*(1-a))

theorem fine_loss_pos (hs : 0 ≤ s) (hr : 0 ≤ r) (ha : a < 1) {v : ℝ} (hv : 0 ≤ v) : 0 ≤ fine_loss s r a v := by
  have := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have := sub_pos.mpr ha
  unfold fine_loss
  positivity

theorem fine_charge_live {X : Cell (Fin n)} (ne : X.Nonempty) (sub : X ⊆ M.X)
    (B : List (Fin p)) (k : Fin n) (hk : k ∈ live X)
    (miss : ∀ x ∈ X, ¬ M.Hit B x k) (hs : 0 ≤ s) (hr : 0 ≤ r) (hh : 0 ≤ h)
    (ha : 1/2 ≤ a) (hu : a < 1) :
    M.bill a (refLaw X ne) X h k ≤
      2*(h*r)*Hbit X k + fine_loss s r a (av X fun x ↦ M.due r B x k) := by
  rw [M.bill_eq sub]
  simp only [refLaw,hk,ite_true]
  have e : av X (fun x ↦ M.due r B x k) =
      M.unpaid X k false r B + M.unpaid X k true r B := by
    rw [unpaid,unpaid,← av_add]
    exact av_eq fun x _ ↦ by cases x k <;> simp
  rw [e,fine_loss]
  linarith [M.fine_price_symbol hs ha hu hh hr ne B k miss false,
    M.fine_price_symbol hs ha hu hh hr ne B k miss true]

def fine_expense (s r a : ℝ) (m v : ℝ) :=
  (1/log 2)*(2*exp (-(s*r))*m + (s*r)*v) + 2*((16/log 2)*(1-a))*m

theorem fine_cell_price (D : List (Fin n)) (B : List (Fin p)) {x : W n} (hx : x ∈ M.X)
    (hs : 0 ≤ s) (hr : 0 ≤ r) (hh : 0 ≤ h) (ha : 1/2 ≤ a) (hu : a < 1) :
    let X := M.Y D B x
    bits X - E (exp (-h)) (allL p)
      (fun I ↦ av X fun y ↦ bits (X.filter fun w ↦ M.tag I w = M.tag I y)) ≤
      a/(1-a)*(marg X D - bits X) + 2*(h*r)*marg X D +
        fine_expense s r a D.toFinset.card (av X fun y ↦ ∑ k ∈ D.toFinset, M.due r B y k) := by
  intro X
  have sub : X ⊆ M.X := fun _ h ↦ (cell_iff.mp h).1
  have ne : X.Nonempty := ⟨x,inside _ _ hx⟩
  have v : live X ⊆ D.toFinset := M.live_sub D B hx
  have fine_step := M.averaged_price ne sub (refLaw X ne) (live X)
    (fun _ hy _ hw _ hk ↦ frozen hk hy hw) (by linarith : 0 < a) hu hh
  rw [price_marg ne v] at fine_step
  let F := fun k ↦ 2*(h*r)*Hbit X k + fine_loss s r a (av X fun y ↦ M.due r B y k)
  have b : ∑ k ∈ live X, M.bill a (refLaw X ne) X h k ≤ ∑ k ∈ D.toFinset, F k := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg v (f:=F) ?_)
    · apply sum_le_sum
      intro k hk
      apply M.fine_charge_live ne sub B k hk _ hs hr hh ha hu
      intro y hy
      have e : M.Y D B y = X := same hy
      exact (M.live_spec D B (sub hy) (e.symm ▸ hk : k ∈ live (M.Y D B y))).2
    intro k _ hk
    unfold F
    rw [silent ne hk,mul_zero,zero_add]
    exact fine_loss_pos hs hr hu (av_nonneg _ _ fun y _ ↦ M.due_nonneg _ _ _ _)
  apply fine_step.trans
  apply (add_le_add le_rfl b).trans_eq
  unfold F fine_loss fine_expense marg
  rw [av_sum]
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  ring

theorem fine_lift_step (D : List (Fin n)) (B : List (Fin p)) (hs : 0 ≤ s)
    (hr : 0 ≤ r) (hh : 0 ≤ h) (ha : 1/2 ≤ a) (hu : a < 1) :
    M.raw D B - E (exp (-h)) (allL p) (fun I ↦ M.raw D (meet B I)) ≤
      a/(1-a)*(M.sumH D B - M.raw D B) + 2*(h*r)*M.sumH D B +
        fine_expense s r a D.toFinset.card (M.totalDue D B r) := by
  have fine_step := av_le (X:=M.X) fun x hx ↦ M.fine_cell_price D B hx hs hr hh ha hu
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
  simp only [fine_expense,av_sub,av_add,av_mul,av_const M.ne] at fine_step
  rw [e,d] at fine_step
  exact fine_step

theorem fine_clock_step (D : List (Fin n)) (nd : D.Nodup) (hs : 0 ≤ s)
    (hr : 0 ≤ r) (hh : 0 ≤ h) (ha : 1/2 ≤ a) (hu : a < 1) :
    M.clockH D s - M.clockH D (s+h) ≤
      a/(1-a)*(M.clockSum D s - M.clockH D s) + 2*(h*r)*M.clockSum D s +
      ((1/log 2)*((2+s*r)*exp (-(s*r))) + 2*((16/log 2)*(1-a)))*D.length := by
  have b := monoE (exp_pos _).le (surv_le hs) (allL p) fun B _ ↦ M.fine_lift_step D B hs hr hh ha hu
  rw [minus,compose _ _ _ (allND p) (M.raw D)] at b
  simp only [fine_expense,plus,minus,times,con] at b
  rw [clockH,clockH,clockSum,neg_add,exp_add]
  apply b.trans
  apply add_le_add le_rfl
  have m := M.missed hs D r
  rw [List.toFinset_card_of_nodup nd] at m ⊢
  have l := Real.log_pos (show (1:ℝ)<2 by norm_num)
  have v := mul_le_mul_of_nonneg_left m (show 0 ≤ 1/log 2*(s*r) by positivity)
  linarith

theorem fine_step (hs : 0 ≤ s) (hr : 0 ≤ r) (hh : 0 ≤ h) (ha : 1/2 ≤ a)
    (hu : a < 1) (ht : 0 < t) (tu : t ≤ 1) (u : 0 < M.U.card) :
    (1-2*(h*r))*M.F s t - (1/log 2)*((2+s*r)*exp (-(s*r))) -
      (2*(h*r)+a/(1-a))*M.G s t - 2*((16/log 2)*(1-a)) ≤ M.F (s+h) t := by
  have z := monoE ht.le tu M.U.toList fun D hd ↦
    M.fine_clock_step D (hd.nodup M.U.nodup_toList) hs hr hh ha hu
  simp only [minus,plus,times,lengthE,length_toList] at z
  change M.H s t - M.H (s+h) t ≤ a/(1-a)*(M.L s t - M.H s t) +
    2*(h*r)*M.L s t + ((1/log 2)*((2+s*r)*exp (-(s*r))) + 2*((16/log 2)*(1-a)))*M.size t at z
  have hz : 0 < M.size t := by unfold size; positivity
  unfold F G
  apply (mul_le_mul_iff_left₀ hz).mp
  rw [sub_mul,sub_mul,sub_mul,mul_assoc,mul_assoc (2*(h*r)+a/(1-a)),div_mul_cancel₀ _ hz.ne',
      div_mul_cancel₀ _ hz.ne',div_mul_cancel₀ _ hz.ne']
  linarith

end Model
end Branching.Program.Paper.ClockProof
