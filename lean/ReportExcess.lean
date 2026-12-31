import ReportedEntropy
import ProtectionReports
import WeightedLiterals

/-! From the surplus of one symbol to the reported entropy increment. -/

noncomputable section
namespace Branching.Program.Protection
open Real Finset ClockEntropy
open scoped Classical
variable {n p : ℕ} {w : Weights n} {X : Domain n} {k : Fin n} {s r h a d z L : ℝ}

/-- Likelihood multiplier for the chosen bit value. -/
def timesBit (b : Bool) (r s : ℝ) := if b then r else s

/-- An update scales the mass of each side by its own likelihood. -/
theorem upd_side (w : Weights n) (X : Domain n) (k : Fin n) (b : Bool) (r s : ℝ) :
    vol (update w k r s) (side X k b) = timesBit b r s*vol w (side X k b) := by
  rw [vol,vol,mul_sum]
  exact sum_congr rfl fun x hx ↦ by simp only [timesBit,update,(mem_filter.mp hx).2]

/-- Exchanging the signs leaves the sum over reports invariant. -/
theorem mix_flip (L : ℝ) (m : ℕ) (f : ℝ → ℝ → ℝ) (b : Bool) :
    mix L m (fun r s ↦ f (timesBit b r s) (timesBit (!b) r s)) = mix L m f := by
  cases b <;> simp [mix,timesBit,add_comm]

/-- Report summation preserves addition. -/
theorem mix_add (L : ℝ) (m : ℕ) (f g : ℝ → ℝ → ℝ) :
    mix L m (fun r s ↦ f r s + g r s) = mix L m f + mix L m g := by
  simp only [mix,sum_add_distrib]; ring

/-- Evaluate a two-mass functional in both orders and add. -/
def both (w : Weights n) (X : Domain n) (k : Fin n) (f : ℝ → ℝ → ℝ) :=
  f (vol w (side X k true)) (vol w (side X k false)) +
  f (vol w (side X k false)) (vol w (side X k true))

set_option maxHeartbeats 1450000 in
/-- Apply the report mixture to each orientation of the two masses. -/
theorem side_mix (w : Weights n) (X : Domain n) (k : Fin n) (f : ℝ → ℝ → ℝ)
    (L : ℝ) (m : ℕ) :
    mix L m (fun r s ↦ both (update w k r s) X k f) =
    both w X k (fun x y ↦ mix L m (fun r s ↦ f (r*x) (s*y))) := by
  simp only [both,upd_side,mix_add]
  apply congrArg (_ + ·)
  exact mix_flip L m (fun r s ↦ f (r*vol w (side X k false)) (s*vol w (side X k true))) false

set_option maxHeartbeats 1450000 in
/-- The sum of information terms is weighted marginal entropy in natural units. -/
theorem both_info (w : Weights n) (X : Domain n) (k : Fin n) :
    margW w X k * log 2 = both w X k info := by
  have t : 0 < log 2 := log_pos (by norm_num)
  unfold margW bitH
  rw [bySigns w X k (fun b ↦ -logb 2 (prob w X k b)) true]
  simp only [both,info,loss,prob,logb,Bool.not_true,
    show vol w (side X k false)+vol w (side X k true) = vol w X from vol_sides w X k false,
    show vol w (side X k true)+vol w (side X k false) = vol w X from vol_sides w X k true]
  field_simp

set_option maxHeartbeats 1450000 in
/-- The sum of both excess terms is the total marginal surplus. -/
theorem both_extra (w : Weights n) (X : Domain n) (k : Fin n) (z : ℝ) :
    over z w X k = both w X k (extra z) := by
  unfold over bx
  rw [bySigns w X k (fun b ↦ bump z (-log (prob w X k b))) true]
  simp only [both,extra,loss,prob,Bool.not_true,
    show vol w (side X k false)+vol w (side X k true) = vol w X from vol_sides w X k false,
    show vol w (side X k true)+vol w (side X k false) = vol w X from vol_sides w X k true]

set_option maxHeartbeats 1450000 in
/-- Bound a live bit's surplus after averaging its own report. -/
theorem scan_limit (c : Ladder d L z) (m : ℕ) (hw : Pos w) (hk : k ∈ live X) :
    scan L m k w (fun v ↦ over z v X k) ≤
    16*d*log 2 * scan L m k w (fun v ↦ margW v X k) + 8*S L m*vol w X := by
  have h : scan L m k w (fun v ↦ margW v X k)*log 2 =
      scan L m k w (fun v ↦ both v X k info) := by
    simp only [← both_info,scan,mix,← add_mul,← sum_mul,div_mul_eq_mul_div]
  rw [mul_assoc (16*d),mul_comm (log 2),h]
  simp only [both_extra,scan,side_mix]
  have g := mul_le_mul_of_nonneg_left (zp' L m)
    (show 0 ≤ 8*S L m*vol w X from mul_nonneg (by have := sp' L m; positivity)
      (sum_nonneg fun x _ ↦ (hw x).le))
  rw [← mul_div_assoc,div_le_iff₀ (Zpos L m),add_mul,div_mul_cancel₀ _ (Zpos _ _).ne']
  unfold both
  have e : vol w (side X k true)+vol w (side X k false) = vol w X := vol_sides w X k true
  linarith only [g,congrArg (fun x ↦ S L m*x) e,c.excess (sp hw hk true) (sp hw hk false) m,
    c.excess (sp hw hk false) (sp hw hk true) m]

/-- Averaging all reports restores the original mass of each class. -/
theorem reports_vol (L : ℝ) (m : ℕ) (l : List (Fin n)) (w : Weights n) (X : Domain n) :
    reports L m l w (fun v ↦ vol v X) = vol w X := by simp only [vol,re_sum,re_w]

set_option maxHeartbeats 1450000 in
/-- One coordinate's averaged surplus is paid by entropy and terminal mass. -/
theorem limit (c : Ladder d L z) (m : ℕ) (l : List (Fin n)) (hw : Pos w) (ne : X.Nonempty)
    (hk : k ∈ l) :
    reports L m l w (fun v ↦ over z v X k) ≤
    16*d*log 2 * reports L m l w (fun v ↦ margW v X k) + 8*S L m*vol w X := by
  rw [← reports_vol L m l w X,← re_mul,← re_mul,← re_add]
  apply one_report L m l k hw hk
  intro v hv
  rw [sc_add,sc_mul,sc_mul]
  have e : scan L m k v (fun u ↦ vol u X) = vol v X := reports_vol L m [k] v X
  rw [e]
  by_cases a : k ∈ live X
  · exact scan_limit c m hv a
  have eq (f : Weights n → ℝ) (e : ∀ u, Pos u → f u = 0) :
      scan L m k v f = 0 := by
    unfold scan mix
    simp only [e _ (upd hv k (rp _) (sp' _ _)),e _ (upd hv k (sp' _ _) (rp _))]
    simp
  rw [eq _ (fun u hu ↦ (dead hu ne a z).2),eq _ (fun u hu ↦ (dead hu ne a z).1),mul_zero,zero_add]
  have := sp' L m
  have := vp hv ne
  positivity

end Branching.Program.Protection
end

noncomputable section
namespace Branching.Program.Protection
open Finset Real ClockEntropy History
open scoped Classical

variable {n p : ℕ} (M : Model n p) {L z d h r s t : ℝ} (m : ℕ)

/-- The relative price of a step of length h at threshold r. -/
def factor (h r d z : ℝ) := 2*(h*r)*(1+2*z+16*d)

/-- Residual charge for a class with b bits and heavy mass u. -/
def expense (A h r L : ℝ) (m : ℕ) (b u : ℝ) :=
  (1/log 2)*((16*(h*r)*S L m+2*exp (-A))*b + (A+2)*u)

set_option maxHeartbeats 2300000 in
/-- Bound disclosure cost in a class after averaging the report batch. -/
theorem cell_charge (c : Ladder d L z) (D : List (Fin n)) (sub : D.Sublist M.U.toList)
    (B : List (Fin p)) {x : W n} (hx : x ∈ M.X) (hr : 0 ≤ r) (hh : 0 ≤ h)
    {A : ℝ} (hA : 0 ≤ A) :
    let Y := M.Y D B x
    av Y (joint M L m Y) - E (exp (-h)) (allL p)
        (fun I ↦ av Y (fun y ↦ joint M L m (out M Y I y) y)) ≤
      (1-z)/z*((∑ k ∈ D.toFinset, av Y (marginalR M L m k Y)) - av Y (joint M L m Y)) +
      factor h r d z*(∑ k ∈ D.toFinset, av Y (marginalR M L m k Y)) +
      expense A h r L m D.toFinset.card (av Y fun y ↦ ∑ k ∈ D.toFinset, M.due r B y k) := by
  intro Y
  have ne : Y.Nonempty := ⟨x,inside _ _ hx⟩
  have yp : 0 < (Y.card:ℝ) := by exact_mod_cast ne.card_pos
  let w₀ : Weights n := fun _ ↦ 1
  have hw : Pos w₀ := fun _ ↦ zero_lt_one
  have e := reports_mono (L:=L) (m:=m) M.U.toList hw (fun v hv ↦
    weightedPrice M hv D B hx hr hh (show 1/2 ≤ 1-z by linarith [c.zl,c.small])
      (by linarith [c.zp]) hA)
  simp only [sub_sub_cancel,re_sub,re_E,re_mul,re_add,re_sum,reports_vol] at e
  have l := log_pos (show (1:ℝ)<2 by norm_num)
  have a (k) (hk : k ∈ D.toFinset) := mul_le_mul_of_nonneg_left
    (limit c m M.U.toList hw ne (sub.subset (List.mem_toFinset.mp hk)))
    (show 0 ≤ h*r*(2/log 2) by positivity)
  have u := sum_le_sum (s:=D.toFinset) a
  have v : vol w₀ Y = Y.card := by simp [vol,w₀]
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at u e
  rw [v] at u
  unfold Y at v
  rw [v] at e
  have zz := c.zp
  simp only [margW,sumW,re_sum,re_scale,re_w,w₀,one_mul] at e u
  unfold av factor expense joint marginalR avgR
  rw [sum_comm (s:=Y) (t:=D.toFinset)]
  simp only [ratio,← sum_div]
  field_simp
  field_simp at e u
  unfold Y at u ⊢
  linarith only [e,mul_le_mul_of_nonneg_left u zz.le]

set_option maxHeartbeats 2300000 in
/-- Sum the class bounds over the current observations. -/
theorem lift_charge (c : Ladder d L z) (D : List (Fin n)) (sub : D.Sublist M.U.toList)
    (B : List (Fin p)) (hr : 0 ≤ r) (hh : 0 ≤ h) {A : ℝ} (hA : 0 ≤ A) :
    raw M L m D B - E (exp (-h)) (allL p) (fun I ↦ raw M L m D (meet B I)) ≤
      (1-z)/z*(sumH M L m D B - raw M L m D B) + factor h r d z*sumH M L m D B +
      expense A h r L m D.toFinset.card (M.totalDue D B r) := by
  have a := av_le (X:=M.X) fun x hx ↦ cell_charge M m c D sub B hx hr hh hA
  let f := fun (V : Domain n) (I : List (Fin p)) (y : W n) ↦ joint M L m (out M V I y) y
  have e : av M.X (fun x ↦ E (exp (-h)) (allL p)
      fun I ↦ av (M.Y D B x) (f (M.Y D B x) I)) =
      E (exp (-h)) (allL p) (fun I ↦ raw M L m D (meet B I)) := by
    rw [← eav]
    apply eqE
    intro I _
    refine (tower M.X (M.tag B) D (fun V ↦ f V I)).trans ?_
    exact av_eq fun x hx ↦ congrArg (fun V ↦ joint M L m V x) (M.merge hx D B I)
  have b : av M.X (fun x ↦ av (M.Y D B x) (joint M L m (M.Y D B x))) = raw M L m D B :=
    tower M.X (M.tag B) D (joint M L m)
  have g (k) : av M.X (fun x ↦ av (M.Y D B x) (marginalR M L m k (M.Y D B x))) =
      unitH M L m D B k := tower M.X (M.tag B) D (marginalR M L m k)
  have v : av M.X (fun x ↦ av (M.Y D B x) (fun y ↦ ∑ k ∈ D.toFinset, M.due r B y k)) =
      M.totalDue D B r :=
    tower M.X (M.tag B) D (fun _ y ↦ ∑ k ∈ D.toFinset, M.due r B y k)
  simp only [expense,av_sub,av_add,av_mul,av_const M.ne] at a
  rw [e,b,v,av_sum] at a
  simp_rw [g] at a
  exact a

/-- Absolute remainder per retained coordinate after averaging clock histories. -/
def tail (A h r L : ℝ) (m : ℕ) :=
  (1/log 2)*(16*(h*r)*S L m+(A+4)*exp (-A))

set_option maxHeartbeats 2300000 in
/-- At fixed mask, the clock average controls the mass of unhit heavy bits. -/
theorem clock_step (c : Ladder d L z) (D : List (Fin n)) (sub : D.Sublist M.U.toList)
    (hs : 0 ≤ s) (hr : 0 ≤ r) (hh : 0 ≤ h) :
    clockH M L m D s - clockH M L m D (s+h) ≤
      (1-z)/z*(clockSum M L m D s - clockH M L m D s) +
      factor h r d z * clockSum M L m D s + tail (s*r) h r L m*D.length := by
  have b := monoE (exp_pos _).le (surv_le hs) (allL p) fun B _ ↦
    lift_charge M m c D sub B hr hh (mul_nonneg hs hr)
  rw [minus,compose _ _ _ (allND p) (raw M L m D)] at b
  simp only [expense,plus,minus,times,con] at b
  rw [clockH,clockH,clockSum,neg_add,exp_add]
  apply b.trans
  apply add_le_add le_rfl
  have a := M.missed hs D r
  rw [List.toFinset_card_of_nodup (sub.nodup M.U.nodup_toList)] at a ⊢
  have l := Real.log_pos (show (1:ℝ)<2 by norm_num)
  unfold tail
  linarith only [mul_le_mul_of_nonneg_left a (show 0 ≤ 1/log 2*(s*r+2) by positivity)]

set_option maxHeartbeats 2300000 in
/-- Propagate normalized entropy for one step with the same reports. -/
theorem step (c : Ladder d L z) (hs : 0 ≤ s) (hr : 0 ≤ r) (hh : 0 ≤ h)
    (ht : 0 < t) (tu : t ≤ 1) (u : 0 < M.U.card) :
    (1-factor h r d z)*F M L m s t - (factor h r d z+(1-z)/z)*G M L m s t -
      tail (s*r) h r L m ≤ F M L m (s+h) t := by
  have b := monoE ht.le tu M.U.toList fun D hd ↦ clock_step M m c D hd hs hr hh
  simp only [minus,plus,times,lengthE,length_toList] at b
  change H M L m s t - H M L m (s+h) t ≤
    (1-z)/z*(J M L m s t - H M L m s t) + factor h r d z * J M L m s t +
    tail (s*r) h r L m*M.size t at b
  have hz : 0 < M.size t := by unfold Model.size; positivity
  unfold F G
  apply (mul_le_mul_iff_left₀ hz).mp
  rw [sub_mul,sub_mul,mul_assoc,mul_assoc (factor h r d z+(1-z)/z),
    div_mul_cancel₀ _ hz.ne',div_mul_cancel₀ _ hz.ne',div_mul_cancel₀ _ hz.ne']
  linarith only [b]

end Branching.Program.Protection
end
