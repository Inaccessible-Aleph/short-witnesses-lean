import ReportedEntropy
import ProtectionReports

/-! Comparison with ordinary erasure and a support point for reported entropy. -/

noncomputable section
namespace Branching.Program.Protection
open Real Finset ClockEntropy History
open scoped Classical
variable {n p : ℕ} {L : ℝ} {m : ℕ} {w : Weights n} {X : Domain n} {k : Fin n}

/-- Weighted contribution of an input to the entropy of its class. -/
def credit (w : Weights n) (X : Domain n) (x : W n) := w x * remH w X x

/-- The uniform prior in unnormalized form. -/
def plain (n : ℕ) : Weights n := fun _ ↦ 1

/-- The uniform weights are positive. -/
theorem plain_pos (n : ℕ) : Pos (plain n) := fun _ ↦ zero_lt_one

set_option maxHeartbeats 1200000 in
/-- Averaged reports cannot increase an input's information contribution. -/
theorem upper (L : ℝ) (m : ℕ) (l : List (Fin n)) (hw : Pos w) (ne : X.Nonempty) (x : W n) :
    reports L m l w (fun v ↦ credit v X x) ≤ credit w X x := by
  have t := vp hw ne
  have b : 0 < log 2 := log_pos (by norm_num)
  have step (v) (hv : Pos v) :
      credit v X x ≤ remH w X x*v x +
      (1/log 2)*((w x/vol w X)*vol v X-v x) := by
    have s := vp hv ne
    have q := log_le_sub_one_of_pos (div_pos (mul_pos (hw x) s) (mul_pos t (hv x)))
    rw [log_div (mul_pos (hw x) s).ne' (mul_pos t (hv x)).ne',
      log_mul (hw x).ne' s.ne',log_mul t.ne' (hv x).ne'] at q
    have u := (hv x)
    have j := hw x
    unfold credit remH logb
    field_simp at q ⊢
    linarith only [q]
  have e := reports_mono (L:=L) (m:=m) l hw step
  simp only [re_add,re_sub,re_mul,re_w,vol,re_sum] at e
  apply e.trans_eq
  change _+_ * (w x / vol w X * vol w X-_) = _
  rw [div_mul_cancel₀ _ t.ne',sub_self,mul_zero,add_zero,mul_comm]
  rfl

variable {x : W n}

set_option maxHeartbeats 1200000 in
/-- A fixed coordinate changes only the weight in the information contribution. -/
theorem credit_eq (hw : Pos w) (hx : x ∈ X) (k : Fin n)
    (fix : ∀ y ∈ X, y k = x k) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    credit (update w k r s) X x = remH w X x * update w k r s x := by
  let c := if x k then r else s
  have cp : 0 < c := by unfold c; split <;> assumption
  have e : vol (update w k r s) X = c * vol w X := by
    rw [vol,vol,mul_sum]
    exact sum_congr rfl fun y hy ↦ by simp [update,fix y hy,c]
  have q : update w k r s x = c*w x := rfl
  rw [credit,remH,remH,e,q,logb_mul cp.ne' (vp hw ⟨x,hx⟩).ne',
    logb_mul cp.ne' (hw x).ne']
  ring

set_option maxHeartbeats 1200000 in
/-- Restricting the class decreases each surviving input's information. -/
theorem credit_mono (hw : Pos w) {Y : Domain n} (hx : x ∈ Y) (sub : Y ⊆ X) :
    credit w Y x ≤ credit w X x := by
  have a := vp hw ⟨x,hx⟩
  have b : vol w Y ≤ vol w X := sum_le_sum_of_subset_of_nonneg sub fun y _ _ ↦ (hw y).le
  apply mul_le_mul_of_nonneg_left _ (hw x).le
  unfold remH logb
  exact sub_le_sub (div_le_div_of_nonneg_right (log_le_log a b)
    (log_pos (by norm_num)).le) le_rfl

set_option maxHeartbeats 1200000 in
/-- Keeping only a neutral report gives a lower bound by partial disclosure. -/
theorem reveal_lower (hw : Pos w) {Y : Domain n} (hx : x ∈ Y) (sub : Y ⊆ X)
    (fix : ∀ y ∈ Y, y k = x k) (L : ℝ) (m : ℕ) :
    credit w Y x + (1/Z L m)*(credit w X x - credit w Y x) ≤
      scan L m k w (fun v ↦ credit v X x) := by
  have e : credit w Y x = scan L m k w (fun v ↦ remH w Y x * v x) := by
    rw [sc_mul,sc_w,credit,mul_comm]
  have g (r s : ℝ) (hr : 0 < r) (hs : 0 < s) : 0 ≤ credit (update w k r s) X x -
      remH w Y x * update w k r s x := by
    rw [← credit_eq hw hx k fix hr hs]
    exact sub_nonneg.mpr (credit_mono (upd hw k hr hs) hx sub)
  rw [add_comm,← le_sub_iff_add_le]
  conv_rhs => rw [e,← sc_sub]
  rw [scan,one_div,inv_mul_eq_div,mix]
  apply div_le_div_of_nonneg_right _ (Zpos _ _).le
  rw [sum_range_succ']
  apply le_add_of_nonneg_of_le (sum_nonneg fun i _ ↦ add_nonneg
    (g _ _ (rp _) (sp' _ _)) (g _ _ (sp' _ _) (rp _)))
  apply le_add_of_le_of_nonneg _ (g _ _ (sp' _ _) (rp _))
  have j : update w k (R 0) (S L 0) = w := funext fun _ ↦ by simp [update,R,S]
  rw [j,show credit w Y x = remH w Y x * w x by unfold credit; ring]

variable (M : Model n p)

set_option maxHeartbeats 1200000 in
/-- A thinner ordinary mask gives a lower bound on joint entropy with reports. -/
theorem lower_mask (L : ℝ) (m : ℕ) {t : ℝ} (ht : 0 ≤ t) (tu : t ≤ 1)
    {x : W n} (hx : x ∈ M.X) (B : List (Fin p)) (hw : Pos w)
    (l r : List (Fin n)) (nd : (l++r).Nodup) :
    E (t/Z L m) l (fun D ↦ credit w (M.Y (D++r) B x) x) ≤
    reports L m l w (fun v ↦ E t l fun D ↦ credit v (M.Y (D++r) B x) x) := by
  induction l generalizing r w with
  | nil => exact le_rfl
  | cons i l ih =>
    rw [List.cons_append,List.nodup_cons] at nd
    let F := fun v D ↦ credit v (M.Y (D++r) B x) x
    let G := fun v D ↦ credit v (M.Y (D++i::r) B x) x
    have move (D) (v) : credit v (M.Y ((i::D)++r) B x) x = G v D := by
      simp only [G,Model.Y,cell,List.cons_append,List.mem_cons,List.mem_append]
      simp_rw [or_left_comm (a:=_ = i) (b:=_ ∈ D)]
    simp only [ec,move,reports,re_add,re_mul]
    have nd' : (l++i::r).Nodup := by
      have e := List.nodup_append.mp nd.2
      simp only [List.mem_append,not_or] at nd
      rw [List.nodup_append]
      exact ⟨e.1,List.nodup_cons.mpr ⟨nd.1.2,e.2.1⟩,fun a ha b hb eq ↦ by
        subst b
        rcases List.mem_cons.mp hb with h|h
        · exact nd.1.1 (h ▸ ha)
        · exact e.2.2 a ha a h rfl⟩
    have a (v) (hv : Pos v) := add_le_add
      (mul_le_mul_of_nonneg_left (ih hv r nd.2) (sub_nonneg.mpr tu))
      (mul_le_mul_of_nonneg_left (ih hv (i::r) nd') ht)
    refine le_trans ?_ (scan_mono (w:=w) (k:=i) (L:=L) (m:=m)
      (f:=fun v ↦ (1-t)*E (t/Z L m) l (F v)+t*E (t/Z L m) l (G v))
      (fun u v hu hv ↦ a _ (upd hw i hu hv)))
    change (1-t/Z L m)*E (t/Z L m) l (F w) + _ * E (t/Z L m) l (G w) ≤
      scan L m i w (fun v ↦ (1-t)*E (t/Z L m) l (F v)+t*E (t/Z L m) l (G v))
    have sw (f : Weights n → List (Fin n) → ℝ) :
        scan L m i w (fun v ↦ E (t/Z L m) l (f v)) =
          E (t/Z L m) l (fun D ↦ scan L m i w (fun v ↦ f v D)) :=
      re_E L m [i] w (t/Z L m) l f
    rw [sc_add,sc_mul,sc_mul,sw,sw,← times,← times,← plus,← times,← times,← plus]
    apply monoE (div_nonneg ht (Zpos _ _).le)
      ((div_le_one (Zpos _ _)).mpr (tu.trans (zp' _ _)))
    intro D hd
    let X := M.Y (D++i::r) B x
    let Y := M.Y (D++r) B x
    have no : i ∉ D++r := fun h ↦ nd.1 ((hd.append_right r).subset h)
    have xy : x ∈ Y := inside _ _ hx
    have sub : Y ⊆ X := by
      intro y hy
      obtain ⟨h,g,z⟩ := cell_iff.mp hy
      exact cell_iff.mpr ⟨h,g,fun j hj ↦ z j (fun h ↦ hj (by
        simp only [List.mem_append,List.mem_cons] at h ⊢; tauto))⟩
    have fix (y) (hy : y ∈ Y) := (cell_iff.mp hy).2.2 i no
    have e : scan L m i w (fun v ↦ F v D) = F w D := by
      change scan L m i w (fun v ↦ credit v Y x) = credit w Y x
      rw [show credit w Y x = remH w Y x * w x by unfold credit; ring,← sc_w L m w i x,← sc_mul]
      apply le_antisymm <;> apply scan_mono <;> intro u v hu hv <;>
        rw [credit_eq hw xy i fix hu hv]
    rw [e]
    have j : F w D + (1/Z L m)*(G w D-F w D) ≤ scan L m i w (fun v ↦ G v D) :=
      reveal_lower hw xy sub fix L m
    rw [show t / Z L m = t * (1/Z L m) by ring]
    linarith only [mul_le_mul_of_nonneg_left j ht]

/-- Uniform weights recover the logarithm of class size. -/
theorem plain_eq (X : Domain n) (x : W n) : credit (plain n) X x = bits X := by
  simp [credit,remH,plain,vol,bits]

set_option maxHeartbeats 1200000 in
/-- Discarding the reports gives an upper bound by ordinary entropy. -/
theorem toPlain (L : ℝ) (m : ℕ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) (tu : t ≤ 1) :
    F M L m s t ≤ M.F s t := by
  apply div_le_div_of_nonneg_right _ (show 0 ≤ M.size t by unfold Model.size; positivity)
  apply monoE ht.le tu M.U.toList
  intro D _
  apply monoE (exp_pos _).le (surv_le hs) (allL p)
  intro B _
  apply av_le
  intro x hx
  exact (upper L m M.U.toList (plain_pos n) (X:=M.Y D B x) ⟨x,inside _ _ hx⟩ x).trans_eq
    (plain_eq _ _)

set_option maxHeartbeats 1200000 in
/-- Rescaling the retention probability gives a lower bound by ordinary entropy. -/
theorem fromPlain (L : ℝ) (m : ℕ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) (tu : t ≤ 1) :
    (1/Z L m)*M.F s (t/Z L m) ≤ F M L m s t := by
  have zz := Zpos L m
  have e : H M L m s t ≥ M.H s (t/Z L m) := by
    unfold H Model.H clockH Model.clockH
    rw [swap t,swap (t/Z L m)]
    apply monoE (exp_pos _).le (surv_le hs)
    intro B _
    unfold raw Model.raw
    rw [eav,eav]
    apply av_le
    intro x hx
    have v := lower_mask M L m ht.le tu hx B (plain_pos n) M.U.toList []
      (by simpa using M.U.nodup_toList)
    simp only [List.append_nil,plain_eq] at v
    rw [re_E] at v
    exact v
  have q : M.size (t/Z L m) = M.size t / Z L m := by rw [Model.size,Model.size,mul_div_assoc]
  rw [F,Model.F,q]
  apply le_trans _ (div_le_div_of_nonneg_right e
    (show 0 ≤ M.size t by unfold Model.size; positivity))
  rw [div_div_eq_mul_div,← mul_div_assoc]
  apply le_of_eq
  congr 1
  field_simp
open Set Filter
open scoped Topology
private theorem atRight {f : ℝ → ℝ} {a b x v : ℝ} (hx : a ≤ x) (hb : x < b)
    (d : HasDerivAt f v x) (top : IsMaxOn f (Icc a b) x) : v ≤ 0 := by
  apply le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp d).2
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hb)]
    with y hy ty
  have l : x < y := hy
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (top ⟨hx.trans l.le,le_of_lt ty⟩))
    (sub_nonneg.mpr l.le)

variable (L : ℝ) (m : ℕ) {s a b lam y : ℝ}

/-- Some log density attains the prescribed level after exponential weighting. -/
def Supports (s a b lam y : ℝ) : Prop :=
  ∃ x ∈ Icc a b, exp (-y) ≤ exp (-lam*(x-a))*F M L m s (exp x)

set_option maxHeartbeats 1200000 in
/-- At a supporting maximum, the normalized gap is small relative to entropy. -/
theorem support (u : 0 < M.U.card) (hs : 0 ≤ s) (neg : b ≤ 0)
    (room : y < lam*(b-a)) (start : Supports M L m s a b lam y) :
    ∃ x ∈ Icc a b, exp (-y) ≤ exp (-lam*(x-a))*F M L m s (exp x) ∧
      G M L m s (exp x) ≤ lam*F M L m s (exp x) := by
  let f (x : ℝ) := exp (-lam*(x-a))*F M L m s (exp x)
  have der (x : ℝ) : HasDerivAt f
      (exp (-lam*(x-a))*(G M L m s (exp x)-lam*F M L m s (exp x))) x := by
    have h := ((((hasDerivAt_id' x).sub_const a).const_mul (-lam)).exp).mul (derivative M L m u s x)
    convert h using 1
    ring
  obtain ⟨z,hz,g⟩ := start
  obtain ⟨x,hx,t⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_of_mem hz)
    (show ContinuousOn f (Icc a b) from fun i _ ↦ (der i).continuousAt.continuousWithinAt)
  have v : exp (-y) ≤ f x := g.trans (t hz)
  have h : x < b := by
    rcases hx.2.eq_or_lt with e | e
    · subst x
      have l := (M.bounds hs (exp_pos b) (exp_le_one_iff.mpr neg) u).2.1
      have ub := (toPlain M L m hs (exp_pos b) (exp_le_one_iff.mpr neg)).trans l
      have e := v.trans (mul_le_of_le_one_right (exp_pos _).le ub)
      rw [exp_le_exp] at e
      linarith
    exact e
  have e := atRight hx.1 h (der x) t
  exact ⟨x,hx,v,sub_nonpos.mp (nonpos_of_mul_nonpos_right e (exp_pos _))⟩

end Branching.Program.Protection
end
