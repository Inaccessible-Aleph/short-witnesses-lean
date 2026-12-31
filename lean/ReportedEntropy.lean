import ProtectionReports

/-! The entropy derivative in log density when the observer sees noisy reports. -/

noncomputable section
namespace Branching.Program.Protection
open Finset Real ClockEntropy History Clock
open scoped Classical

variable {n p : ℕ} (M : Model n p) (L : ℝ) (m : ℕ)

/-- Average a statistic of the likelihoods starting with unit weights. -/
def avgR (f : Weights n → ℝ) := reports L m M.U.toList (fun _ ↦ 1) f

/-- Report average of one input's contribution to joint entropy. -/
def joint (Y : Domain n) (x : W n) := avgR M L m (fun w ↦ w x * remH w Y x)

/-- Report average of one input's contribution to marginal entropy. -/
def marginalR (k : Fin n) (Y : Domain n) (x : W n) :=
  avgR M L m (fun w ↦ w x * bitH w Y k x)

/-- Conditional entropy at fixed mask and disclosed labels. -/
def raw (D : List (Fin n)) (B : List (Fin p)) :=
  av M.X fun x ↦ joint M L m (M.Y D B x) x

/-- Conditional entropy of one bit at fixed mask and disclosed labels. -/
def unitH (D : List (Fin n)) (B : List (Fin p)) (k : Fin n) :=
  av M.X fun x ↦ marginalR M L m k (M.Y D B x) x

/-- Sum of the marginal entropies over retained bits. -/
def sumH (D : List (Fin n)) (B : List (Fin p)) :=
  ∑ k ∈ D.toFinset, unitH M L m D B k

/-- Joint entropy averaged over label clocks for a fixed mask. -/
def clockH (D : List (Fin n)) (s : ℝ) :=
  E (exp (-s)) (allL p) fun B ↦ raw M L m D B

/-- Sum of marginal entropies averaged over clocks for a fixed mask. -/
def clockSum (D : List (Fin n)) (s : ℝ) :=
  E (exp (-s)) (allL p) fun B ↦ sumH M L m D B

/-- Joint entropy after averaging clocks, reports and masks. -/
def H (s t : ℝ) := E t M.U.toList fun D ↦ clockH M L m D s

/-- Sum of marginal entropies after averaging clocks, reports and masks. -/
def J (s t : ℝ) := E t M.U.toList fun D ↦ clockSum M L m D s

/-- Joint entropy per expected retained coordinate. -/
def F (s t : ℝ) := H M L m s t / M.size t

/-- Total correlation per expected retained coordinate. -/
def G (s t : ℝ) := (J M L m s t - H M L m s t) / M.size t

set_option maxHeartbeats 1200000 in
/-- Hiding one additional bit increases joint entropy by its conditional entropy. -/
theorem chainRule (B : List (Fin p)) (s : List (Fin n)) (i : Fin n) (hi : i ∉ s) :
    raw M L m (i::s) B - raw M L m s B = unitH M L m (i::s) B i := by
  rw [raw,raw,← av_sub,unitH]
  refine av_eq fun x hx ↦ ?_
  unfold joint marginalR avgR
  rw [← re_sub]
  have e (w) (hw : Pos w) :
      w x * remH w (M.Y (i::s) B x) x - w x * remH w (M.Y s B x) x =
      w x * bitH w (M.Y (i::s) B x) i x := by
    have u := vp hw (X:=M.Y s B x) ⟨x,inside _ _ hx⟩
    have v := vp hw (X:=M.Y (i::s) B x) ⟨x,inside _ _ hx⟩
    have e : side (M.Y (i::s) B x) i (x i) = M.Y s B x := (reveal _ _ s i hi x).symm
    unfold bitH prob remH
    rw [e,logb_div u.ne' v.ne']
    ring
  exact le_antisymm (reports_mono _ (fun _ ↦ zero_lt_one) (fun w hw ↦ (e w hw).le))
    (reports_mono _ (fun _ ↦ zero_lt_one) (fun w hw ↦ (e w hw).ge))

private theorem drops_sum (B : List (Fin p)) (s r : List (Fin n)) (nd : (r++s).Nodup) :
    drops (fun t ↦ raw M L m (r++t) B) s =
      ∑ i ∈ s.toFinset, unitH M L m (r++s) B i := by
  induction s generalizing r with
  | nil => simp [drops]
  | cons i s ih =>
    have h := List.nodup_append.mp nd
    have hs := List.nodup_cons.mp h.2.1
    have nr : i ∉ r := fun e ↦ h.2.2 i e i (by simp) rfl
    have a : raw M L m (r++i::s) B = raw M L m (i::(r++s)) B := by
      simp only [raw,Model.Y,cell,List.mem_append,List.mem_cons]
      simp_rw [or_left_comm (a:=_ ∈ r) (b:=_ = i)]
    have b : unitH M L m (r++i::s) B i = unitH M L m (i::(r++s)) B i := by
      simp only [unitH,Model.Y,cell,List.mem_append,List.mem_cons]
      simp_rw [or_left_comm (a:=_ ∈ r) (b:=_ = i)]
    have q := ih (r++[i]) (by simpa using nd)
    simp only [List.append_assoc,List.singleton_append] at q
    rw [drops,q,List.toFinset_cons,sum_insert (by simpa using hs.1),a,b,
        chainRule M L m B (r++s) i (by simp [nr,hs.1])]

set_option maxHeartbeats 1200000 in
/-- The derivative of normalized entropy in log density equals the normalized gap. -/
theorem derivative (u : 0 < M.U.card) (s z : ℝ) :
    HasDerivAt (fun w ↦ F M L m s (exp w)) (G M L m s (exp z)) z := by
  let l := M.U.toList
  have d (B : List (Fin p)) :
      HasDerivAt (fun w ↦ E (exp w) l (fun D ↦ raw M L m D B) / M.size (exp w))
        ((E (exp z) l (fun D ↦ sumH M L m D B) - E (exp z) l (fun D ↦ raw M L m D B)) /
          M.size (exp z)) z := by
    have e : E (exp z) l (fun D ↦ sumH M L m D B) =
        E (exp z) l (drops (fun D ↦ raw M L m D B)) := by
      apply eqE
      intro D hD
      simpa [sumH] using (drops_sum M L m B D [] (by
        simpa using hD.nodup M.U.nodup_toList)).symm
    rw [e]
    exact log_retention _ _ (by exact_mod_cast u : (0:ℝ) < M.U.card) z
  have v := derivE (exp (-s)) (allL p)
    (fun B w ↦ E (exp w) l (fun D ↦ raw M L m D B) / M.size (exp w)) _ d
  unfold F G H J clockSum clockH
  simp only [ratio,minus] at v
  simp_rw [swap (exp (-s)) _ (allL p) l] at v
  exact v
end Branching.Program.Protection
end
