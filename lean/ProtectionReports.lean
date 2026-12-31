import WeightedDisclosure
import LikelihoodLevels

/-! One independent report per coordinate, expressed by linear operators on weights. -/

noncomputable section
namespace Branching.Program.Protection
open Real Finset ClockEntropy
open scoped Classical
variable {n : ℕ} {L : ℝ} {m : ℕ} {w : Weights n} {k : Fin n}

/-- Reweight each input by the likelihood of its bit value. -/
def update (w : Weights n) (k : Fin n) (r s : ℝ) : Weights n :=
  fun x ↦ (if x k then r else s)*w x

/-- Positive likelihoods preserve positivity of the weights. -/
theorem upd (hw : Pos w) (k : Fin n) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    Pos (update w k r s) := fun x ↦ mul_pos (by split <;> assumption) (hw x)

/-- Normalized sum over the two signs and all levels of one report. -/
def scan (L : ℝ) (m : ℕ) (k : Fin n) (w : Weights n) (f : Weights n → ℝ) :=
  mix L m (fun r s ↦ f (update w k r s)) / Z L m

/-- Successive independent reports on a list of coordinates. -/
def reports (L : ℝ) (m : ℕ) : List (Fin n) → Weights n → (Weights n → ℝ) → ℝ
  | [], w, f => f w
  | k::l, w, f => scan L m k w fun v ↦ reports L m l v f

/-- The report normalizer is strictly positive. -/
theorem Zpos (L : ℝ) (m : ℕ) : 0 < Z L m := lt_of_lt_of_le zero_lt_one (zp' L m)

/-- A pointwise inequality survives averaging a single report. -/
theorem scan_mono {f g : Weights n → ℝ}
    (b : ∀ r s, 0 < r → 0 < s → f (update w k r s) ≤ g (update w k r s)) :
    scan L m k w f ≤ scan L m k w g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ ↦ add_le_add (b _ _ (rp i) (sp' L i))
    (b _ _ (sp' L i) (rp i))) (Zpos _ _).le

set_option maxHeartbeats 900000 in
/-- A pointwise inequality for positive weights survives the whole batch. -/
theorem reports_mono (l : List (Fin n)) (hw : Pos w) {f g : Weights n → ℝ}
    (b : ∀ v, Pos v → f v ≤ g v) : reports L m l w f ≤ reports L m l w g := by
  induction l generalizing w with
  | nil => exact b w hw
  | cons k l ih =>
    rw [reports,reports]
    exact scan_mono fun r s hr hs ↦ ih (upd hw _ hr hs)

variable (L m) (l : List (Fin n)) (w : Weights n) (k : Fin n) (f g : Weights n → ℝ) (c : ℝ)

/-- A single report preserves addition. -/
theorem sc_add : scan L m k w (fun v ↦ f v + g v) =
    scan L m k w f + scan L m k w g := by
  simp only [scan,mix,sum_add_distrib,add_div]
  ring

/-- A single report preserves subtraction. -/
theorem sc_sub : scan L m k w (fun v ↦ f v - g v) =
    scan L m k w f - scan L m k w g := by
  simp only [scan,mix,sum_add_distrib,sum_sub_distrib,add_div,sub_div]
  ring

/-- A single report commutes with multiplication by a constant. -/
theorem sc_mul : scan L m k w (fun v ↦ c*f v) = c*scan L m k w f := by
  simp only [scan,mix,← mul_add,← mul_sum,mul_div_assoc]

/-- Averaging one report restores each input weight. -/
theorem sc_w (x : W n) : scan L m k w (fun v ↦ v x) = w x := by
  rw [scan,div_eq_iff (Zpos _ _).ne',mix,Z,mul_sum]
  exact sum_congr rfl fun j _ ↦ by unfold update; split <;> ring

/-- A batch preserves addition. -/
theorem re_add : reports L m l w (fun v ↦ f v + g v) =
    reports L m l w f + reports L m l w g := by
  induction l generalizing w with
  | nil => rfl
  | cons k l ih => simp only [reports,ih,sc_add]

/-- A batch preserves subtraction. -/
theorem re_sub : reports L m l w (fun v ↦ f v - g v) =
    reports L m l w f - reports L m l w g := by
  induction l generalizing w with
  | nil => rfl
  | cons k l ih => simp only [reports,ih,sc_sub]

/-- A batch commutes with a constant factor on the left. -/
theorem re_mul : reports L m l w (fun v ↦ c*f v) = c*reports L m l w f := by
  induction l generalizing w with
  | nil => rfl
  | cons k l ih => simp only [reports,ih,sc_mul]

/-- A batch commutes with a constant factor on the right. -/
theorem re_scale : reports L m l w (fun v ↦ f v*c) = reports L m l w f*c := by
  simp_rw [mul_comm _ c,re_mul]

/-- A batch commutes with division by a constant. -/
theorem re_div : reports L m l w (fun v ↦ f v/c) = reports L m l w f/c := by
  simp_rw [div_eq_mul_inv,re_scale]

/-- Averaging the batch restores each input weight. -/
theorem re_w (x : W n) : reports L m l w (fun v ↦ v x) = w x := by
  induction l generalizing w with
  | nil => rfl
  | cons k l ih => simp only [reports,ih,sc_w]

set_option maxHeartbeats 900000 in
/-- Interchange a finite sum and the report average. -/
theorem re_sum {ι : Type} (s : Finset ι) (F : Weights n → ι → ℝ) :
    reports L m l w (fun v ↦ ∑ i ∈ s, F v i) =
      ∑ i ∈ s, reports L m l w (fun v ↦ F v i) := by
  induction s using Finset.induction_on with
  | empty =>
    have e := re_mul L m l w (fun _ ↦ 1) 0
    simpa using e
  | @insert i s hi ih => simp only [sum_insert hi,re_add,ih]

set_option maxHeartbeats 900000 in
/-- Interchange independent sampling of a subset and the report average. -/
theorem re_E {ι : Type} (t : ℝ) (s : List ι) (F : Weights n → List ι → ℝ) :
    reports L m l w (fun v ↦ E t s (F v)) =
      E t s (fun b ↦ reports L m l w (fun v ↦ F v b)) := by
  induction s generalizing F with
  | nil => rfl
  | cons i s ih =>
    simp only [ec,re_add,re_mul,ih]

set_option maxHeartbeats 900000 in
/-- One report commutes with all the others. -/
theorem re_scan : reports L m l w (fun v ↦ scan L m k v f) =
    scan L m k w (fun v ↦ reports L m l v f) := by
  have t (r s : ℝ) : reports L m l w (fun v ↦ f (update v k r s)) =
      reports L m l (update w k r s) f := by
    induction l generalizing w with
    | nil => rfl
    | cons j l ih =>
      rw [reports,reports]
      simp only [scan,mix,ih]
      have e (a b : ℝ) : update (update w j a b) k r s = update (update w k r s) j a b :=
        funext fun x ↦ by simp only [update]; ring
      simp_rw [e]
  simp only [scan,mix,re_div,re_sum,re_add,t]

set_option maxHeartbeats 900000 in
/-- Condition on all other reports before estimating one coordinate. -/
theorem one_report {w : Weights n} (hw : Pos w) (hk : k ∈ l)
    {f g : Weights n → ℝ}
    (b : ∀ v, Pos v → scan L m k v f ≤ scan L m k v g) :
    reports L m l w f ≤ reports L m l w g := by
  induction l generalizing w with
  | nil => simp at hk
  | cons i l ih =>
    rw [reports,reports]
    rcases List.mem_cons.mp hk with eq|hl
    · subst i
      rw [← re_scan,← re_scan]
      exact reports_mono l hw b
    exact scan_mono fun r s hr hs ↦ ih (upd hw _ hr hs) hl

end Branching.Program.Protection
end
