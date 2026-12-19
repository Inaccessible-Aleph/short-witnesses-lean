import PaperKraft

/-!
# The entropy cost of an ordered label

The index set enumerates the nonempty classes of the support. Probabilities are
summed over the actual inputs, with no assumption that these have the product law.
All logarithms are to base two.
-/

noncomputable section
namespace Branching.Program.Paper.Ordered
open Real Finset
open scoped Classical

variable {K I : Type} {a : ℝ}

def cost (a q : ℝ) := (a*logb 2 q - logb 2 (1-(1-q)^a))/(1-a)
def literal (a : ℝ) (q : Product K) (k : K) (e : Option Bool) :=
  match e with
  | none => (0:ℝ)
  | some b => cost a (q.prob k b)
def info (p w : ℝ) := p*(logb 2 p - logb 2 w)

/-- The subprobability form also covers labels missing from the support. -/
theorem logsum {X : Type} (s : Finset X) (p w : X → ℝ)
    (hp : ∀ x ∈ s, 0 < p x) (hw : ∀ x ∈ s, 0 < w x)
    (h : ∑ x ∈ s, w x ≤ ∑ x ∈ s, p x) : 0 ≤ ∑ x ∈ s, info (p x) (w x) := by
  have h2 := log_pos (by norm_num : (1:ℝ) < 2)
  apply le_trans (b:=(∑ x ∈ s, p x - ∑ x ∈ s, w x)/log 2)
    (div_nonneg (sub_nonneg.mpr h) h2.le)
  rw [← sum_sub_distrib,sum_div]
  refine sum_le_sum fun x hx ↦ ?_
  have u := hp x hx
  have v := hw x hx
  have t := Real.log_le_sub_one_of_pos (div_pos v u)
  rw [Real.log_div v.ne' u.ne'] at t
  have z := mul_le_mul_of_nonneg_left t u.le
  rw [mul_sub,mul_sub,mul_div_cancel₀ _ u.ne'] at z
  unfold info logb
  rw [← sub_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) h2.le

theorem data_processing (q : Product K) (s : Finset K) (Y : Cell K) (p : (K → Bool) → ℝ)
    (ne : Y.Nonempty) (pos : ∀ x ∈ Y, 0 < p x) :
    info (∑ x ∈ Y, p x) (volume q s Y) ≤ ∑ x ∈ Y, info (p x) (atom q s x) := by
  let P := ∑ x ∈ Y, p x
  let V := volume q s Y
  have hp : 0 < P := sum_pos pos ne
  have hv : 0 < V := sum_pos (fun x _ ↦ atom_pos q s x) ne
  let w := fun x ↦ (P/V) * atom q s x
  have m : ∑ x ∈ Y, w x ≤ ∑ x ∈ Y, p x := by
    unfold w
    rw [← mul_sum]
    exact le_of_eq (div_mul_cancel₀ P hv.ne')
  have z := logsum Y p w pos (fun x _ ↦ mul_pos (div_pos hp hv) (atom_pos q s x)) m
  have eq (x : K → Bool) : info (p x) (w x) =
      info (p x) (atom q s x) - p x * (logb 2 P - logb 2 V) := by
    unfold w info
    rw [logb_mul (div_pos hp hv).ne' (atom_pos q s x).ne',logb_div hp.ne' hv.ne']
    ring
  simp_rw [eq] at z
  rw [sum_sub_distrib,← sum_mul] at z
  exact sub_nonneg.mp z

theorem charge_log (q : Product K) (ha : 0 < a) (ha' : a < 1) (s : Finset K)
    (c : Cert K) :
    logb 2 (charge q a s c) = -(1-a) * ∑ k ∈ s, literal a q k (c k) := by
  rw [charge,logb_prod _ _ (fun k _ ↦ (factor_pos q ha ha' k _).ne'),mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  cases c k with
  | none => simp [factor,literal]
  | some b =>
    have p := q.pos k b
    have h : 0 < pin a (q.prob k b) := by
      have r := pins ha ha' (q.pos k false) (q.pos k true) (q.total k)
      cases b
      · exact r.1
      · exact r.2.1
    simp only [factor,literal,weight,cost,logb_div h.ne' (rpow_pos_of_pos p a).ne',
      logb_rpow_eq_mul_logb_of_pos p]
    unfold pin
    have hn : 1-a ≠ 0 := by linarith
    field_simp
    ring

/-- Lemma 5 for an arbitrary real exponent, after removing fixed coordinates.
The last sum ranges over the literal costs of the actual certificate, with zero
contribution from its unspecified coordinates. -/
theorem certificate_cost [LinearOrder I] (q : Product K)
    (ha : 0 < a) (ha' : a < 1) (s : Finset K) (idx : Finset I)
    (Y : I → Cell K) (c : I → Cert K) (ord : OrderedOn s Y c)
    (p : (K → Bool) → ℝ) (ne : ∀ i ∈ idx, (Y i).Nonempty)
    (pos : ∀ i ∈ idx, ∀ x ∈ Y i, 0 < p x)
    (norm : (∑ i ∈ idx, ∑ x ∈ Y i, p x) = 1) :
    let P := fun i ↦ ∑ x ∈ Y i, p x;
    -(∑ i ∈ idx, P i * logb 2 (P i)) ≤
      a/(1-a)*(∑ i ∈ idx, ∑ x ∈ Y i, info (p x) (atom q s x)) +
      ∑ i ∈ idx, P i*(∑ k ∈ s, literal a q k (c i k)) := by
  intro P
  let w := fun i ↦ term q a s (Y i) (c i)
  have vol (i : I) (hi : i ∈ idx) : 0 < volume q s (Y i) :=
    sum_pos (fun x _ ↦ atom_pos q s x) (ne i hi)
  have ch (i : I) : 0 < charge q a s (c i) :=
    prod_pos fun k _ ↦ factor_pos q ha ha' k (c i k)
  have b := logsum idx P w (fun i hi ↦ sum_pos (pos i hi) (ne i hi))
    (fun i hi ↦ mul_pos (rpow_pos_of_pos (vol i hi) a) (ch i))
    ((kraft q ha ha' idx ord).trans (le_of_eq norm.symm))
  have d := sum_le_sum (s:=idx) fun i hi ↦ data_processing q s (Y i) p (ne i hi) (pos i hi)
  let C := fun i ↦ ∑ k ∈ s, literal a q k (c i k)
  have eq : (∑ i ∈ idx, info (P i) (w i)) =
      (1-a)*(∑ i ∈ idx, P i * logb 2 (P i)) +
      a*(∑ i ∈ idx, info (P i) (volume q s (Y i))) +
      (1-a)*(∑ i ∈ idx, P i*C i) := by
    rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun i hi ↦ ?_
    unfold info w term C
    rw [logb_mul (rpow_pos_of_pos (vol i hi) a).ne' (ch i).ne',
      logb_rpow_eq_mul_logb_of_pos (vol i hi),charge_log q ha ha']
    ring
  rw [eq] at b
  have ht : 0 < 1-a := by linarith
  apply (mul_le_mul_iff_right₀ ht).mp
  rw [mul_add,← mul_assoc,mul_div_cancel₀ _ ht.ne']
  change (∑ i ∈ idx, info (P i) (volume q s (Y i))) ≤ _ at d
  unfold C at b
  linarith [mul_le_mul_of_nonneg_left d ha.le]

end Branching.Program.Paper.Ordered
