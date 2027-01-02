import EndpointComplexity

/-!
# Information needed to certify a splice

After the three translations an observer can see two address strings in full.
Two such observers may certify a color with a shared name. Soundness requires
all cross combinations within a name to respect the deadline. The estimate
charges only information about the string missing from an observation.
-/

noncomputable section
namespace Branching.Program.SuperlinearTime
open Finset Real TraceBias ThreeReturns ThreeReturns.Walk Family.Canonical
open Witness Witness.Graph ClockEntropy ThreeReturns.Mixture
open scoped Classical
variable {N p t T D : ℕ} {Q : Type} {G : Graph (Fin N) Q}
  {B L : Finset (Bits (Fin N))} {b : Bool} {S j : ℝ}

namespace Rectangles
variable {U : Type} [Fintype U]

section
/-- The observer of a pair of strings also knows the translated input. -/
abbrev View (N t : ℕ) := Bits (Fin N) × Option (Fin (2*t) → Fin (N/5)) ×
  Option (Fin (2*(2*t)) → Fin (N/5)) × Option (Fin (2*(4*t)) → Fin (N/5))

/-- Translate the input by the combined parity of all three strings. -/
def center (x : Bits (Fin N)) (d : Directions N t) :=
  shift (threePools N) x d.1 d.2.1 d.2.2

/-- The translated point and the three strings determine the input. -/
theorem center_twice (x : Bits (Fin N)) (d : Directions N t) : center (center x d) d = x := by
  let w := threePools N
  change shift w (shift w x d.1 d.2.1 d.2.2) d.1 d.2.1 d.2.2 = x
  unfold shift
  rw [move_comm (w 2) (w 1),move_comm (w 2) (w 0),move_twice,
    move_comm (w 0) (w 1),move_twice,move_twice]

/-- Remove the indicated string, retaining the other two in full. -/
def missing (i : Fin 3) (x : Bits (Fin N)) (d : Directions N t) : View N t :=
  ![(center x d,none,some d.2.1,some d.2.2),
    (center x d,some d.1,none,some d.2.2),
    (center x d,some d.1,some d.2.1,none)] i

/-- A matrix at each of the three observations specifies a joint score. -/
def contract (F : Fin 3 → View N t → U × U → ℝ) (x : Bits (Fin N)) (d : Directions N t) :=
  network (F 0 (missing 0 x d)) (F 1 (missing 1 x d)) (F 2 (missing 2 x d))

end

section

/-- The signed estimate remains valid when each observer sees the translated
point and both of its strings, including the order of all addresses. -/
theorem signed_contraction (hn : 5 ≤ N) (ht : 0 < t) (tn : 4*t ≤ N/5) (v : Bool)
    (F : Fin 3 → View N t → U × U → ℝ) (hf : ∀ i z, energy (F i z) ≤ 1) :
    (avg fun x ↦ avg fun d ↦ contract F x d *
      (if quartic N x = v then 1 else -1)) ≤ 2 * scaleLoss (N/5) t := by
  let w := threePools N
  have tr : (avg fun x ↦ avg fun d ↦ contract F x d *
      (if quartic N x = v then 1 else -1)) =
      (avg fun x ↦ avg fun d : Directions N t ↦
        network (F 0 (x,none,some d.2.1,some d.2.2)) (F 1 (x,some d.1,none,some d.2.2))
          (F 2 (x,some d.1,some d.2.1,none)) *
            (if quartic N (center x d) = v then 1 else -1)) := by
    conv_lhs => rw [avg_swap]
    conv_rhs => rw [avg_swap]
    refine avg_congr fun d ↦ ?_
    let f := fun a ↦ contract F a d * (if quartic N a = v then 1 else -1)
    refine Eq.trans (Family.Pools.avg_ext (g:=f) fun _ ↦ rfl)
      ((shift_permutation w d.1 d.2.1 d.2.2 f).trans ?_)
    refine Family.Pools.avg_ext fun x ↦ ?_
    change contract F (center x d) d * (if quartic N (center x d) = v then 1 else -1) = _
    simp [contract,missing,center_twice]
  rw [tr]
  simp_rw [avg_pair]
  have np : 0 < N/5 := by omega
  have : Nonempty (Fin (N/5)) := ⟨⟨0,np⟩⟩
  let r := scaleLoss (N/5) t ^ 2
  have hp : 0 < scaleLoss (N/5) t := exp_pos _
  have z := scaled_moment (k:=1) np ht (by decide) (by decide)
  rw [one_mul,pow_one] at z
  have a₀ := (coincidence (w 0) ht np).trans z
  have a₁ := (coincidence (w 1) (show 0 < 2*t by omega) np).trans
    (scaled_moment np ht (by decide) (by decide))
  have a₂ := scaled_moment (k:=4) np ht (by decide) (by decide)
  rw [show 4 = 2*2 by rfl,pow_mul _ 2 2] at a₂
  have low := Mixture.tensor_bound
    (fun x a c ↦ F 1 (x,some a,none,some c))
    (fun x a b ↦ F 2 (x,some a,some b,none))
    (fun x a b c ↦ if quartic N (shift w x a b c) = v then 1 else -1)
    (fun a d ↦ direction (w 0) a = direction (w 0) d)
    (fun b e ↦ direction (w 1) b = direction (w 1) e)
    (C:=Fin (2*(4*t)) → Fin (N/5)) (m:=r)
    (fun _ _ _ ↦ hf 1 _) (fun _ _ _ ↦ hf 2 _) (by intros; split <;> norm_num)
    (_root_.sq_nonneg _) a₁
    (fun a d b e p q ↦ (different_lengths hn (by omega) tn (by omega) (by omega)
      v a d b e p q).trans a₂)
    (fun x b c ↦ F 0 (x,none,some b,some c)) (fun _ _ _ ↦ hf 0 _) a₀
  unfold r at low
  unfold center
  nlinarith

end

section

/-- Each color may draw a separate name given the input and all three strings.
Only the three conditional marginals will be used. -/
structure Names (B : Finset (Bits (Fin N))) (t : ℕ) (U : Type) [Fintype U] where
  prob : Fin 3 → Bits (Fin N) → Directions N t → U → ℝ
  nonneg : ∀ i x, x ∈ B → ∀ d r, 0 ≤ prob i x d r
  norm : ∀ i x, x ∈ B → ∀ d, ∑ r, prob i x d r = 1

/-- Left index of the pair of remaining colors. -/
def leftIndex (i : Fin 3) : Fin 3 := ![1,0,0] i

/-- Right index of the pair of remaining colors. -/
def rightIndex (i : Fin 3) : Fin 3 := ![2,2,1] i

variable (E : Trial B (Directions N t)) (R : Names B t U)

/-- Joint law of the strings and one name. -/
def joint (i : Fin 3) : Trial B (Directions N t × U) where
  q x a := E.q x a.1 * R.prob i x a.1 a.2
  nonneg _ hx _ := mul_nonneg (E.nonneg _ hx _) (R.nonneg i _ hx _ _)
  norm x hx := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum,R.norm i x hx,mul_one,E.norm x hx]

/-- The observation to be predicted from a pair of strings. -/
def marked (j : Fin 3) (x : Bits (Fin N)) (a : Directions N t × U) :=
  (missing j x a.1,a.2)

/-- An observer can see a name if the observation and name have positive joint mass. -/
def sees (i j : Fin 3) (x : Bits (Fin N)) (d : Directions N t) (r : U) :=
  ∃ y ∈ B, ∃ e, 0 < E.q y e ∧ 0 < R.prob i y e r ∧ missing j y e = missing j x d

/-- Each color draws a rectangle by combining two projections with the same name.
Membership in all three unions of rectangles must imply timely acceptance. -/
def sound (G : Graph (Fin N) Q) (T : ℕ) :=
  ∀ x d, (∀ i, ∃ r, sees E R i (leftIndex i) x d r ∧ sees E R i (rightIndex i) x d r) →
    G.Short T x

end

section
variable (E : Trial B (Directions N t)) (R : Names B t U)

/-- Square root of the posterior of name i when string j is hidden. -/
def coeff (i j : Fin 3) := (joint E R i).amplitude (marked j)

/-- A positive posterior has a representative with the same observation. -/
theorem projected (i j : Fin 3) (x : Bits (Fin N)) (d : Directions N t) (r : U)
    (p : 0 < coeff E R i j (missing j x d) r) : sees E R i j x d r := by
  obtain ⟨y,hy,⟨e,s⟩,a,b⟩ := (joint E R i).amplitude_origin (marked j) p
  change (missing j y e,s) = (missing j x d,r) at b
  obtain ⟨eq,rfl⟩ := Prod.mk.inj b
  change 0 < E.q y e * R.prob i y e s at a
  exact ⟨y,hy,e,pos_of_mul_pos_left a (R.nonneg _ _ hy e _),
    pos_of_mul_pos_right a (E.nonneg y hy e),eq⟩

/-- Positive atoms have positive posterior under every observation. -/
theorem represented (i j : Fin 3) {x : Bits (Fin N)} (hx : x ∈ B)
    {d : Directions N t} (hd : 0 < E.q x d) {r : U} (hr : 0 < R.prob i x d r) :
    0 < coeff E R i j (missing j x d) r :=
  (joint E R i).amplitude_used (marked j) (d:=(d,r)) hx (mul_pos hd hr)

/-- An observer predicts the two visible names separately. -/
def factor (j : Fin 3) (z : View N t) (a : U × U) :=
  coeff E R (leftIndex j) j z a.1 * coeff E R (rightIndex j) j z a.2

/-- The outer product of two subnormalized amplitudes is admissible. -/
theorem factor_unit (j : Fin 3) (z : View N t) : energy (factor E R j z) ≤ 1 := by
  have h : energy (factor E R j z) = energy (coeff E R (leftIndex j) j z) *
      energy (coeff E R (rightIndex j) j z) := by
    simp only [energy,factor,Fintype.sum_prod_type,mul_pow,Finset.sum_mul,Finset.mul_sum]
    rw [sum_comm]
  rw [h]
  refine (mul_le_mul ((joint E R _).amplitude_unit _ _) ((joint E R _).amplitude_unit _ _)
    (sum_nonneg fun _ _ ↦ _root_.sq_nonneg _) zero_le_one).trans ?_
  norm_num

end

section
variable (E : Trial B (Directions N t)) (R : Names B t U)

/-- The two observers missing different strings contribute to the same name. -/
def product (i : Fin 3) (x : Bits (Fin N)) (d : Directions N t) (r : U) :=
  coeff E R i (leftIndex i) (missing (leftIndex i) x d) r *
    coeff E R i (rightIndex i) (missing (rightIndex i) x d) r

/-- Each color has its own Hellinger affinity. -/
def mass (x : Bits (Fin N)) (d : Directions N t) :=
  ∏ i, ∑ r, product E R i x d r

/-- Factorization of the contraction for independent predictions at each observer. -/
theorem expand (x : Bits (Fin N)) (d : Directions N t) :
    mass E R x d = contract (factor E R) x d := by
  rw [contract,network_sum,Fintype.sum_prod_type,mass,Fin.prod_univ_three,
    sum_mul,sum_mul]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [Fintype.sum_prod_type,mul_assoc,sum_mul,mul_sum]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [← mul_assoc,mul_sum]
  refine sum_congr rfl fun r _ ↦ ?_
  simp [side,product,factor,leftIndex,rightIndex]
  ring

/-- All terms are nonnegative, including at observations of probability zero. -/
theorem product_nn (i : Fin 3) (x : Bits (Fin N)) (d : Directions N t) (r : U) :
    0 ≤ product E R i x d r :=
  mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)

/-- The contracted mass is a valid acceptance weight. -/
theorem mass_unit (x : Bits (Fin N)) (d : Directions N t) :
    0 ≤ mass E R x d ∧ mass E R x d ≤ 1 := by
  refine ⟨prod_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ product_nn E R _ _ _ _,?_⟩
  rw [expand]
  exact network_le (factor_unit E R _ _) (factor_unit E R _ _) (factor_unit E R _ _)

/-- The support condition is used only for triples with positive joint score. -/
theorem accept (ok : sound E R G T) (x : Bits (Fin N)) (d : Directions N t)
    (p : 0 < mass E R x d) : G.Short T x := by
  apply ok x d
  intro i
  have pos : 0 < ∑ r, product E R i x d r := by
    have n := sum_nonneg (s:=univ) fun r _ ↦ product_nn E R i x d r
    exact n.lt_of_ne (fun h ↦ p.ne' (prod_eq_zero (mem_univ i) h.symm))
  obtain ⟨r,hr⟩ : ∃ r, 0 < product E R i x d r := by
    by_contra! no
    exact pos.not_ge (sum_nonpos fun r _ ↦ no r)
  exact ⟨r,projected E R i _ x d r (pos_of_mul_pos_left hr (sqrt_nonneg _)),
    projected E R i _ x d r (pos_of_mul_pos_right hr (sqrt_nonneg _))⟩

end

section
variable (E : Trial B (Directions N t)) (R : Names B t U)

/-- Divergence between a name law with all strings and the posterior with one hidden. -/
def gain (i j : Fin 3) (x : Bits (Fin N)) (d : Directions N t) :=
  ∑ r, R.prob i x d r * (log (R.prob i x d r) -
    log ((joint E R i).posterior (marked j) (missing j x d,r)))

/-- Conditional mutual information of name i and string j given the observation.
The observation together with string j recovers the input and all strings. -/
def internal (i j : Fin 3) := av B fun x ↦ ∑ d, E.q x d * gain E R i j x d

/-- Only information about another color is charged. -/
def charge := (∑ i, (internal E R i (leftIndex i) + internal E R i (rightIndex i))) / 2

/-- The two conditional divergences pay for the Hellinger affinity. -/
theorem affinity_price (i : Fin 3) {x : Bits (Fin N)} (hx : x ∈ B)
    {d : Directions N t} (hd : 0 < E.q x d) :
    0 < ∑ r, product E R i x d r ∧
      -(gain E R i (leftIndex i) x d + gain E R i (rightIndex i) x d) / 2 ≤
        log (∑ r, product E R i x d r) := by
  have h := Trial.gibbs (R.prob i x d) (product E R i x d)
    (R.nonneg i x hx d) (R.norm i x hx d) (product_nn E R i x d)
    (fun r hr ↦ mul_pos (represented E R i _ hx hd hr) (represented E R i _ hx hd hr))
  refine ⟨h.1,le_trans (le_of_eq ?_) h.2⟩
  rw [gain,gain,← sum_add_distrib,← sum_neg_distrib,Finset.sum_div]
  refine sum_congr rfl fun r _ ↦ ?_
  rcases (R.nonneg i x hx d r).eq_or_lt with eq|p
  · simp [← eq]
  rw [product,log_mul (represented E R i _ hx hd p).ne' (represented E R i _ hx hd p).ne']
  simp only [coeff,Trial.amplitude,log_sqrt (((joint E R _).posterior_ok _).1 _)]
  ring

end

section
variable (E : Trial B (Directions N t)) (R : Names B t U)

/-- Sum the conditional log-affinity inequalities over the true distribution. -/
theorem entropy_bound :
    -charge E R ≤ av B (fun x ↦ ∑ d, E.q x d * log (mass E R x d)) := by
  let a (i : Fin 3) (x : Bits (Fin N)) (d : Directions N t) :=
    E.q x d * gain E R i (leftIndex i) x d + E.q x d * gain E R i (rightIndex i) x d
  have e : charge E R = av B (fun x ↦ ∑ d, (∑ i, a i x d)/2) := by
    unfold charge internal
    simp only [← av_add,← av_sum,← sum_add_distrib]
    unfold av
    rw [div_right_comm,Finset.sum_div]
    congr 1
    refine sum_congr rfl fun x _ ↦ ?_
    rw [sum_comm,Finset.sum_div]
  rw [e]
  unfold av
  rw [← neg_div,← sum_neg_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum fun x hx ↦ ?_) (by positivity)
  rw [← sum_neg_distrib]
  refine sum_le_sum fun d _ ↦ ?_
  rcases (E.nonneg x hx d).eq_or_lt with eq|hd
  · simp [a,← eq]
  rw [mass,log_prod fun i _ ↦ (affinity_price E R i hx hd).1.ne',
    mul_sum,Finset.sum_div,← sum_neg_distrib]
  exact sum_le_sum fun i _ ↦ by
    have hi := mul_le_mul_of_nonneg_left (affinity_price E R i hx hd).2 hd.le
    unfold a
    linarith only [hi]

end

section
variable (E : Trial B (Directions N t)) (R : Names B t U)

/-- Sampling nonuniform strings incurs exactly the divergence of the sampling law. -/
theorem lower [Nonempty (Directions N t)] (ne : B.Nonempty) :
    B.card * exp (-(E.divergence + charge E R)) ≤ ∑ x ∈ B, avg (mass E R x) := by
  let g (x : Bits (Fin N)) :=
    ∑ d, E.q x d * (log (mass E R x d) - log (E.q x d))
  let a := -(E.divergence + charge E R) + log (Fintype.card (Directions N t))
  have eq : a ≤ av B g := by
    unfold g a Trial.divergence
    simp only [mul_sub,sum_sub_distrib]
    rw [av_sub]
    linarith only [entropy_bound E R]
  have cost (x) (hx : x ∈ B) : (g x-a+1)*exp a ≤ ∑ d, mass E R x d := by
    obtain ⟨p,l⟩ := Trial.gibbs (E.q x) (mass E R x) (E.nonneg x hx) (E.norm x hx)
      (fun d ↦ (mass_unit E R x d).1)
      (fun _ hd ↦ prod_pos fun i _ ↦ (affinity_price E R i hx hd).1)
    have h := mul_le_mul_of_nonneg_right (add_one_le_exp (g x-a)) (exp_pos a).le
    rw [← exp_add,sub_add_cancel] at h
    exact h.trans ((exp_le_exp.mpr l).trans_eq (exp_log p))
  have cp : 0 < (B.card:ℝ) := by exact_mod_cast ne.card_pos
  have eq' := (le_div_iff₀ cp).mp eq
  have l : B.card * exp a ≤ ∑ x ∈ B, ∑ d, mass E R x d := by
    refine le_trans ?_ (sum_le_sum cost)
    rw [← sum_mul,sum_add_distrib,sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by linarith only [eq']) (exp_pos _).le
  simp_rw [avg_eq]
  rw [← Finset.sum_div,le_div_iff₀ (by positivity),mul_assoc,← exp_log
    (show (0:ℝ) < Fintype.card (Directions N t) by positivity),← exp_add]
  exact l

end

section
variable (E : Trial B (Directions N t)) (R : Names B t U)

/-- Every sound system of rectangles has a nontrivial internal information cost,
even when names and strings can be sampled with arbitrary dependence on the input. -/
theorem internal_bound (hn : 5 ≤ N) (ht : 0 < t) (tn : 4*t ≤ N/5) (ne : B.Nonempty)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D))
    (ok : sound E R G T) :
    min (D * log 2) (t * (log (((N/5:ℕ):ℝ)/t) - 190)) ≤
      deficit N B.card * log 2 + (E.divergence + charge E R) + log 4 := by
  have : Nonempty (Fin (N/5)) := ⟨⟨0,by omega⟩⟩
  have pos : (0:ℝ) < B.card := by exact_mod_cast ne.card_pos
  have a := (div_le_div_of_nonneg_right (lower E R ne)
    (show (0:ℝ) ≤ Fintype.card (Bits (Fin N)) by positivity)).trans
    (mean_signed B (mass E R) (mass_unit E R) (fun x ↦ quartic N x = b)
      (fun x ↦ G.Short T x ∧ quartic N x ≠ b)
      (fun x d p bad ↦ ⟨accept E R ok x d p,bad⟩))
  have s := signed_contraction hn ht tn b (factor E R) (factor_unit E R)
  simp_rw [expand E R] at a
  apply choice_cost
  refine le_trans ?_ (add_le_add (s.trans_eq ?_)
    (mul_le_mul_of_nonneg_left (deadline_error _ err) (by norm_num)))
  · rw [deficit_nat,neg_add,neg_sub,exp_add,exp_sub,exp_log pos,exp_log (by positivity)]
    rw [div_mul_eq_mul_div]
    convert! a using 1
    congr!
  · rw [scaleLoss,neg_mul]

end

section
variable (E : Trial B (Directions N t)) (R : Names B t U)

/-- At the operating scale the required information grows with the logarithm
of the error budget relative to the length of the shortest string. -/
theorem internal_rate (hn : 5 ≤ N) (hd : D ≤ N) (ht : 0 < t)
    (hj : 8 ≤ j) (js : (t:ℝ) * exp j ≤ 2*D) (ne : B.Nonempty)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D))
    (ok : sound E R G T) :
    t * (j-200) ≤ deficit N B.card * log 2 + E.divergence + charge E R := by
  obtain ⟨tn,bd⟩ := joint_scale hn hd ht hj js
  have paid := internal_bound E R hn ht tn ne err ok
  have mass : exp (-min (D*log 2) (t * (log (((N/5:ℕ):ℝ)/t) - 190))) ≤
      exp (log 3 + -(t:ℝ)*(j-195)) := by
    rw [exp_add,exp_log (by norm_num)]
    unfold scaleLoss at bd
    rcases le_total ((D:ℝ)*log 2) (t * (log (((N/5:ℕ):ℝ)/t) - 190)) with le|le
    · rw [min_eq_left le]
      linarith [exp_pos (-(t:ℝ)*(log (((N/5:ℕ):ℝ)/t) - 190))]
    · rw [min_eq_right le,← neg_mul]
      linarith [exp_pos (-((D:ℝ)*log 2)),exp_pos (-(t:ℝ)*(log (((N/5:ℕ):ℝ)/t) - 190))]
  linarith only [exp_le_exp.mp mass,paid,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4),show (1:ℝ) ≤ t by exact_mod_cast ht]

end

section

/-- Equal observations leave only one pool in doubt, even when the hidden
address strings came from different inputs. -/
theorem same_exterior {i : Fin 3} {x y : Bits (Fin N)} {d e : Directions N t}
    (same : missing i y e = missing i x d) (k : Fin N)
    (off : ∀ r, threePools N i r ≠ k) : y k = x k := by
  let w := threePools N
  have z : center y e = center x d := by
    fin_cases i <;> simp [missing] at same <;> exact same.1
  have b : y = shift w (center x d) e.1 e.2.1 e.2.2 := by
    rw [← z]
    exact (center_twice y e).symm
  have a : x = shift w (center x d) d.1 d.2.1 d.2.2 := (center_twice x d).symm
  refine (congrFun b k).trans (Eq.trans ?_ (congrFun a k).symm)
  unfold shift
  have untouched {j : Fin 3} {m : ℕ} (a : Fin m → Fin (N/5)) (b : Bits (Fin N))
      (free : ∀ r, w j r ≠ k) : move (w j) a b k = b k :=
    unchanged_off_pool (w j) b a k free
  fin_cases i <;> simp [missing] at same
  · rw [move_comm (w 1) (w 0) e.2.1,move_comm (w 1) (w 0) d.2.1,
      untouched (j:=0) _ _ off,untouched (j:=0) _ _ off,same.2.1,same.2.2]
  · rw [untouched (j:=1) _ _ off,untouched (j:=1) _ _ off,same.2.1,same.2.2]
  · rw [move_comm (w 0) (w 2) e.1,move_comm (w 1) (w 2) e.2.1,
      move_comm (w 0) (w 2) d.1,move_comm (w 1) (w 2) d.2.1,
      untouched (j:=2) _ _ off,untouched (j:=2) _ _ off,same.2.1,same.2.2]

end

section
variable (E : Trial B (Directions N t)) (R : Names B t U)

/-- A box certifies a slot when every pair of projections sharing a name
can reach the next vertex within that slot's capacity. -/
def covers (G : Graph (Fin N) Q) (c : ℕ → Fin 3) : Q → List ℕ → List Q → Prop
  | q, [], ts => ts = [] ∧ q = G.sink
  | q, a::l, v::ts =>
    (∀ x d r, sees E R (c l.length) (leftIndex (c l.length)) x d r →
      sees E R (c l.length) (rightIndex (c l.length)) x d r →
      ∃ w, G.Piece a q v w ∧ Fits x w) ∧ covers G c v l ts
  | _, _::_, [] => False

/-- The names may certify different words at different points of a rectangle. -/
theorem covers.walk {c : ℕ → Fin 3} {q : Q} {l : List ℕ} {ts : List Q}
    (h : covers E R G c q l ts) (x : Bits (Fin N)) (d : Directions N t)
    (obs : ∀ i, ∃ r, sees E R i (leftIndex i) x d r ∧ sees E R i (rightIndex i) x d r) :
    ∃ w, G.Walk q w G.sink ∧ Fits x w ∧ w.length ≤ l.sum := by
  induction l generalizing q ts with
  | nil =>
    rw [covers] at h
    rw [h.2]
    exact ⟨[],.empty _,by simp [Fits],by simp⟩
  | cons a l ih =>
    cases ts with
    | nil => simp [covers] at h
    | cons v ts =>
      rw [covers] at h
      obtain ⟨r,left,right⟩ := obs (c l.length)
      obtain ⟨u,⟨walk,le⟩,fit⟩ := h.1 x d r left right
      obtain ⟨w,path,ok,cap⟩ := ih h.2
      exact ⟨u++w,walk.join path,fits_append.mpr ⟨fit,ok⟩,
        by rw [List.length_append,List.sum_cons];exact Nat.add_le_add le cap⟩

/-- A cover by legal rectangles for each color keeps the same deadline. -/
theorem sound_of_cover {c : ℕ → Fin 3} {l : List ℕ} {ts : List Q}
    (h : covers E R G c G.source l ts) (len : l.sum = T) : sound E R G T := by
  subst T
  exact covers.walk E R h

end

section
variable (E : Trial B (Directions N t)) (R : Names B t U)

/-- A name may encode an ordinary label of the endpoint class, for example
the list of the chosen words of a color. Only supported atoms matter. -/
def determines (c : ℕ → Fin 3) (v : W N → ℕ → Word (Fin N)) (p : ℕ) :=
  ∀ i < p, ∀ x ∈ B, ∀ y ∈ B, ∀ d e r, 0 < E.q x d → 0 < E.q y e →
    0 < R.prob (c i) x d r → 0 < R.prob (c i) y e r → v x i = v y i

/-- Usual mixed labels give legal rectangles for every choice of the laws. -/
theorem exchanged {q : Q} {l : List ℕ} {ts : List Q} {v : W N → ℕ → Word (Fin N)}
    (c : ℕ → Fin 3) (sub : B ⊆ L) (ex : G.exchanges L v (threePools N) q l ts)
    (det : determines E R c v l.length) : covers E R G c q l ts := by
  induction l generalizing q ts with
  | nil =>
    rw [exchanges] at ex
    rwa [covers]
  | cons a l ih =>
    cases ts with
    | nil => simp [exchanges] at ex
    | cons z ts =>
      rw [exchanges] at ex
      rw [covers]
      refine ⟨?_,ih ex.2 (fun i hi ↦ det i (by simp; omega))⟩
      rintro x d r ⟨u,hu,k,pk,rk,hk⟩ ⟨y,hy,e,pe,re,he⟩
      have diff : ∀ i, leftIndex i ≠ rightIndex i := by decide
      exact ex.1 x u y _ _ (diff _) (sub hu) (sub hy) (same_exterior hk)
        (same_exterior he) (det l.length (by simp) u hu y hy k e r pk pe rk re)

end

section

/-- Uniform independent strings, with every site available. -/
def uniformLaw (B : Finset (W N)) (t : ℕ) (hn : 5 ≤ N) : Trial B (Directions N t) :=
  have : Nonempty (Fin (N/5)) := ⟨⟨0,by omega⟩⟩
  Trial.restrict (fun _ ↦ univ) (r:=Fintype.card (Directions N t))
    Fintype.card_pos (by simp)

/-- Using all strings gives zero sampling loss. -/
theorem sampling (ne : B.Nonempty) (hn : 5 ≤ N) :
    (uniformLaw B t hn).divergence ≤ 0 := by
  have : Nonempty (Fin (N/5)) := ⟨⟨0,by omega⟩⟩
  exact le_trans (Trial.restricted_cost (fun _ ↦ univ) (r:=Fintype.card (Directions N t))
    (by simp) Fintype.card_pos ne) (sub_self _).le

/-- Use the entire endpoint class and all addresses. Only global soundness is needed. -/
theorem class_bound [Fintype Q] (hn : 5 ≤ N) (hd : D ≤ N)
    (ne : L.Nonempty) (pp : 0 < p) (space : (Fintype.card Q:ℝ) ≤ (2:ℝ)^S)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D))
    (hj : 8 ≤ j) (room : p * exp j ≤ budgetRatio N D S L.card)
    (P : Partition G L T p) (size : L.card ≤ Fintype.card Q ^ p * P.domain.card) :
    let t := ⌈p * (S + deficit N L.card + 2)⌉₊
    let E := uniformLaw P.domain t hn
    ∀ R : Names P.domain t U, sound E R G T →
      t * (j-201) ≤ charge E R := by
  intro t E R h
  have cost := record_cost P ne pp size space
  have sp := nonnegativeSpace G space
  have hd' := deficit_nonneg L ne
  have hi := (le_div_iff₀ (show 0 < S + deficit N L.card + 2 by linarith)).mp room
  have aa : 1 ≤ (p:ℝ) * (S + deficit N L.card + 2) := by
    linarith only [cost,deficit_nonneg P.domain P.nonempty]
  obtain ⟨ht,_,js⟩ := steps_at (j:=j) hd aa (by linarith) (by linarith only [hi])
  have bound := internal_rate E R hn hd ht hj js P.nonempty err h
  have l : deficit N P.domain.card + 2 ≤ t := cost.trans (Nat.le_ceil _)
  have samp : E.divergence ≤ 0 := sampling P.nonempty hn
  linarith only [l,bound,samp,mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)) (deficit_nonneg P.domain P.nonempty)]

end

section

/-- The ordinary words of the class always obey the exchange rule. -/
theorem words_exchange {q : Q} {l : List ℕ} {ts : List Q}
    {v : W N → ℕ → Word (Fin N)}
    (ne : L.Nonempty) (read : ∀ y ∈ L, G.reads y (v y) q l ts) :
    G.exchanges L v (threePools N) q l ts := by
  induction l generalizing q ts with
  | nil =>
    obtain ⟨x,hx⟩ := ne
    rw [exchanges]
    simpa [reads] using read x hx
  | cons a l ih =>
    cases ts with
    | nil =>
      obtain ⟨x,hx⟩ := ne
      simpa [reads] using read x hx
    | cons z ts =>
      simp only [reads] at read
      rw [exchanges]
      refine ⟨?_,ih (fun y hy ↦ (read y hy).2.2)⟩
      intro y x z' i j diff hx hz offx offz eq
      refine ⟨v x l.length,(read x hx).1,?_⟩
      intro u hu
      by_cases away : ∀ r, threePools N i r ≠ u.1
      · exact (offx _ away).symm.trans ((read x hx).2.1 u hu)
      push Not at away
      obtain ⟨r,hr⟩ := away
      rw [eq] at hu
      exact (offz _ (fun s hs ↦ (table N).pools.apart i j diff r s
        (hr.trans hs.symm))).symm.trans ((read z' hz).2.1 u hu)

end

section

variable (P : Partition G L T p) (c : ℕ → Fin 3)

/-- Decode the words for a single color. The slot index counts from the end. -/
def colorWords (i : Fin 3) (x : W N) (k : ℕ) :=
  if k < p ∧ c k = i then P.word x k else []

/-- Name a tuple by any fixed representative of its fiber. -/
def wordName (i : Fin 3) (x : W N) :=
  Classical.choose (show ∃ y, colorWords P c i y = colorWords P c i x from ⟨x,rfl⟩)

/-- Deterministic names that reveal precisely the corresponding tuples of words. -/
def chosen (t : ℕ) : Names P.domain t (W N) where
  prob i x _ r := if wordName P c i x = r then 1 else 0
  nonneg _ _ _ _ _ := by split <;> norm_num
  norm _ _ _ _ := by simp

/-- This choice works even when the strings hit sites used by the words. -/
theorem chosen_cover (E : Trial P.domain (Directions N t)) :
    covers E (chosen P c t) G c G.source P.lengths P.endpoints := by
  refine exchanged E (chosen P c t) c (Subset.refl P.domain)
    (words_exchange P.nonempty P.valid) ?_
  rw [P.length]
  intro k hk x hx y hy d e r _ _ hx' hy'
  have eq (z : W N) : P.word (wordName P c (c k) z) k = P.word z k := by
    have a : colorWords P c (c k) (wordName P c (c k) z) = colorWords P c (c k) z :=
      Classical.choose_spec (show ∃ u, colorWords P c (c k) u = colorWords P c (c k) z
        from ⟨z,rfl⟩)
    simpa [colorWords,hk] using congrFun a k
  have a : wordName P c (c k) x = r := by
    by_contra no
    simp [chosen,no] at hx'
  have b : wordName P c (c k) y = r := by
    by_contra no
    simp [chosen,no] at hy'
  exact (eq x).symm.trans ((congrArg (fun z ↦ P.word z k) (a.trans b.symm)).trans (eq y))

end

section

/-- One of the six conditional information costs must pay a third of the bound. -/
theorem one_hidden (E : Trial B (Directions N t)) (R : Names B t U)
    {u : ℝ} (a : u ≤ charge E R) :
    ∃ i k : Fin 3, i ≠ k ∧ u/3 ≤ internal E R i k := by
  by_contra! small
  rw [charge,Fin.sum_univ_three] at a
  have bound (i : Fin 3) : internal E R i (leftIndex i) + internal E R i (rightIndex i) <
      u/3 + u/3 :=
    add_lt_add (small i _ ((show ∀ i, i ≠ leftIndex i by decide) i))
      (small i _ ((show ∀ i, i ≠ rightIndex i by decide) i))
  linarith only [a,bound 0,bound 1,bound 2]

/-- One partition works for every color assignment and every system of names.
A system always exists, since the actual word tuples suffice. -/
theorem graph_costs [Fintype Q] (hn : 5 ≤ N) (hd : D ≤ N)
    (ne : L.Nonempty) (pp : 0 < p) (ok : ∀ x ∈ L, quartic N x = b ∧ G.Short T x)
    (space : (Fintype.card Q:ℝ) ≤ (2:ℝ)^S)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D))
    (hj : 8 ≤ j) (room : p * exp j ≤ budgetRatio N D S L.card) :
    ∃ P : Partition G L T p, L.card ≤ Fintype.card Q ^ p * P.domain.card ∧
    ∀ c : ℕ → Fin 3,
      let t := ⌈p * (S + deficit N L.card + 2)⌉₊
      let E := uniformLaw P.domain t hn
      covers E (chosen P c t) G c G.source P.lengths P.endpoints ∧
      ∀ (U : Type) [Fintype U] (R : Names P.domain t U),
        covers E R G c G.source P.lengths P.endpoints →
        t * (j-201) ≤ charge E R ∧
        ∃ i k : Fin 3, i ≠ k ∧ t * (j-201)/3 ≤ internal E R i k := by
  obtain ⟨P,size⟩ := partition_size ne (fun x hx ↦ (ok x hx).2) pp
  refine ⟨P,size,fun c ↦ ⟨chosen_cover P c _,?_⟩⟩
  intro X _ R h
  have pr := class_bound hn hd ne pp space err hj room P size R
    (sound_of_cover _ R h P.budget)
  exact ⟨pr,one_hidden _ _ pr⟩

end

end Rectangles
end Branching.Program.SuperlinearTime
end
