import SquareRootDeadline

/-!
# The conditional law at a midpoint of a return

A half-string determines a point and a visible tuple. Counting preimages
of this pair and using the chain rule for relative entropy gives a bound
for any half-string law, then for draws uniform on the unused sites.
-/

/-! ## Entropy at an actual midpoint -/

noncomputable section
namespace Branching.ThreeReturns
open Real Finset
open scoped Classical

/-- A first half-word may be drawn from an arbitrary law depending on its starting point.
Only rows used by the experiment are constrained. -/
structure Trial {X : Type} (B : Finset X) (D : Type) [Fintype D] where
  q : X → D → ℝ
  nonneg : ∀ x ∈ B, ∀ d, 0 ≤ q x d
  norm : ∀ x ∈ B, ∑ d, q x d = 1

namespace Trial
variable {X D Y : Type} [Fintype D] {B : Finset X}

/-- The tangent inequality with the zero convention for relative entropy. -/
theorem tangent {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ac : 0 < a → 0 < b) :
    a * (log b - log a) ≤ b - a := by
  rcases ha.eq_or_lt with h|h
  · simp [← h,hb]
  rw [← log_div (ac h).ne' h.ne']
  exact (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (ac h) h)) ha).trans_eq
    (by field_simp)

/-- The log-sum inequality bounds the mean log ratio by the log total mass. -/
theorem gibbs (q b : D → ℝ) (hq : ∀ d, 0 ≤ q d) (tot : ∑ d, q d = 1)
    (hb : ∀ d, 0 ≤ b d) (ac : ∀ d, 0 < q d → 0 < b d) :
    0 < ∑ d, b d ∧
    ∑ d, q d * (log (b d) - log (q d)) ≤ log (∑ d, b d) := by
  obtain ⟨d,dp⟩ : ∃ d, 0 < q d := by
    by_contra! no
    have k := sum_nonpos (s:=univ) fun i _ ↦ no i
    linarith
  have pos : 0 < ∑ d, b d := sum_pos' (fun i _ ↦ hb i) ⟨d,mem_univ d,ac d dp⟩
  refine ⟨pos,?_⟩
  have h (i : D) : q i * (log (b i) - log (q i)) - q i * log (∑ d, b d) ≤
      b i / (∑ d, b d) - q i := by
    rcases (hq i).eq_or_lt with e|e
    · rw [← e]; simpa using div_nonneg (hb i) pos.le
    have m := tangent (hq i) (div_nonneg (hb i) pos.le) (fun _ ↦ div_pos (ac i e) pos)
    rw [log_div (ac i e).ne' pos.ne'] at m
    linarith only [m]
  have w := sum_le_sum (s:=univ) fun i _ ↦ h i
  rw [sum_sub_distrib,← sum_mul, sum_sub_distrib, ← Finset.sum_div, tot, div_self pos.ne'] at w
  linarith

/-- Push a real mass on starts and half-words onto the space of tagged midpoints. -/
def push (B : Finset X) (m : X → D → Y) (q : X → D → ℝ) (z : Y) : ℝ :=
  ∑ x ∈ B, ∑ d, if m x d = z then q x d else 0

/-- The image measure is nonnegative. -/
theorem push_nonneg (m : X → D → Y) {q : X → D → ℝ} (pq : ∀ x ∈ B, ∀ d, 0 ≤ q x d)
    (z : Y) : 0 ≤ push B m q z :=
  sum_nonneg fun x hx ↦ sum_nonneg fun d _ ↦ by split <;> [exact pq x hx d; exact le_rfl]

/-- A point mass is bounded by the mass of its image. -/
theorem push_point (m : X → D → Y) {q : X → D → ℝ} (pq : ∀ x ∈ B, ∀ d, 0 ≤ q x d)
    {x : X} (hx : x ∈ B) (d : D) : q x d ≤ push B m q (m x d) := by
  let k (y : X) (a : D) := if m y a = m x d then q y a else 0
  have nn (y : X) (hy : y ∈ B) (a : D) : 0 ≤ k y a := by
    unfold k; split <;> [exact pq y hy a; exact le_rfl]
  have hi := single_le_sum (s:=univ) (f:=k x) (fun i _ ↦ nn x hx i) (mem_univ d)
  rw [show k x d = q x d by simp [k]] at hi
  exact hi.trans (single_le_sum (s:=B) (f:=fun y ↦ ∑ a, k y a)
    (fun y hy ↦ sum_nonneg fun a _ ↦ nn y hy a) hx)

/-- Summing against the image measure is equivalent to summing over the original pairs. -/
theorem push_sum [Fintype Y] (m : X → D → Y) (q : X → D → ℝ) (f : Y → ℝ) :
    ∑ z, push B m q z * f z = ∑ x ∈ B, ∑ d, q x d * f (m x d) := by
  simp only [push,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  simp

end Trial
end Branching.ThreeReturns
end

noncomputable section
namespace Branching.ThreeReturns.Trial
open Real Finset
open scoped Classical
variable {X D Y : Type} [Fintype D] {B : Finset X}

/-- R counts ordered first halves that can be completed by an incoming half at
the same tagged vertex. The uniform reference counts every pair at unit weight. -/
def arrivals (B : Finset X) (m : X → D → Y) := push B m (fun _ _ ↦ 1)

/-- This counts pairs of strings reaching a common point, with the first start prescribed. -/
def pairs (B : Finset X) (m : X → D → Y) (x : X) := ∑ d, arrivals B m (m x d)

variable (Q : Trial B D) (m : X → D → Y)

/-- The starting pair itself contributes to the arrival count. -/
theorem many {x : X} (hx : x ∈ B) (d : D) : 1 ≤ arrivals B m (m x d) :=
  push_point m (fun _ _ _ ↦ zero_le_one) hx d

/-- Gibbs' inequality within a fibre of the midpoint map. -/
theorem fibres [Fintype Y] (ρ : Y → ℝ) (hp : ∀ z, 0 ≤ ρ z)
    (enough : ∑ z, ρ z ≤ B.card)
    (ac : ∀ x ∈ B, ∀ d, 0 < Q.q x d → 0 < ρ (m x d)) :
    ∑ x ∈ B, ∑ d, Q.q x d * (log (ρ (m x d)) - log (arrivals B m (m x d))
      - log (Q.q x d)) ≤ 0 := by
  let a (z : Y) := ρ z / arrivals B m z
  have np (z : Y) : 0 ≤ arrivals B m z :=
    push_nonneg m (fun _ _ _ ↦ zero_le_one) z
  have mass : ∑ x ∈ B, ∑ d, a (m x d) ≤ B.card := by
    have cap (z : Y) : arrivals B m z * a z ≤ ρ z := by
      rcases (np z).eq_or_lt with e|e
      · rw [← e,zero_mul]; exact hp z
      exact le_of_eq (mul_div_cancel₀ _ e.ne')
    have eq := push_sum (B:=B) m (fun _ _ ↦ 1) a
    simp only [one_mul] at eq
    rw [← eq]
    exact (sum_le_sum (fun z _ ↦ cap z)).trans enough
  have term (x : X) (hx : x ∈ B) (d : D) :
      Q.q x d * (log (ρ (m x d)) - log (arrivals B m (m x d))
        - log (Q.q x d)) ≤ a (m x d) - Q.q x d := by
    have pp := Q.nonneg x hx d
    have ap : 0 < arrivals B m (m x d) := zero_lt_one.trans_le (many m hx d)
    have ap' := div_nonneg (hp (m x d)) ap.le
    rcases pp.eq_or_lt with e|e
    · rw [← e, zero_mul, sub_zero]; exact ap'
    rw [← log_div (ac x hx d e).ne' ap.ne']
    exact tangent pp ap' fun _ ↦ div_pos (ac x hx d e) ap
  refine le_trans (sum_le_sum fun x hx ↦ sum_le_sum fun d _ ↦ term x hx d) ?_
  simp only [sum_sub_distrib]
  have cn : ∑ x ∈ B, ∑ d, Q.q x d = B.card := by
    rw [sum_congr (s₂:=B) rfl (fun x h ↦ Q.norm x h)]
    simp
  linarith

/-- Average logarithmic return count under a possibly start-dependent trial.
The comparison measure may be supported on a strict subset of all tagged vertices. -/
theorem log_pairs [Fintype Y] (ρ : Y → ℝ) (hp : ∀ z, 0 ≤ ρ z)
    (enough : ∑ z, ρ z ≤ B.card)
    (ac : ∀ x ∈ B, ∀ d, 0 < Q.q x d → 0 < ρ (m x d)) :
    (∀ x ∈ B, 0 < pairs B m x) ∧
    (∑ x ∈ B, ∑ d, Q.q x d * (log (ρ (m x d)) - 2 * log (Q.q x d))) ≤
      ∑ x ∈ B, log (pairs B m x) := by
  have one (x : X) (hx : x ∈ B) := gibbs (Q.q x)
    (fun d ↦ arrivals B m (m x d)) (Q.nonneg x hx) (Q.norm x hx)
    (fun d ↦ zero_le_one.trans (many m hx d)) (fun d _ ↦ zero_lt_one.trans_le (many m hx d))
  refine ⟨fun x hx ↦ (one x hx).1,?_⟩
  have u := Q.fibres m ρ hp enough ac
  refine le_trans ?_ (sum_le_sum fun x hx ↦ (one x hx).2)
  refine sub_nonpos.mp (le_trans (le_of_eq ?_) u)
  simp only [← sum_sub_distrib]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun d _ ↦ ?_
  ring

end Branching.ThreeReturns.Trial
end

noncomputable section
namespace Branching.ThreeReturns.Trial
open Real Finset
open scoped Classical
variable {X D Y : Type} [Fintype D] {B : Finset X}

open Program.ClockEntropy
variable {C : Type} [Fintype C] (Q : Trial B D)

/-- Expected relative entropy to a uniform first half, in nats. -/
def divergence (Q : Trial B D) :=
  log (Fintype.card D) + av B (fun x ↦ ∑ d, Q.q x d * log (Q.q x d))

/-- The code is allowed to depend on the whole midpoint, but not the starting point. -/
def cost (Q : Trial B D) (m : X → D → Y) (w : Y → ℝ) :=
  -av B (fun x ↦ ∑ d, Q.q x d * log (w (m x d)))

/-- Actual posterior of the tag given the physical state, zero on null rows. -/
def posterior (Q : Trial B D) (m : X → D → Y × C) (z : Y × C) :=
  push B m Q.q z / ∑ c, push B m Q.q (z.1,c)

/-- Conditional entropy under the trial, with a uniform starting point. -/
def conditional (Q : Trial B D) (m : X → D → Y × C) := Q.cost m (Q.posterior m)

/-- The posterior is a subprobability at each point and positive on all realized outcomes. -/
theorem posterior_ok (m : X → D → Y × C) :
    (∀ z, 0 ≤ Q.posterior m z) ∧
    (∀ y, ∑ c, Q.posterior m (y,c) ≤ 1) ∧
    (∀ x ∈ B, ∀ d, 0 < Q.q x d → 0 < Q.posterior m (m x d)) := by
  have k := push_nonneg m Q.nonneg
  refine ⟨fun z ↦ div_nonneg (k z) (sum_nonneg fun c _ ↦ k _),?_,?_⟩
  · intro y
    let a (c : C) := push B m Q.q (y,c)
    change ∑ c, a c / (∑ b, a b) ≤ 1
    rw [← Finset.sum_div]
    rcases (sum_nonneg (s:=univ) (f:=a) (fun c _ ↦ k _)).eq_or_lt with e|e
    · rw [← e]; norm_num
    rw [div_self e.ne']
  · intro x hx d hd
    have nn := hd.trans_le (push_point m Q.nonneg hx d)
    exact div_pos nn (sum_pos' (fun _ _ ↦ k _) ⟨(m x d).2,mem_univ _,nn⟩)

/-- Normalization of a code on the second coordinate gives a reference
measure on pairs, with mass at most the number of starting points. -/
theorem coded_mass [Fintype Y] (w : Y × C → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (unit : ∀ y, ∑ c, w (y,c) ≤ 1) :
    ∑ z, a * w z ≤ Fintype.card Y * a := by
  rw [Fintype.sum_prod_type]
  have e (y : Y) : ∑ c, a * w (y,c) ≤ a := by
    rw [← mul_sum]; exact mul_le_of_le_one_right ha (unit y)
  simpa using sum_le_sum (s:=univ) fun y _ ↦ e y

/-- Any reference measure that dominates the used routes bounds the
logarithm of the return count. Its scale is kept explicit. -/
theorem log_code [Fintype Y] (m : X → D → Y) (ne : B.Nonempty)
    (w : Y → ℝ) (nn : ∀ z, 0 ≤ w z)
    (dom : ∀ x ∈ B, ∀ d, 0 < Q.q x d → 0 < w (m x d))
    (a : ℝ) (ap : 0 < a) (cap : ∑ z, a * w z ≤ B.card) :
    (∀ x ∈ B, 0 < pairs B m x) ∧
    log a + 2 * log (Fintype.card D) - (2 * Q.divergence + Q.cost m w) ≤
      av B (fun x ↦ log (pairs B m x)) := by
  obtain ⟨p,l⟩ := Q.log_pairs m (fun z ↦ a * w z)
    (fun z ↦ mul_nonneg ap.le (nn z)) cap (fun x hx d hd ↦ mul_pos ap (dom x hx d hd))
  refine ⟨p,?_⟩
  have rd (x : X) (hx : x ∈ B) : ∑ d, Q.q x d * (log (a * w (m x d)) - 2 * log (Q.q x d)) =
      log a + (∑ d, Q.q x d * log (w (m x d))) - 2 * ∑ d, Q.q x d * log (Q.q x d) := by
    conv_rhs => lhs; lhs; rw [← one_mul (log a),← Q.norm x hx, Finset.sum_mul]
    rw [mul_sum,← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun d _ ↦ ?_
    rcases (Q.nonneg x hx d).eq_or_lt with h|h
    · simp [← h]
    rw [log_mul ap.ne' (dom x hx d h).ne']
    ring
  rw [sum_congr rfl rd, sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at l
  unfold divergence cost av
  have bp : (0:ℝ) < B.card := by exact_mod_cast card_pos.mpr ne
  field_simp
  linarith only [l]

end Branching.ThreeReturns.Trial
end

noncomputable section
namespace Branching.ThreeReturns.Trial
open Real Finset
open scoped Classical
variable {X D Y : Type} [Fintype D] {B : Finset X}

open Program.ClockEntropy
variable {C : Type} [Fintype C] [Fintype Y] (Q : Trial B D)

/-- Conditional entropy is at most the expected length of any admissible code. -/
theorem conditional_le (m : X → D → Y × C) (w : Y × C → ℝ)
    (nn : ∀ z, 0 ≤ w z) (cap : ∀ y, ∑ c, w (y,c) ≤ 1)
    (dom : ∀ x ∈ B, ∀ d, 0 < Q.q x d → 0 < w (m x d)) :
    Q.conditional m ≤ Q.cost m w := by
  let p := push B m Q.q
  have pn : ∀ z, 0 ≤ p z := push_nonneg m Q.nonneg
  have ac (z : Y × C) : 0 < p z → 0 < w z := by
    intro pos
    by_contra neg
    refine (ne_of_gt pos) ?_
    refine sum_eq_zero fun x hx ↦ sum_eq_zero fun d _ ↦ ?_
    split
    · rename_i e
      exact le_antisymm (le_of_not_gt fun h ↦ neg (e ▸ dom x hx d h)) (Q.nonneg x hx d)
    · rfl
  have one (y : Y) : ∑ c, p (y,c) * (log (w (y,c)) - log (Q.posterior m (y,c))) ≤ 0 := by
    let s := ∑ c : C, p (y,c)
    have sp : 0 ≤ s := sum_nonneg fun _ _ ↦ pn _
    have term (c : C) : p (y,c) * (log (w (y,c)) - log (Q.posterior m (y,c))) ≤
        s * w (y,c) - p (y,c) := by
      rcases (pn (y,c)).eq_or_lt with e|e
      · rw [← e,zero_mul,sub_zero]; exact mul_nonneg sp (nn _)
      have hp : 0 < s := sum_pos' (fun _ _ ↦ pn _) ⟨c,mem_univ _,e⟩
      have l := tangent e.le (mul_nonneg sp (nn _)) (fun _ ↦ mul_pos hp (ac _ e))
      change _ * (log _ - log (p (y,c) / s)) ≤ _
      rw [log_div e.ne' hp.ne']
      rw [log_mul hp.ne' (ac _ e).ne'] at l
      linarith
    refine le_trans (sum_le_sum fun c _ ↦ term c) ?_
    rw [sum_sub_distrib,← mul_sum]
    exact sub_nonpos.mpr (mul_le_of_le_one_right sp (cap y))
  unfold conditional cost av
  rw [neg_le_neg_iff,← push_sum m Q.q (fun z ↦ log (w z)),
    ← push_sum m Q.q (fun z ↦ log (Q.posterior m z))]
  refine div_le_div_of_nonneg_right (sub_nonpos.mp ?_) (Nat.cast_nonneg _)
  rw [← sum_sub_distrib,Fintype.sum_prod_type]
  simp only [← mul_sub]
  exact sum_nonpos fun y _ ↦ one y

/-- The conditional law gives a lower bound on the mean log count of paired paths. -/
theorem posterior_pairs (m : X → D → Y × C) (ne : B.Nonempty) (live : Nonempty Y) :
    (∀ x ∈ B, 0 < pairs B m x) ∧
    log B.card - log (Fintype.card Y) + 2 * log (Fintype.card D) -
      (2 * Q.divergence + Q.conditional m) ≤ av B (fun x ↦ log (pairs B m x)) := by
  have a : (0:ℝ) < B.card := by exact_mod_cast card_pos.mpr ne
  have b : (0:ℝ) < Fintype.card Y := by positivity
  obtain ⟨nn,unit,ok⟩ := Q.posterior_ok m
  rw [← log_div a.ne' b.ne']
  exact Q.log_code m ne _ nn ok _ (div_pos a b)
    ((coded_mass _ _ (div_nonneg a.le b.le) unit).trans_eq (mul_div_cancel₀ _ b.ne'))

end Branching.ThreeReturns.Trial
end

noncomputable section
namespace Branching.ThreeReturns.Walk
open Real Finset Program.ClockEntropy
open scoped Classical
variable {X I C : Type} [Fintype I] [Fintype X] [Fintype C]
  {t : ℕ} {u : I → X → X} {B : Finset X}

omit [Fintype X] [Fintype C] in
/-- Reach the midpoint carrying the actual start tag. -/
def midpoint (u : I → X → X) (c : X → C) (x : X) (d : Fin t → I) := (endpoint u d x,c x)

omit [Fintype C] in
/-- The path operator for reversible steps is self-adjoint. -/
theorem reverse_paths (sym : ∀ i, Function.Involutive (u i)) (k : ℕ) (p q : X → ℝ) :
    dot p (paths u q k) = dot (paths u p k) q := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [paths, exchange sym, ih]
    have commute (j : ℕ) : paths u (advance u p) j = advance u (paths u p j) := by
      induction j with
      | zero => rfl
      | succ j h => exact congrArg (advance u) h
    rw [commute, paths]

/-- The number of arrivals is the value of the lifted path operator. -/
theorem arrivals_eq (sym : ∀ i, Function.Involutive (u i))
    (c : X → C) (z : X × C) :
    Trial.arrivals B (midpoint (t:=t) u c) z =
    paths (lift C u) (tag B c) t z := by
  let k (z' : X × C) : ℝ := if z' = z then 1 else 0
  have hs (i : I) : Function.Involutive (lift C u i) := fun ⟨x,b⟩ ↦
    show (u i (u i x), b) = (x,b) by rw [sym i]
  have h := reverse_paths hs t (tag B c) k
  rw [tagged_sum] at h
  have ev (f : X × C → ℝ) : dot f k = f z := by simp [dot,k]
  rw [ev] at h
  refine Eq.trans ?_ h
  simp only [Trial.arrivals,Trial.push,paths_eq,endpoint_lift,k,midpoint]
  refine sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ ?_
  split_ifs with h' <;> simp [h']

omit [Fintype X] [Fintype C] in
/-- Composing two path operators adds their lengths. -/
theorem path_add (u : I → X → X) (f : X → ℝ) (a b : ℕ) :
    paths u (paths u f b) a = paths u f (a+b) := by
  induction a with
  | zero => simp [paths]
  | succ a ih => rw [paths,ih,Nat.succ_add,paths]

/-- This identity holds pointwise before averaging over starting points. -/
theorem pairs_eq (sym : ∀ i, Function.Involutive (u i))
    (c : X → C) (x : X) :
    Trial.pairs B (midpoint (t:=t) u c) x = visits u B c (2*t) x := by
  calc
    _ = paths (lift C u) (paths (lift C u) (tag B c) t) t (x,c x) := by
      rw [paths_eq]
      exact sum_congr rfl fun d _ ↦ (arrivals_eq sym _ _).trans (by rw [endpoint_lift]; rfl)
    _ = _ := by
      rw [path_add,← two_mul,paths_eq]
      simp only [visits,endpoint_lift]

/-- Start-dependent relative entropy and actual conditional tag entropy charge
the geometric mean, rather than just the arithmetic mean, of return probabilities. -/
theorem midpoint_entropy (sym : ∀ i, Function.Involutive (u i))
    (c : X → C) (ne : B.Nonempty) (Q : Trial B (Fin t → I)) :
    (∀ x ∈ B, 0 < visits u B c (2*t) x) ∧
    log B.card - log (Fintype.card X) + 2 * log ((Fintype.card I:ℝ)^t) -
      (2 * Q.divergence + Q.conditional (midpoint u c)) ≤
      av B (fun x ↦ log (visits u B c (2*t) x)) := by
  obtain ⟨x,hx⟩ := ne
  simpa only [pairs_eq sym,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] using
    Q.posterior_pairs (midpoint u c) ⟨x,hx⟩ ⟨x⟩

end Branching.ThreeReturns.Walk
end

noncomputable section
namespace Branching.ThreeReturns
open Finset Real Program.ClockEntropy
open scoped Classical

/-- Multiply the return estimates at the same starting point. -/
theorem geometric {X : Type} {B : Finset X} (ne : B.Nonempty)
    (f : X → Fin 3 → ℝ) (p : ∀ x ∈ B, ∀ j, 0 < f x j)
    (c : Fin 3 → ℝ) (h : ∀ i, c i ≤ av B (fun x ↦ log (f x i))) :
    B.card * exp (∑ i, c i) ≤ ∑ x ∈ B, ∏ i, f x i := by
  let b (x : X) := ∑ i, log (f x i)
  let l := ∑ i, c i
  have ep := Real.exp_pos l
  have w : l ≤ av B b := by
    unfold b
    rw [av_sum]
    exact sum_le_sum fun i _ ↦ h i
  have cp : (0:ℝ) < B.card := by exact_mod_cast card_pos.mpr ne
  have u := (le_div_iff₀ cp).mp w
  have step (x : X) (hx : x ∈ B) : (b x - l + 1) * exp l ≤ ∏ i, f x i := by
    have a := mul_le_mul_of_nonneg_right (add_one_le_exp (b x - l)) ep.le
    rw [← Real.exp_add, sub_add_cancel] at a
    refine a.trans_eq ?_
    rw [show b x = _ from (log_prod (s:=univ) (fun i _ ↦ (p x hx i).ne')).symm]
    exact exp_log (prod_pos fun i _ ↦ p x hx i)
  refine le_trans ?_ (sum_le_sum step)
  rw [← Finset.sum_mul,sum_add_distrib,sum_sub_distrib,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) ep.le

open Walk

/-- The price is twice the divergence plus the conditional entropy at the midpoint. -/
def price {X I C : Type} [Fintype I] [Fintype X] [Fintype C]
    {B : Finset X} {t : ℕ} (u : I → X → X) (c : X → C)
    (Q : Trial B (Fin t → I)) := 2 * Q.divergence + Q.conditional (midpoint u c)

/-- The three conditional entropy estimates give a joint lower bound on return counts. -/
theorem joint_entropy {X I C : Type} [Fintype I] [Fintype X] [Fintype C]
    {B : Finset X} {t : ℕ}
    (u : Fin 3 → I → X → X) (sym : ∀ i j, Function.Involutive (u i j))
    (c : Fin 3 → X → C) (ne : B.Nonempty)
    (Q : Fin 3 → Trial B (Fin t → I)) :
    B.card * exp (3 * (log B.card - log (Fintype.card X) + 2 * log ((Fintype.card I:ℝ)^t)) -
      ∑ i, price (u i) (c i) (Q i)) ≤
      ∑ x ∈ B, ∏ i, visits (u i) B (c i) (2*t) x := by
  have v (i) := midpoint_entropy (sym i) (c i) ne (Q i)
  have w := geometric ne (fun x i ↦ visits (u i) B (c i) (2*t) x)
    (fun x hx i ↦ (v i).1 x hx) _ (fun i ↦ (v i).2)
  simpa only [price,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat] using w

end Branching.ThreeReturns
end

noncomputable section
namespace Branching.Program.Witness.Graph
open Finset TraceBias ThreeReturns ThreeReturns.Walk ClockEntropy Real
open scoped Classical
variable {X I Q : Type} [Fintype X] [Fintype I] {G : Graph X Q}
  {p t T : ℕ} {s B : Finset (Bits X)} {v : Bits X → ℕ → Word X} {c : ℕ → Fin 3}
  {target : Bits X → Prop} {w : Fin 3 → I ↪ X}

omit [Fintype X] in
/-- Each return counted inside a subset succeeds on the larger class. -/
theorem visits_bound (sub : B ⊆ s) (v : Bits X → ℕ → Word X)
    (c : ℕ → Fin 3) (w : Fin 3 → I ↪ X) (p t : ℕ) (i : Fin 3) (x : Bits X) :
    visits (bitStep (w i)) B (visible s v c p i) (2*t) x ≤
    (success s v c p (change (t:=t) w) x i).card := by
  let f := visible s v c p i
  let u := bitStep (w i)
  let d := univ.filter (fun l : Fin (2*t) → I ↦
    endpoint u l x ∈ B ∧ f (endpoint u l x) = f x)
  have count : visits u B f (2*t) x = d.card := by
    unfold d
    rw [← Finset.sum_boole]
    exact sum_congr rfl fun j _ ↦ by
      unfold tag
      split_ifs <;> rfl
  have inc : d ⊆ success s v c p (change (t:=t) w) x i := by
    intro l hl
    have e := (mem_filter.mp hl).2
    exact in_success (sub e.1) (visible_eq _ _ _ _ _ _ (sub e.1) e.2)
  rw [count]
  exact Nat.cast_le.mpr (card_le_card inc)

omit [Fintype X] in
/-- The product of restricted return counts is bounded by the number of successful triples. -/
theorem product_count (sub : B ⊆ s) (v : Bits X → ℕ → Word X)
    (c : ℕ → Fin 3) (w : Fin 3 → I ↪ X) (p t : ℕ) (x : Bits X) :
    ∏ i, visits (bitStep (w i)) B (visible s v c p i) (2*t) x ≤
    (triples s v c p (change (t:=t) w) x).card := by
  let sets := success s v c p (change (t:=t) w) x
  have inc : Fintype.piFinset sets ⊆ triples s v c p (change (t:=t) w) x := by
    intro d hd
    have good (i) := (mem_filter.mp (Fintype.mem_piFinset.mp hd i)).2
    refine mem_filter.mpr ⟨mem_univ _,fun i ↦ (good i).1,?_⟩
    intro j hj i k hi hk
    exact ((good i).2 j hj hi).trans ((good k).2 j hj hk).symm
  refine le_trans ?_ (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card inc))
  rw [Fintype.card_piFinset,Nat.cast_prod]
  simp only [Fin.prod_univ_three]
  have nn (i : Fin 3) : 0 ≤ visits (bitStep (w i)) B (visible s v c p i) (2*t) x :=
    sum_nonneg fun _ _ ↦ by unfold tag; split <;> norm_num
  gcongr <;> first
    | exact nn _
    | exact mul_nonneg (nn _) (nn _)
    | exact visits_bound sub v c w p t _ x

/-- Only timely errors can decrease the signed mass from the contribution of good starts. -/
theorem local_mass (sub : B ⊆ s)
    (ok : G.compatible s T p v c (change (t:=t) w))
    (pos : ∀ y ∈ B, target y) :
    (∑ x ∈ B, ∏ i, visits (bitStep (w i)) B (visible s v c p i) (2*t) x) -
      (univ.filter (fun y ↦ G.Short T y ∧ ¬target y)).card *
        (Fintype.card (Fin (2*t) → I):ℝ)^3 ≤
        ∑ y, (if target y then (1:ℝ) else -1)*(triples s v c p (change (t:=t) w) y).card := by
  let n := Fintype.card (Fin (2*t) → I)
  let V := triples s v c p (change (t:=t) w)
  have cover (y : Bits X) (h : ¬ G.Short T y) : (V y).card = 0 := by
    by_contra! bad
    obtain ⟨d,hd⟩ := card_pos.mp (Nat.pos_of_ne_zero bad)
    exact h (ok y d (mem_filter.mp hd).2)
  have pt (y : Bits X) :
      (if y ∈ B then ∏ i, visits (bitStep (w i)) B (visible s v c p i) (2*t) y else 0) -
      (if G.Short T y ∧ ¬target y then (n:ℝ)^3 else 0) ≤
      (if target y then (1:ℝ) else -1)*(V y).card := by
    have total : (V y).card ≤ n^3 := by
      simpa [n,Fintype.card_fun] using (card_le_univ (V y))
    by_cases g : y ∈ B
    · rw [ite_eq_left g,ite_eq_left (pos y g),ite_eq_right (by simp [pos y g]),one_mul,sub_zero]
      exact product_count sub v c w p t y
    rw [ite_eq_right g]
    by_cases a : target y
    · simp [a]
    by_cases short : G.Short T y
    · simp [a,short]
      exact_mod_cast total
    simp [a,short,cover y short]
  have h := sum_le_sum (s:=univ) fun y _ ↦ pt y
  rw [sum_sub_distrib,← sum_filter,← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const,nsmul_eq_mul] at h
  exact h

end Branching.Program.Witness.Graph
end

noncomputable section
namespace Branching.Program.Witness.Graph
open Finset TraceBias ThreeReturns ThreeReturns.Walk ClockEntropy Real
open scoped Classical
variable {X I Q : Type} [Fintype X] [Fintype I] {G : Graph X Q}
  {p t T : ℕ} {s B : Finset (Bits X)} {v : Bits X → ℕ → Word X} {c : ℕ → Fin 3}
  {target : Bits X → Prop} {w : Fin 3 → I ↪ X}

/-- Natural units throughout. The three experiments may use different trial laws. -/
def expenditure (s : Finset (Bits X)) (v : Bits X → ℕ → Word X) (c : ℕ → Fin 3)
    (p : ℕ) (w : Fin 3 → I ↪ X) (U : Fin 3 → Trial B (Fin t → I)) :=
  ∑ i, price (bitStep (w i)) (visible s v c p i) (U i)

omit [Fintype I] [Fintype X] in
/-- The change from counts to densities charges four copies of the deficit. -/
theorem normalize_exp {a b f : ℝ} (ap : 0 < a) (bp : 0 < b) (fp : 0 < f)
    (l : ℝ) : a * exp (3 * (log a - log b + 2 * log f) - l) =
    exp (-(4 * (log b - log a) + l)) * (b * (f^2)^3) := by
  have e : 3 * (log a - log b + 2 * log f) - l =
      -(4 * (log b - log a) + l) + log b - log a + 6 * log f := by ring
  rw [e,exp_add,exp_sub,exp_add,exp_log bp,exp_log ap,
    show (6:ℝ)*log f = (↑(6:ℕ):ℝ)*log f by norm_num, exp_nat_mul,exp_log fp]
  field_simp

/-- No conditioning on the center is inserted into the signed average. -/
theorem midpoint_splice [Nonempty I] (sub : B ⊆ s) (ne : B.Nonempty)
    (ok : G.compatible s T p v c (change (t:=t) w))
    (pos : ∀ y ∈ B, target y) (U : Fin 3 → Trial B (Fin t → I)) :
    exp (-(4 * (log (Fintype.card (Bits X)) - log B.card) + expenditure s v c p w U)) ≤
      spliceMean s v c p w t (fun x ↦ if target x then 1 else -1) +
      (univ.filter (fun y ↦ G.Short T y ∧ ¬target y)).card / (Fintype.card (Bits X):ℝ) := by
  have u := joint_entropy (fun i ↦ bitStep (w i))
    (fun i j ↦ Cube.flip_flip (w i j)) (visible s v c p) ne U
  have ap : (0:ℝ) < B.card := by exact_mod_cast ne.card_pos
  have bp : (0:ℝ) < Fintype.card (Bits X) := by positivity
  have fp : (0:ℝ) < (Fintype.card I:ℝ)^t := by positivity
  rw [normalize_exp ap bp fp] at u
  have a := (sub_le_iff_le_add.mp <| local_mass sub ok pos)
  have e : (Fintype.card (Fin (2*t) → I):ℝ) = ((Fintype.card I:ℝ)^t)^2 := by
    rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,mul_comm 2,pow_mul]
  unfold spliceMean expenditure
  rw [e] at a ⊢
  exact ((le_div_iff₀ (mul_pos bp (pow_pos (pow_pos fp 2) 3))).mpr (u.trans a)).trans_eq
    (by field_simp)

end Branching.Program.Witness.Graph
end

noncomputable section
namespace Branching.Program.SuperlinearTime
open Finset Real TraceBias ThreeReturns ThreeReturns.Walk Family.Canonical
open Witness Witness.Graph ClockEntropy
open scoped Classical
variable {N p t n D T : ℕ} {Q : Type} {G : Graph (Fin N) Q}
  {A B L : Finset (Bits (Fin N))} {b : Bool} {S : ℝ}

/-- Logarithmic form of the row moment with a numerical linear remainder. -/
theorem eighth_log {I : ℝ} (ht : 0 < t) (hn : 0 < n)
    (h : I^8 ≤ 3 * momentBound n t) :
    I ≤ exp (-((t:ℝ) * (log ((n:ℝ)/t)/4 - 46))) := by
  rcases le_or_gt I 0 with lo|ip
  · exact lo.trans (exp_pos _).le
  have tp : (1:ℝ) ≤ t := by exact_mod_cast ht
  have np : (0:ℝ) < n := by exact_mod_cast hn
  have lt : log 16 ≤ 4 := by
    rw [show (16:ℝ) = 2^4 by norm_num,log_pow]
    push_cast
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have le : log 3 ≤ 2 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  have two : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  refine (log_le_log_iff ip (exp_pos _)).mp ?_
  rw [log_exp,log_div np.ne' (by positivity)]
  have z := Real.log_le_log (pow_pos ip 8) h
  unfold momentBound at z
  rw [log_pow,log_mul (by norm_num) (by positivity),log_div (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_exp,log_pow,log_pow,log_mul (by positivity) (by positivity),
    log_mul (by norm_num) np.ne'] at z
  push_cast at z
  linarith only [z,two,le,tp,mul_le_mul_of_nonneg_left lt (Nat.cast_nonneg (α:=ℝ) t)]

/-- The sum of two exponential bounds loses at most the logarithm of two. -/
theorem two_terms {a b c : ℝ} (cmp : exp (-a) ≤ exp (-b) + exp (-c)) :
    min c b ≤ a + log 2 := by
  have bound : exp (-a) ≤ exp (log 2 - min c b) := by
    rw [sub_eq_add_neg,exp_add,exp_log (by norm_num),two_mul]
    exact cmp.trans (add_le_add (exp_le_exp.mpr (neg_le_neg (min_le_right c b)))
      (exp_le_exp.mpr (neg_le_neg (min_le_left c b))))
  linarith [exp_le_exp.mp bound]

/-- The binary deficit times the natural logarithm of two is the log volume ratio. -/
theorem deficit_nat (B : Finset (Bits (Fin N))) :
    deficit N B.card * log 2 = log (Fintype.card (Bits (Fin N))) - log B.card := by
  have h : Fintype.card (Bits (Fin N)) = 2^N := by simp [Bits]
  rw [h,Nat.cast_pow,Nat.cast_ofNat,log_pow]
  unfold deficit logb
  have v : (0:ℝ) < log 2 := by linarith [half_log_two]
  rw [sub_mul,div_mul_cancel₀ _ v.ne']

/-- The error count gives an exponential bound on the relative number of bad inputs. -/
theorem deadline_error (P : Bits (Fin N) → Prop)
    (err : ((events P).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D)) :
    (univ.filter P).card / (Fintype.card (Bits (Fin N)):ℝ) ≤ exp (-((D:ℝ)*log 2)) := by
  have h : Fintype.card (Bits (Fin N)) = 2^N := by simp [Bits]
  have e : univ.filter P = events P := by ext; simp [events]
  rw [e,h,Nat.cast_pow,Nat.cast_ofNat,exp_neg,exp_nat_mul,exp_log (by norm_num)]
  rw [rpow_sub (by norm_num : (0:ℝ)<2),rpow_natCast,rpow_natCast] at err
  exact (div_le_div_of_nonneg_right err (by positivity)).trans_eq (by field_simp)

end Branching.Program.SuperlinearTime
end

noncomputable section
namespace Branching.Program.SuperlinearTime
open Finset Real TraceBias ThreeReturns ThreeReturns.Walk Family.Canonical
open Witness Witness.Graph ClockEntropy
open scoped Classical
variable {N p t n D T : ℕ} {Q : Type} {G : Graph (Fin N) Q}
  {A B L : Finset (Bits (Fin N))} {b : Bool} {S : ℝ}

/-- The sum of three coding costs on any single common set of centers.
The visible labels may be arbitrary codes if the splice is sound. -/
theorem midpoint_bound (hn : 5 ≤ N) (ht : 0 < t) (tn : t ≤ N/5)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D))
    (sub : B ⊆ A) (ne : B.Nonempty) (pos : ∀ y ∈ B, quartic N y = b)
    (v : W N → ℕ → Word (Fin N)) (c : ℕ → Fin 3)
    (ok : G.compatible A T p v c (change (t:=t) (threePools N)))
    (U : Fin 3 → Trial B (Fin t → Fin (N/5))) :
    min ((D:ℝ)*log 2) (t * (log (((N/5:ℕ):ℝ)/t)/4 - 46)) ≤
      4 * (deficit N B.card * log 2) + expenditure A v c p (threePools N) U + log 2 := by
  have : Nonempty (Fin (N/5)) := ⟨⟨0,by omega⟩⟩
  have low := midpoint_splice sub ne ok pos U
  rw [deficit_nat]
  apply two_terms
  refine le_trans ?_ (add_le_add (eighth_log ht (ht.trans_le tn) (splice_bound hn ht tn b A v c p))
    (deadline_error _ err))
  convert! low using 1 <;> congr!

/-- The canonical pools are disjoint. In particular the word labels are admissible. -/
theorem partition_compatible (P : Partition G L T p)
    {c : ℕ → Fin 3} {v : W N → ℕ → Word (Fin N)}
    (h : v = P.word ∨ G.mixed P.domain v c (change (t:=t) (threePools N))
      G.source P.lengths P.endpoints) :
    G.compatible P.domain T p v c (change (t:=t) (threePools N)) := by
  refine mixed_compatible (ts:=P.endpoints) ?_ P.length P.budget
  rcases h with rfl|ok
  · refine mixed_words P.valid P.nonempty ?_
    intro x i k hik d e j
    by_cases hj : ∀ u, threePools N i u ≠ j
    · exact Or.inl (unchanged_off_pool _ _ d j hj).symm
    push Not at hj
    obtain ⟨u,hu⟩ := hj
    exact Or.inr (unchanged_off_pool _ _ e j
      (fun a eq ↦ (table N).pools.apart i k hik u a (hu.trans eq.symm))).symm
  · exact ok

/-- The endpoint partition is chosen before the coloring, the starting set, the
half-length, and the three trial laws. -/
theorem endpoint_posterior [Fintype Q] (hn : 5 ≤ N) (hp : 0 < p)
    (ne : L.Nonempty) (ok : ∀ x ∈ L, quartic N x = b ∧ G.Short T x)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D)) :
    ∃ P : Partition G L T p, L.card ≤ Fintype.card Q ^ p * P.domain.card ∧
    ∀ B ⊆ P.domain, B.Nonempty → ∀ t : ℕ, 0 < t → t ≤ N/5 →
    ∀ (c : ℕ → Fin 3) (v : W N → ℕ → Word (Fin N)),
      (v = P.word ∨ G.mixed P.domain v c (change (t:=t) (threePools N))
        G.source P.lengths P.endpoints) →
    ∀ U : Fin 3 → Trial B (Fin t → Fin (N/5)),
    min ((D:ℝ)*log 2) (t * (log (((N/5:ℕ):ℝ)/t)/4 - 46)) ≤
      4 * (deficit N B.card * log 2) +
      expenditure P.domain v c p (threePools N) U + log 2 := by
  obtain ⟨P,sz⟩ := partition_size ne (fun x hx ↦ (ok x hx).2) hp
  refine ⟨P,sz,?_⟩
  intro B sub hb t ht tn c v h U
  exact midpoint_bound hn ht tn err sub hb (fun x hx ↦ (ok x (P.sub (sub hx))).1)
    v c (partition_compatible P h) U

end Branching.Program.SuperlinearTime
end

noncomputable section
namespace Branching.Program.SuperlinearTime
open Finset Real TraceBias ThreeReturns ThreeReturns.Walk Family.Canonical
open Witness Witness.Graph ClockEntropy
open scoped Classical
variable {N p t n D T : ℕ} {Q : Type} {G : Graph (Fin N) Q}
  {A B L : Finset (Bits (Fin N))} {b : Bool} {S : ℝ}

/-- Half-lengths chosen on the scale of the actual deficit, not the budget,
preserve the leading quarter in the logarithmic rate. -/
theorem per_step {a j l : ℝ}
    (hn : 5 ≤ N) (hd : D ≤ N) (ht : 0 < t) (hc : a ≤ t)
    (js : (t:ℝ) * exp j ≤ 2*D)
    (bd : min ((D:ℝ)*log 2) (t * (log (((N/5:ℕ):ℝ)/t)/4 - 46)) ≤
      4 * (a * log 2) + l + log 2) :
    t * (j / 4 - 53) ≤ l := by
  have tp : (1:ℝ) ≤ t := by exact_mod_cast ht
  have tp' : (0:ℝ) < t := by linarith
  have np : (0:ℝ) < ((N/5:ℕ):ℝ) := by exact_mod_cast (show 0 < N/5 by omega)
  have clean : (t:ℝ) * exp j ≤ 18 * ((N/5:ℕ):ℝ) := by
    exact js.trans (by exact_mod_cast (show 2*D ≤ 18*(N/5) by omega))
  have lj : j ≤ log (((N/5:ℕ):ℝ)/t) + 5 := by
    have entry : exp j ≤ 18 * (((N/5:ℕ):ℝ)/t) := by
      rw [← mul_div_assoc,le_div_iff₀ tp',mul_comm]; exact clean
    have e := log_le_log (exp_pos j) entry
    rw [log_exp,log_mul (by norm_num) (by positivity)] at e
    have sob : log 18 ≤ 5 := by
      refine (log_le_log (by norm_num : (0:ℝ)<18)
        (by norm_num : (18:ℝ) ≤ 2^5)).trans ?_
      rw [log_pow]
      push_cast
      linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    linarith
  have tlog := mul_le_mul_of_nonneg_left (show log 2 ≤ 1 by
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]) tp'.le
  have ha := mul_le_mul_of_nonneg_right hc (show 0 ≤ log 2 by linarith [half_log_two])
  rcases min_le_iff.mp bd with high|high
  · have ld := mul_le_mul_of_nonneg_left half_log_two (Nat.cast_nonneg (α:=ℝ) D)
    linarith only [high, ld, ha, tlog, js, mul_le_mul_of_nonneg_left (add_one_le_exp j) tp'.le,
      tp, log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have uh := mul_le_mul_of_nonneg_left lj tp'.le
  linarith only [uh, high, ha, tlog, tp, log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

/-- Rounding up the half-length leaves room in the pool and in the error budget. -/
theorem steps_at {a j : ℝ} (hd : D ≤ N) (ha : 1 ≤ a) (hj : 4 ≤ j)
    (js : a * exp j ≤ D) :
    0 < ⌈a⌉₊ ∧ ⌈a⌉₊ ≤ N/5 ∧ (⌈a⌉₊:ℝ) * exp j ≤ 2*D := by
  have ap : 0 < a := by linarith
  have t : (⌈a⌉₊:ℝ) ≤ 2*a := by linarith [Nat.ceil_lt_add_one ap.le]
  have l := (mul_le_mul_of_nonneg_right t (exp_pos j).le).trans
    (show 2*a * exp j ≤ 2*D by linarith)
  refine ⟨Nat.ceil_pos.mpr ap,?_,l⟩
  have exp10 : (10:ℝ) ≤ exp j := by
    have x : 2 ≤ exp (j/4) := by linarith [add_one_le_exp (j/4)]
    have m := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) x 4
    rw [← exp_nat_mul,show (↑(4:ℕ):ℝ)*(j/4)=j by push_cast;ring] at m
    linarith
  have fit : (⌈a⌉₊:ℝ)*5 ≤ N := by
    linarith only [l,mul_le_mul_of_nonneg_left exp10 (Nat.cast_nonneg (α:=ℝ) ⌈a⌉₊),
      (show (D:ℝ) ≤ N by exact_mod_cast hd)]
  apply (Nat.le_div_iff_mul_le (by norm_num)).mpr
  exact_mod_cast fit

end Branching.Program.SuperlinearTime
end

noncomputable section
namespace Branching.ThreeReturns.Trial
open Real Finset
open scoped Classical
variable {X D Y : Type} [Fintype D] {B : Finset X}

open Program.ClockEntropy
variable {r : ℕ} (H : X → Finset D) (size : ∀ x ∈ B, r ≤ (H x).card) (rp : 0 < r)

/-- Use every admissible first half at its starting point. -/
def restrict (H : X → Finset D) (rp : 0 < r) (size : ∀ x ∈ B, r ≤ (H x).card) : Trial B D where
  q x d := if d ∈ H x then 1 / ((H x).card:ℝ) else 0
  nonneg := fun x _ d ↦ by split <;> positivity
  norm := by
    intro x hx
    have p : (0:ℝ) < (H x).card := by exact_mod_cast rp.trans_le (size x hx)
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
    field_simp

include size rp in
/-- Uniform choice on a restricted set bounds each atom by the reciprocal size threshold. -/
theorem restricted_mass {x : X} (hx : x ∈ B) (d : D) :
    (restrict H rp size).q x d ≤ 1 / r := by
  unfold restrict
  simp only
  split
  · exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast size x hx)
  · positivity

include size rp in
/-- Every positive atom of the restricted law lies in its prescribed set. -/
theorem restricted_support {x : X} (d : D)
    (pos : 0 < (restrict H rp size).q x d) : d ∈ H x := by
  by_contra no
  simp [restrict,no] at pos

include size rp in
/-- The logarithmic loss of support bounds the divergence of uniform restricted choice. -/
theorem restricted_cost (ne : B.Nonempty) :
    (restrict H rp size).divergence ≤ log (Fintype.card D) - log r := by
  let Q := restrict H rp size
  have risk (x : X) (hx : x ∈ B) : ∑ d, Q.q x d * log (Q.q x d) ≤ -log r := by
    have low (d : D) : Q.q x d * log (Q.q x d) ≤ Q.q x d * (-log r) := by
      rcases (Q.nonneg x hx d).eq_or_lt with h|h
      · simp [← h]
      refine mul_le_mul_of_nonneg_left ?_ h.le
      simpa [log_div, rp.ne'] using log_le_log h (restricted_mass H size rp hx d)
    simpa only [← sum_mul,Q.norm _ hx,one_mul] using sum_le_sum (s:=univ) fun d _ ↦ low d
  exact add_le_add_right (av_bound ne risk) _ |>.trans_eq (by ring)

end Branching.ThreeReturns.Trial
end

noncomputable section
namespace Branching.ThreeReturns.Trial
open Real Finset
open scoped Classical
variable {X D Y : Type} [Fintype D] {B : Finset X}

open Program.ClockEntropy
variable [Fintype Y] {C : Type} [Fintype C] (Q : Trial B D)

/-- The total image mass equals the number of starts. -/
theorem push_normalized (m : X → D → Y) : ∑ y, push B m Q.q y = B.card := by
  have e := push_sum (B:=B) m Q.q (fun _ ↦ 1)
  simp only [mul_one] at e
  rw [e,sum_congr (s₂:=B) rfl (fun x hx ↦ Q.norm x hx)]
  simp

omit [Fintype Y] in
/-- The image law is supported on any set containing all positive images. -/
theorem push_supported (m : X → D → Y) {E : Finset Y}
    (route : ∀ x ∈ B, ∀ d, 0 < Q.q x d → m x d ∈ E)
    (y : Y) (pos : 0 < push B m Q.q y) : y ∈ E := by
  by_contra no
  refine (ne_of_gt pos) ?_
  refine sum_eq_zero fun x hx ↦ sum_eq_zero fun d _ ↦ ?_
  split
  · rename_i e
    exact le_antisymm (le_of_not_gt fun h ↦ no (e ▸ route x hx d h)) (Q.nonneg x hx d)
  · rfl

/-- Conditional entropy is bounded by the logarithmic tagged volume,
corrected by the largest actual unnormalized midpoint mass. -/
theorem volume {V L : ℝ} (m : X → D → Y × C) (ne : B.Nonempty)
    {E : Finset (Y × C)} (route : ∀ x ∈ B, ∀ d, 0 < Q.q x d → m x d ∈ E)
    (cap : (E.card:ℝ) ≤ V) (vp : 0 < V)
    (mass : ∀ y, (∑ c, push B m Q.q (y,c)) ≤ L) :
    Q.conditional m ≤ log V - log B.card + log L := by
  have bp : (0:ℝ) < B.card := by exact_mod_cast ne.card_pos
  let p := push B m Q.q
  let a := (B.card:ℝ) / V
  have ap : 0 < a := div_pos bp vp
  have step (z : Y × C) :
      p z * (log a - log L) - p z * log (Q.posterior m z) ≤
        (if z ∈ E then a else 0) - p z := by
    rcases (push_nonneg m Q.nonneg z).eq_or_lt with e|e
    · change 0 = p z at e
      rw [← e, zero_mul,zero_mul,sub_zero,sub_zero]
      split <;> linarith
    rw [ite_eq_left (Q.push_supported m route z e)]
    have sp : 0 < ∑ c, p (z.1,c) :=
      sum_pos' (fun _ _ ↦ push_nonneg m Q.nonneg _) ⟨z.2,mem_univ _,e⟩
    have h := log_le_log sp (mass z.1)
    change _ - p z * log (p z / (∑ c, p (z.1,c))) ≤ _
    change 0 < p z at e
    rw [log_div e.ne' sp.ne']
    linarith only [tangent e.le ap.le (fun _ ↦ ap),mul_le_mul_of_nonneg_left h e.le]
  have sum := sum_le_sum (s:=univ) fun z _ ↦ step z
  have ep : ∑ z, p z = B.card := Q.push_normalized m
  rw [sum_sub_distrib,← Finset.sum_mul,ep,sum_sub_distrib,ep,← sum_filter,
    filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul] at sum
  have lim : E.card * a ≤ B.card :=
    (mul_le_mul_of_nonneg_right cap ap.le).trans_eq (mul_div_cancel₀ _ vp.ne')
  have eq : log a = log B.card - log V := log_div bp.ne' vp.ne'
  unfold conditional cost av
  rw [← push_sum m Q.q (fun z ↦ log (Q.posterior m z)),← neg_div,div_le_iff₀ bp]
  rw [eq] at sum
  change - (∑ z, p z * log (Q.posterior m z)) ≤ _
  linarith only [sum,lim]

end Branching.ThreeReturns.Trial
end

noncomputable section
namespace Branching.ThreeReturns.Trial
open Real Finset
open scoped Classical
variable {X D Y : Type} [Fintype D] {B : Finset X}

variable {C : Type} [Fintype C] {r : ℕ}
    (Q : Trial B D)

/-- Summing out the label gives the marginal on the observed point. -/
theorem marginal (v : X → D → X) (f : X → C) (y : X) :
    ∑ c, push B (fun x d ↦ (v x d,f x)) Q.q (y,c) = push B v Q.q y := by
  simp only [push,Prod.mk.injEq]
  rw [sum_comm]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun d _ ↦ ?_
  by_cases eq : v x d = y <;> simp [eq]

/-- For fixed word and given physical midpoint there is at most one starting point. -/
theorem incoming (v : X → D → X) (inv : ∀ d, Function.Involutive (fun x ↦ v x d))
    {a : ℝ} (nn : 0 ≤ a) (high : ∀ x ∈ B, ∀ d, Q.q x d ≤ a) (y : X) :
    push B v Q.q y ≤ Fintype.card D * a := by
  simp only [push]
  rw [sum_comm,← card_univ,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro d _
  have same (x : X) (hx : x ∈ B) :
      (if v x d = y then Q.q x d else 0) ≤ (if x = v y d then a else 0) := by
    by_cases h : v x d = y
    · have e : x = v y d := by rw [← h]; exact ((inv d) x).symm
      rw [ite_eq_left h,ite_eq_left e]
      exact high x hx d
    · rw [ite_eq_right h]; split <;> [exact nn; exact le_rfl]
  refine (sum_le_sum same).trans ?_
  rw [sum_ite_eq']
  split <;> [exact le_rfl; exact nn]

end Branching.ThreeReturns.Trial
end

noncomputable section
namespace Branching.Program.Witness.Graph
open Finset TraceBias ThreeReturns ThreeReturns.Walk ClockEntropy Real
open scoped Classical
variable {X I Q : Type} [Fintype X] [Fintype I] {G : Graph X Q}
  {p t T : ℕ} {s B : Finset (Bits X)} {v : Bits X → ℕ → Word X} {c : ℕ → Fin 3}
  {target : Bits X → Prop} {w : Fin 3 → I ↪ X}

variable {m : ℕ} (J : Bits X → Finset I) (ht : 0 < m) (size : ∀ x ∈ B, m ≤ (J x).card)

/-- These are strings whose letters all belong to the permitted sites of the start. -/
def wordsOn (J : Bits X → Finset I) (t : ℕ) (x : Bits X) := Fintype.piFinset (fun _ : Fin t ↦ J x)

omit [Fintype X] [Fintype I] in
include size in
/-- A lower bound on usable sites gives the corresponding power bound on strings. -/
theorem words_length (x : Bits X) (hx : x ∈ B) : m^t ≤ (wordsOn J t x).card := by
  simp only [wordsOn,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin]
  exact Nat.pow_le_pow_left (size x hx) t

/-- The conditional law of independent uniform draws on a set of allowed positions. -/
def uniformSteps (J : Bits X → Finset I) (ht : 0 < m) (size : ∀ x ∈ B, m ≤ (J x).card)
    (t : ℕ) := Trial.restrict (wordsOn J t) (pow_pos ht t) (words_length J size)

omit [Fintype X] in
include size ht in
/-- Independent uniform draws from free sites pay the log density ratio at every step. -/
theorem uniform_cost (ne : B.Nonempty) :
    (uniformSteps J ht size t).divergence ≤ t * log ((Fintype.card I:ℝ)/m) := by
  obtain ⟨x,hx⟩ := ne
  have np := ht.trans_le ((size x hx).trans (card_le_univ _))
  have l := Trial.restricted_cost (wordsOn J t) (words_length J size) (pow_pos ht t) ⟨x,hx⟩
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_pow,log_pow,log_pow] at l
  rw [log_div (by positivity) (by positivity),mul_sub]
  exact l

include size ht in
/-- List volume and the sampling cost bound the entropy of the visible label. -/
theorem uniform_entropy {V : ℝ} (ne : B.Nonempty) (vp : 0 < V)
    (w : I ↪ X) (f : Bits X → Finset (Bits X)) (E : Finset (Bits X × Finset (Bits X)))
    (cap : (E.card:ℝ) ≤ V)
    (land : ∀ x ∈ B, ∀ d : Fin t → I, (∀ j, d j ∈ J x) →
      (endpoint (bitStep w) d x, f x) ∈ E) :
    (uniformSteps J ht size t).conditional (midpoint (bitStep w) f) ≤
      log V - log B.card + t * log ((Fintype.card I:ℝ)/m) := by
  let U := uniformSteps J ht size t
  have am : ∀ x ∈ B, ∀ d, 0 < U.q x d → midpoint (bitStep w) f x d ∈ E := by
    intro x hx d pos
    exact land x hx d (Fintype.mem_piFinset.mp (Trial.restricted_support
      (wordsOn J t) (words_length J size) (pow_pos ht _) d pos))
  have high (y) : (∑ c, Trial.push B (midpoint (t:=t) (bitStep w) f) U.q (y,c)) ≤
      ((Fintype.card I:ℝ)/m)^t := by
    have e := U.incoming (fun x d ↦ move w d x) (fun d ↦ move_twice w d)
      (by positivity : (0:ℝ) ≤ 1 / ((m^t:ℕ):ℝ))
      (fun x hx d ↦ Trial.restricted_mass (wordsOn J t)
        (words_length J size) (pow_pos ht _) hx d) y
    rw [← U.marginal _ f,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_pow,
      mul_one_div,← div_pow] at e
    exact e
  rw [← log_pow]
  exact U.volume _ ne am cap vp high

end Branching.Program.Witness.Graph
end

noncomputable section
namespace Branching.Program.Witness.Graph
open Finset TraceBias ThreeReturns ThreeReturns.Walk ClockEntropy Real
open scoped Classical
variable {X I Q : Type} [Fintype X] [Fintype I] {G : Graph X Q}
  {p t T : ℕ} {s B : Finset (Bits X)} {v : Bits X → ℕ → Word X} {c : ℕ → Fin 3}
  {target : Bits X → Prop} {w : Fin 3 → I ↪ X}

variable {m d k : ℕ}

/-- The same coloring leaves many available sites in each pool on a large set of starts. -/
theorem free_starts (C : Bits X → ℕ → Finset X) (w : Fin 3 → I ↪ X)
    (dp : 0 < d) (np : 0 < Fintype.card I)
    (range : 4 * (3:ℝ)^d * m ≤ Fintype.card I)
    (small : 64 * ∑ x ∈ s, Color.price (Fintype.card I) (fun j : Fin k ↦ C x j) d ≤
      s.card * (d * (Fintype.card I:ℝ)^2)) :
    ∃ (c : ℕ → Fin 3) (B : Finset (Bits X)), B ⊆ s ∧ s.card ≤ 4*B.card ∧
      ∀ i, ∀ x ∈ B, m ≤ (freeSteps C k c (w i) i x).card := by
  obtain ⟨z,cap⟩ := Color.choose s (fun x (j : Fin k) ↦ C x j) w dp np range small
  let bad (i : Fin 3) := s.filter fun x ↦ (freeSteps C k (extendColor z) (w i) i x).card < m
  have cut (i) : 16 * (bad i).card ≤ 3*s.card := by simpa only [bad,admitted_eq] using cap i
  let E := univ.biUnion bad
  have sm : 16 * E.card ≤ 9 * s.card := by
    apply (Nat.mul_le_mul_left 16 (card_biUnion_le (s:=univ) (t:=bad))).trans
    rw [mul_sum]
    have a := sum_le_sum (s:=univ) (fun i _ ↦ cut i)
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at a
    omega
  refine ⟨extendColor z,s \ E,sdiff_subset,?_,?_⟩
  · have := le_card_sdiff E s; omega
  intro i x hx
  obtain ⟨mem,no⟩ := mem_sdiff.mp hx
  exact le_of_not_gt fun h ↦ no (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem,h⟩⟩)

omit [Fintype X] [Fintype I] in
/-- Group labels are counted once, even if slots of a group are interleaved. -/
theorem group_compatible {g : ℕ → ℕ} (inside : ∀ j < p, g j < k)
    (ok : G.compatible s T p (fun x ↦ v x ∘ g) (c ∘ g) (change (t:=t) w)) :
    G.compatible s T k v c (change (t:=t) w) := by
  intro y u test
  exact ok y u ⟨test.1,fun j hj ↦ test.2 (g j) (inside j hj)⟩

/-- The list volume is at least the volume of the ambient cube. -/
theorem volume_pos (s : Finset (Bits X)) (v : Bits X → ℕ → Word X)
    (C : Bits X → ℕ → Finset X) (p : ℕ) :
    2^Fintype.card X ≤ listVolume s v C p := by
  have h (z : Bits X) : 1 ≤ ∏ j : Fin p, max 1 (possible s v C z j).card :=
    Finset.one_le_prod fun _ _ ↦ le_max_left _ _
  simpa [Bits,listVolume] using sum_le_sum (s:=univ) fun z _ ↦ h z

end Branching.Program.Witness.Graph
end

noncomputable section
namespace Branching.Program.Witness.Graph
open Finset TraceBias ThreeReturns ThreeReturns.Walk ClockEntropy Real
open scoped Classical
variable {X I Q : Type} [Fintype X] [Fintype I] {G : Graph X Q}
  {p t T : ℕ} {s B : Finset (Bits X)} {v : Bits X → ℕ → Word X} {c : ℕ → Fin 3}
  {target : Bits X → Prop} {w : Fin 3 → I ↪ X}

variable {m k d : ℕ} {C : Bits X → ℕ → Finset X}

/-- On every set of good starts the posterior has a uniform estimate in
terms of the list volume and the price of sampling the admissible positions. -/
theorem list_entropy (sub : B ⊆ s) (ne : B.Nonempty)
    (v : Bits X → ℕ → Word X) (c : ℕ → Fin 3) (w : Fin 3 → I ↪ X)
    (mp : 0 < m) (size : ∀ i, ∀ x ∈ B, m ≤ (freeSteps C k c (w i) i x).card)
    (i : Fin 3) (t : ℕ) :
    let U := uniformSteps (freeSteps C k c (w i) i) mp (size i) t
    U.divergence ≤ t * log ((Fintype.card I:ℝ)/m) ∧
    U.conditional (midpoint (bitStep (w i)) (visible s v c k i)) ≤
      log (listVolume s v C k) - log B.card + t * log ((Fintype.card I:ℝ)/m) := by
  obtain ⟨E,cap,land⟩ := list_capacity s v C k c (w i) i t
  have vp : 0 < listVolume s v C k := (show 0 < 2^Fintype.card X by positivity).trans_le
    (volume_pos s v C k)
  exact ⟨uniform_cost _ mp (size i) ne,
    uniform_entropy _ mp (size i) ne (by exact_mod_cast vp) _ _ E (by exact_mod_cast cap)
      (fun x hx ↦ land x (sub hx))⟩

/-- Extract a pool with a large posterior and bound the same entropy by the
list estimate. There is no maximum over midpoints on the lower side. -/
theorem pool_entropy (sub : B ⊆ s) (ne : B.Nonempty)
    (v : Bits X → ℕ → Word X) (c : ℕ → Fin 3) (w : Fin 3 → I ↪ X)
    (mp : 0 < m) (size : ∀ i, ∀ x ∈ B, m ≤ (freeSteps C k c (w i) i x).card)
    {l : ℝ}
    (low : l ≤ expenditure s v c k w
      (fun i ↦ uniformSteps (freeSteps C k c (w i) i) mp (size i) t)) :
    ∃ i, let U := uniformSteps (freeSteps C k c (w i) i) mp (size i) t
         let h := U.conditional (midpoint (bitStep (w i)) (visible s v c k i))
         l / 3 - 2 * t * log ((Fintype.card I:ℝ)/m) ≤ h ∧
         h ≤ log (listVolume s v C k) - log B.card + t * log ((Fintype.card I:ℝ)/m) := by
  let U (i) := uniformSteps (freeSteps C k c (w i) i) mp (size i) t
  let f (i) := price (bitStep (w i)) (visible s v c k i) (U i)
  have big : ∃ i, l/3 ≤ f i := by
    by_contra! no
    have u := sum_lt_sum_of_nonempty (univ_nonempty (α:=Fin 3)) (fun i _ ↦ no i)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at u
    push_cast at u
    change l ≤ ∑ i, f i at low
    linarith
  obtain ⟨i,hi⟩ := big
  obtain ⟨kl,h⟩ := list_entropy sub ne v c w mp size i t
  refine ⟨i,?_,h⟩
  unfold f price U at hi
  linarith only [hi,kl]

end Branching.Program.Witness.Graph
end

noncomputable section
namespace Branching.Program.SuperlinearTime
open Finset Real TraceBias ThreeReturns ThreeReturns.Walk Family.Canonical
open Witness Witness.Graph ClockEntropy
open scoped Classical
variable {N p t n D T : ℕ} {Q : Type} {G : Graph (Fin N) Q}
  {A B L : Finset (Bits (Fin N))} {b : Bool} {S : ℝ}

variable {m d k : ℕ}

/-- Entropy of the visible tuple in a real first-half experiment, averaged over its
actual midpoints. The same starts, coloring and permitted steps are used throughout. -/
def midpointCost {X I : Type} [Fintype X] [Fintype I] {B : Finset (Bits X)}
    (A : Finset (Bits X)) (v : Bits X → ℕ → Word X) (k : ℕ) (c : ℕ → Fin 3)
    (w : Fin 3 → I ↪ X) (i : Fin 3) (U : Trial B (Fin t → I)) :=
  U.conditional (midpoint (bitStep (w i)) (visible A v c k i))

/-- This compares the required and available information in one pool of a common coloring. -/
def freeInformation (A : Finset (W N)) (v : W N → ℕ → Word (Fin N))
    (C : W N → ℕ → Finset (Fin N)) (k m t : ℕ) (j : ℝ) : Prop :=
  ∃ (c : ℕ → Fin 3) (B : Finset (W N)), B ⊆ A ∧ B.Nonempty ∧ A.card ≤ 4 * B.card ∧
  ∃ (mp : 0 < m)
    (size : ∀ i, ∀ x ∈ B, m ≤ (freeSteps C k c (threePools N i) i x).card) (i : Fin 3),
    let U := uniformSteps (freeSteps C k c (threePools N i) i) mp (size i) t
    let h := midpointCost A v k c (threePools N) i U
    let e := log (((N/5:ℕ):ℝ)/m)
    (t:ℝ) * (j/12 - 18 - 2*e) ≤ h ∧
      h ≤ log (listVolume A v C k) - log B.card + t*e

/-- Retaining a quarter of the starts adds at most two bits of deficit. -/
theorem quarter_loss (ne : A.Nonempty) (nb : B.Nonempty) (big : A.card ≤ 4*B.card) :
    deficit N B.card ≤ deficit N A.card + 2 := by
  have a : (0:ℝ) < B.card := by exact_mod_cast nb.card_pos
  have l := logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (by exact_mod_cast ne.card_pos : (0:ℝ) < A.card)
    (show (A.card:ℝ) ≤ 2^2 * B.card by norm_num;exact_mod_cast big)
  rw [logb_mul (by norm_num) a.ne',logb_pow] at l
  norm_num at l
  unfold deficit
  linarith

/-- The support moments give a coloring and a pool with both information estimates. -/
theorem free_information {a j : ℝ} (hn : 5 ≤ N) (hd : D ≤ N)
    (ne : A.Nonempty) (pos : ∀ x ∈ A, quartic N x = b)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D))
    (cost : deficit N A.card + 2 ≤ a) (hj : 4 ≤ j) (js : a * exp j ≤ D)
    (C : W N → ℕ → Finset (Fin N)) (v : W N → ℕ → Word (Fin N))
    (ok : ∀ c, G.compatible A T k v c (change (t:=⌈a⌉₊) (threePools N)))
    (dp : 0 < d) (mp : 0 < m)
    (range : 4 * (3:ℝ)^d * m ≤ ((N/5:ℕ):ℝ))
    (small : 64 * ∑ x ∈ A, Color.price (N/5) (fun l : Fin k ↦ C x l) d ≤
      A.card * (d * ((N/5:ℕ):ℝ)^2)) :
    freeInformation A v C k m ⌈a⌉₊ j := by
  have ap : 1 ≤ a := by linarith [deficit_nonneg A ne]
  obtain ⟨ht,tn,step⟩ := steps_at hd ap hj js
  obtain ⟨c,B,sub,big,size⟩ := free_starts (s:=A) (k:=k) (m:=m) C (threePools N) dp
    (by rw [Fintype.card_fin];omega) (by rw [Fintype.card_fin]; exact range)
        (by rw [Fintype.card_fin];exact small)
  have nb : B.Nonempty := card_pos.mp (by have := ne.card_pos; omega)
  have cap := (quarter_loss ne nb big).trans (cost.trans (Nat.le_ceil a))
  let U (i) := uniformSteps (freeSteps C k c (threePools N i) i) mp (size i) ⌈a⌉₊
  have l := per_step hn hd ht cap step (midpoint_bound hn ht tn err sub nb
    (fun x hx ↦ pos x (sub hx)) v c (ok c) U)
  obtain ⟨i,lo,hi⟩ := pool_entropy (k:=k) (t:=⌈a⌉₊) (m:=m)
      (C:=C) sub nb v c (threePools N) mp size l
  rw [Fintype.card_fin] at lo hi
  refine ⟨c,B,sub,nb,big,mp,size,i,?_,hi⟩
  refine le_trans ?_ lo
  linarith only [Nat.cast_nonneg (α:=ℝ) ⌈a⌉₊]

end Branching.Program.SuperlinearTime
end

noncomputable section
namespace Branching.Program.SuperlinearTime
open Finset Real TraceBias ThreeReturns ThreeReturns.Walk Family.Canonical
open Witness Witness.Graph ClockEntropy
open scoped Classical
variable {N p t n D T : ℕ} {Q : Type} {G : Graph (Fin N) Q}
  {A B L : Finset (Bits (Fin N))} {b : Bool} {S : ℝ}

variable {k m : ℕ}

/-- Log volume relative to the actual class, in nats. -/
def volumeCharge (A : Finset (W N)) (v : W N → ℕ → Word (Fin N))
    (C : W N → ℕ → Finset (Fin N)) (k : ℕ) :=
  log (listVolume A v C k) - log A.card

/-- The volume charge is nonnegative and controls half the bit deficit. -/
theorem charge_nonneg (ne : A.Nonempty) (v : W N → ℕ → Word (Fin N))
    (C : W N → ℕ → Finset (Fin N)) (k : ℕ) :
    0 ≤ volumeCharge A v C k ∧ deficit N A.card ≤ 2 * volumeCharge A v C k := by
  have sz : Fintype.card (Bits (Fin N)) ≤ listVolume A v C k := by
    simpa [Bits] using volume_pos A v C k
  have l := log_le_log
    (show (0:ℝ) < Fintype.card (Bits (Fin N)) by positivity)
    (show (Fintype.card (Bits (Fin N)):ℝ) ≤ listVolume A v C k by exact_mod_cast sz)
  have h := mul_le_mul_of_nonneg_left half_log_two (deficit_nonneg A ne)
  have e := deficit_nat A
  unfold volumeCharge
  constructor <;> linarith only [h,l,e,deficit_nonneg A ne]

/-- The midpoint entropy lower bound forces a log volume cost. -/
theorem charge_high {v : W N → ℕ → Word (Fin N)}
    {C : W N → ℕ → Finset (Fin N)} {t : ℕ} {j : ℝ}
    (ne : A.Nonempty) (law : freeInformation A v C k m t j) :
    (t:ℝ) * (j/12 - 18 - 3 * log (((N/5:ℕ):ℝ)/m)) ≤ volumeCharge A v C k + 2 := by
  obtain ⟨c,B,sub,nb,big,mp,size,i,lo,hi⟩ := law
  have l := log_le_log (by exact_mod_cast ne.card_pos : (0:ℝ) < A.card)
    (by exact_mod_cast big : (A.card:ℝ) ≤ 4 * B.card)
  rw [log_mul (by norm_num) (by exact_mod_cast nb.card_pos.ne')] at l
  have f : log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
    push_cast
    linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  unfold volumeCharge
  linarith only [lo.trans hi,l,f]

/-- Enough free sites to sample with replacement at linear logarithmic price. -/
theorem free_scale {d : ℕ} (dp : 0 < d) (np : exp (10*d) ≤ (n:ℝ)) :
    ∃ m : ℕ, 0 < m ∧ 4 * (3:ℝ)^d * m ≤ n ∧ log ((n:ℝ)/m) ≤ 5*d := by
  have rp : (1:ℝ) ≤ d := by exact_mod_cast dp
  have ep : 0 < (n:ℝ) := (exp_pos _).trans_le np
  have base : 8 * (3:ℝ)^d ≤ exp (5*d) := by
    have h : log 8 ≤ 3 := by
      rw [show (8:ℝ) = 2^3 by norm_num, log_pow]
      push_cast
      linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
    rw [← log_le_log_iff (by positivity) (exp_pos _), log_exp, log_mul (by norm_num)
      (by positivity),log_pow]
    linarith only [rp,h,mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
      (by norm_num : (0:ℝ) < 3)) (Nat.cast_nonneg (α:=ℝ) d)]
  let m := ⌈(n:ℝ) / (8*3^d)⌉₊
  have mp : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have na := base.trans ((exp_le_exp.mpr (show (5:ℝ)*d ≤ 10*d by linarith)).trans np)
  have lower : (n:ℝ) ≤ m * (8*3^d : ℝ) := (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  have upper : (m:ℝ) ≤ (n:ℝ)/(8*3^d) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  refine ⟨m,mp,?_,?_⟩
  · rw [← sub_le_iff_le_add,le_div_iff₀ (by positivity)] at upper
    linarith only [upper,na]
  rw [← log_exp ((5:ℝ)*d)]
  exact log_le_log (by positivity) ((div_le_iff₀ (by positivity)).mpr
    (by rw [mul_comm]; exact lower.trans (mul_le_mul_of_nonneg_left base (by positivity))))

end Branching.Program.SuperlinearTime
end

noncomputable section
namespace Branching.Program.SuperlinearTime
open Finset Real TraceBias ThreeReturns ThreeReturns.Walk Family.Canonical
open Witness Witness.Graph ClockEntropy
open scoped Classical
variable {N p t n D T : ℕ} {Q : Type} {G : Graph (Fin N) Q}
  {A B L : Finset (Bits (Fin N))} {b : Bool} {S : ℝ}

variable {k m d : ℕ}

/-- The two normalized support moments use the original, unconditioned class. -/
def loadMoment (A : Finset (W N)) (C : W N → ℕ → Finset (Fin N)) (k r : ℕ) :=
  (∑ x ∈ A, ∑ j : Fin k, ((C x j).card:ℝ)^r) / (A.card * ((N/5:ℕ):ℝ)^r)

/-- The first two normalized moments control the exceptional sites and the coloring variance. -/
theorem two_moments (ne : A.Nonempty) (hn : 5 ≤ N) (C : W N → ℕ → Finset (Fin N))
    (dp : 0 < d) (first : 128 * loadMoment A C k 1 ≤ d)
    (second : loadMoment A C k 2 ≤ exp (-(12*d))) :
    64 * ∑ x ∈ A, Color.price (N/5) (fun l : Fin k ↦ C x l) d ≤
      A.card * (d * ((N/5:ℕ):ℝ)^2) := by
  have bp : (0:ℝ) < A.card := by exact_mod_cast ne.card_pos
  have np : (0:ℝ) < ((N/5:ℕ):ℝ) := by exact_mod_cast (show 0 < N/5 by omega)
  have l : 128 * ((3:ℝ)^d)^2 * exp (-(12*d)) ≤ 1 := by
    rw [exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _)]
    apply (log_le_log_iff (by positivity) (exp_pos _)).mp
    rw [log_mul (by norm_num) (by positivity),log_pow,log_pow,log_exp]
    have h : log 128 ≤ 7 := by
      rw [show (128:ℝ) = 2^7 by norm_num,log_pow]
      push_cast
      linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
    push_cast
    linarith only [h,show (1:ℝ) ≤ d by exact_mod_cast dp,mul_le_mul_of_nonneg_left
      (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)) (Nat.cast_nonneg (α:=ℝ) d)]
  have low := (mul_le_mul_of_nonneg_left second (show 0 ≤ 128 * ((3:ℝ)^d)^2 by positivity)).trans l
  simp only [loadMoment,pow_one,← mul_div_assoc,div_le_iff₀ (by positivity : 0 < (A.card:ℝ) *
    ((N/5:ℕ):ℝ))] at first
  rw [loadMoment,← mul_div_assoc,div_le_iff₀ (by positivity)] at low
  simp only [Color.price,sum_add_distrib,← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left first np.le,
    mul_le_mul_of_nonneg_left low (Nat.cast_nonneg (α:=ℝ) d)]

/-- A bound at logarithmic resolution. Here V counts listed tuples over all
midpoints and the logarithmic volume charge is log(V/|A|). -/
theorem list_tradeoff (ne : A.Nonempty) (hn : 5 ≤ N) (hd : D ≤ N)
    (pos : ∀ x ∈ A, quartic N x = b)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D))
    (C : W N → ℕ → Finset (Fin N)) (v : W N → ℕ → Word (Fin N))
    (ok : ∀ t c, G.compatible A T k v c (change (t:=t) (threePools N)))
    (dp : 0 < d) (first : 128 * loadMoment A C k 1 ≤ d)
    (second : loadMoment A C k 2 ≤ exp (-(12*d))) :
    (D:ℝ) < (2 + 2 * volumeCharge A v C k) * exp (432*d) := by
  by_contra! h
  obtain ⟨nn,le⟩ := charge_nonneg ne v C k
  have dp' : (1:ℝ) ≤ d := by exact_mod_cast dp
  have np : exp (10*d) ≤ ((N/5:ℕ):ℝ) := by
    have dn : (D:ℝ) ≤ 9*((N/5:ℕ):ℝ) := by exact_mod_cast (show D ≤ 9*(N/5) by omega)
    have h' : 9 * exp (10*d) ≤ exp (432*d) := by
      rw [show (432:ℝ)*d = 422*d+10*d by ring,exp_add]
      exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp ((422:ℝ)*d)]) (exp_pos _).le
    linarith only [dn,h,h',mul_nonneg nn (exp_pos ((432:ℝ)*d)).le,exp_pos ((432:ℝ)*d)]
  obtain ⟨m,mp,sz,small⟩ := free_scale dp np
  have f := free_information hn hd ne pos err (by linarith only [le] :
    deficit N A.card + 2 ≤ 2 + 2 * volumeCharge A v C k) (by linarith : (4:ℝ) ≤ 432*d)
    h C v (ok _) dp mp sz (two_moments ne hn C dp first second)
  have cost := charge_high ne f
  have sl : 2 ≤ (432:ℝ)*d/12-18-3*log (((N/5:ℕ):ℝ)/m) := by linarith
  have vol := Nat.le_ceil (2 + 2 * volumeCharge A v C k)
  linarith only [cost,vol,nn,mul_le_mul_of_nonneg_left sl
    (Nat.cast_nonneg (α:=ℝ) ⌈2 + 2 * volumeCharge A v C k⌉₊)]

end Branching.Program.SuperlinearTime
end

noncomputable section
namespace Branching.Program.SuperlinearTime
open Finset Real TraceBias ThreeReturns ThreeReturns.Walk Family.Canonical
open Witness Witness.Graph ClockEntropy
open scoped Classical
variable {N p t n D T : ℕ} {Q : Type} {G : Graph (Fin N) Q}
  {A B L : Finset (Bits (Fin N))} {b : Bool} {S : ℝ}

variable {k : ℕ}

/-- Arbitrary mixed-reachability labels are allowed. The assignment to groups,
their supports, and their labels come after the choice of the endpoint class. -/
theorem endpoint_tradeoff [Fintype Q] (ne : L.Nonempty) (hp : 0 < p)
    (hn : 5 ≤ N) (hd : D ≤ N) (ok : ∀ x ∈ L, quartic N x = b ∧ G.Short T x)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D)) :
    ∃ P : Partition G L T p, L.card ≤ Fintype.card Q ^ p * P.domain.card ∧
    ∀ (k : ℕ) (g : ℕ → ℕ) (C : W N → ℕ → Finset (Fin N)) (v : W N → ℕ → Word (Fin N)),
    (∀ j < p, g j < k) →
    (∀ t c, (fun x ↦ v x ∘ g) = P.word ∨ G.mixed P.domain (fun x ↦ v x ∘ g) (c ∘ g)
      (change (t:=t) (threePools N)) G.source P.lengths P.endpoints) →
    ∀ d : ℕ, 0 < d → 128 * loadMoment P.domain C k 1 ≤ d →
    loadMoment P.domain C k 2 ≤ exp (-(12*d)) →
    (D:ℝ) < (2 + 2 * volumeCharge P.domain v C k) * exp (432*d) := by
  obtain ⟨P,sz⟩ := partition_size ne (fun x hx ↦ (ok x hx).2) hp
  refine ⟨P,sz,?_⟩
  intro k g C v inside rel d dp h q
  exact list_tradeoff P.nonempty hn hd (fun x hx ↦ (ok x (P.sub hx)).1) err C v
    (fun t c ↦ group_compatible inside (partition_compatible P (rel t c))) dp h q

/-- The logarithmic number of distinct fitting words above one per slot. -/
def matchingCharge (A : Finset (W N)) (v : W N → ℕ → Word (Fin N)) (p : ℕ) :=
  log (matchVolume A v p) - N * log 2

/-- For the original supports the charge is log matching volume plus the endpoint deficit. -/
theorem matching_identity (P : Partition G L T p) :
    volumeCharge P.domain P.word P.tested p = matchingCharge P.domain P.word p +
      deficit N P.domain.card * log 2 := by
  have h : Fintype.card (Bits (Fin N)) = 2^N := by simp [Bits]
  rw [volumeCharge,matchingCharge,P.matching_volume,deficit_nat,h,Nat.cast_pow,
    Nat.cast_ofNat,log_pow]
  ring

end Branching.Program.SuperlinearTime
end

noncomputable section
namespace Branching.Program.SuperlinearTime
open Finset Real TraceBias ThreeReturns ThreeReturns.Walk Family.Canonical
open Witness Witness.Graph ClockEntropy
open scoped Classical
variable {N p t n D T : ℕ} {Q : Type} {G : Graph (Fin N) Q}
  {A B L : Finset (Bits (Fin N))} {b : Bool} {S : ℝ}

variable {d : ℕ}

/-- A single exponential number of slots suffices for the second moment. -/
theorem support_margin (dp : 0 < d) :
    256 * ((3:ℝ)^d)^2 * d^2 ≤ exp (16*d) := by
  have ep : (0:ℝ) < d := by positivity
  have a : log 256 ≤ 8 := by
    rw [show (256:ℝ) = 2^8 by norm_num,log_pow]
    push_cast
    linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  refine (log_le_log_iff (by positivity) (exp_pos _)).mp ?_
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow,log_exp]
  push_cast
  linarith only [a,show (1:ℝ) ≤ d by exact_mod_cast dp,log_le_sub_one_of_pos ep,
    mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)) ep.le]

/-- The capacity bound makes the word coloring cost small at the chosen scale. -/
theorem word_price (dp : 0 < d) (time : 128 * (T:ℝ) ≤ d * (n:ℝ))
    (big : exp (16*d) ≤ (p:ℝ)) (fit : p ≤ n) :
    64 * ((n:ℝ)*T + d * (3^d)^2 * (((T+p-1)/p:ℕ):ℝ) * T) ≤ d * (n:ℝ)^2 := by
  have pp : 0 < p := by exact_mod_cast ((exp_pos _).trans_le big)
  have upper : (((T+p-1)/p:ℕ):ℝ) * p ≤ 2*d*(n:ℝ) := by
    have s : (((T+p-1)/p:ℕ):ℝ) * p ≤ T+(p:ℝ) := by
      exact_mod_cast (Nat.div_mul_le_self (T+p-1) p).trans (Nat.sub_le _ _)
    have h := le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) n)
      (show (1:ℝ) ≤ d by exact_mod_cast dp)
    linarith [show (p:ℝ) ≤ n by exact_mod_cast fit]
  have cap : 128 * ((3:ℝ)^d)^2 * (((T+p-1)/p:ℕ):ℝ) * T ≤ (n:ℝ)^2 := by
    apply le_of_mul_le_mul_right _ (by exact_mod_cast pp : (0:ℝ) < p)
    have hT : (T:ℝ) ≤ d * (n:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) T]
    have v := mul_le_mul upper hT (by positivity) (by positivity)
    linarith only [mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ 128 * ((3:ℝ)^d)^2),
      mul_le_mul_of_nonneg_right ((support_margin dp).trans big) (_root_.sq_nonneg (n:ℝ))]
  linarith only [mul_le_mul_of_nonneg_left time (Nat.cast_nonneg (α:=ℝ) n),
    mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg (α:=ℝ) d)]

/-- The selected words meet the two moment estimates needed to find free sites. -/
theorem word_moments (P : Partition G L T p)
    (dp : 0 < d) (time : 128 * (T:ℝ) ≤ d * ((N/5:ℕ):ℝ))
    (big : exp (16*d) ≤ (p:ℝ)) (fit : p ≤ N/5) :
    64 * ∑ x ∈ P.domain, Color.price (N/5) (fun l : Fin p ↦ P.tested x l) d ≤
      P.domain.card * (d * ((N/5:ℕ):ℝ)^2) := by
  have u := sum_le_sum (s:=P.domain) fun x hx ↦ P.moments hx (N/5) d
  rw [sum_const,nsmul_eq_mul] at u
  linarith only [u,mul_le_mul_of_nonneg_left (word_price dp time big fit)
    (Nat.cast_nonneg (α:=ℝ) P.domain.card)]

end Branching.Program.SuperlinearTime
end

noncomputable section
namespace Branching.Program.SuperlinearTime
open Finset Real TraceBias ThreeReturns ThreeReturns.Walk Family.Canonical
open Witness Witness.Graph ClockEntropy
open scoped Classical
variable {N p t n D T : ℕ} {Q : Type} {G : Graph (Fin N) Q}
  {A B L : Finset (Bits (Fin N))} {b : Bool} {S : ℝ}

variable {d : ℕ}

/-- The space count pays for the deficit of the chosen endpoint class. -/
theorem record_cost [Fintype Q] (P : Partition G L T p) (ne : L.Nonempty) (hp : 0 < p)
    (size : L.card ≤ Fintype.card Q ^ p * P.domain.card)
    (space : (Fintype.card Q:ℝ) ≤ (2:ℝ)^S) :
    deficit N P.domain.card + 2 ≤ p * (S + deficit N L.card + 2) := by
  have cost := endpoint_loss ne P space size
  linarith only [cost,le_mul_of_one_le_left
    (show 0 ≤ deficit N L.card + 2 by linarith [deficit_nonneg L ne])
    (show (1:ℝ) ≤ p by exact_mod_cast hp)]

/-- The ratio hypothesis leaves room for the slots and the required exponential scale. -/
theorem radius {u : ℝ} (hd : D ≤ N)
    (room : (p:ℝ) * exp 4 ≤ D) (big : exp (16*u) ≤ (p:ℝ)) (up : 0 < u) :
    0 < p ∧ p ≤ N/5 ∧ exp (10*u) ≤ ((N/5:ℕ):ℝ) := by
  have pp : 0 < p := by exact_mod_cast ((exp_pos _).trans_le big)
  have fit : p ≤ N/5 := by
    apply (Nat.le_div_iff_mul_le (by norm_num)).mpr
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp 4) (Nat.cast_nonneg (α:=ℝ) p)
    exact_mod_cast (show (p:ℝ)*5 ≤ N by
        linarith only [h,room,(show (D:ℝ) ≤ N by exact_mod_cast hd)])
  exact ⟨pp,fit,(exp_le_exp.mpr (by linarith)).trans (big.trans (by exact_mod_cast fit))⟩

/-- For the original words, no moment or incidence assumption is made on the program. -/
theorem word_posterior [Fintype Q] {j : ℝ} (hn : 5 ≤ N) (hd : D ≤ N)
    (ne : L.Nonempty) (ok : ∀ x ∈ L, quartic N x = b ∧ G.Short T x)
    (space : (Fintype.card Q:ℝ) ≤ (2:ℝ)^S)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D))
    (dp : 0 < d) (time : 128 * (T:ℝ) ≤ d * ((N/5:ℕ):ℝ))
    (big : exp (16*d) ≤ (p:ℝ)) (hj : 4 ≤ j) (room : p * exp j ≤ budgetRatio N D S L.card)
    (P : Partition G L T p) (size : L.card ≤ Fintype.card Q ^ p * P.domain.card) :
    ∃ m : ℕ, 0 < m ∧ log (((N/5:ℕ):ℝ)/m) ≤ 5*d ∧
       freeInformation P.domain P.word P.tested p m ⌈p * (S + deficit N L.card + 2)⌉₊ j := by
  have sp := nonnegativeSpace G space
  have hd' := deficit_nonneg L ne
  have live : 1 ≤ S + deficit N L.card + 2 := by linarith
  have hi := (le_div_iff₀ (show 0 < S + deficit N L.card + 2 by linarith)).mp room
  have spare : (p:ℝ) * exp 4 ≤ D := (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hj)
    (Nat.cast_nonneg (α:=ℝ) p)).trans ((le_mul_of_one_le_right (by positivity) live).trans hi)
  obtain ⟨pp,fit,np⟩ := radius hd spare big (by positivity)
  obtain ⟨m,mp,sz,small⟩ := free_scale dp np
  refine ⟨m,mp,small,free_information hn hd P.nonempty
    (fun x hx ↦ (ok x (P.sub hx)).1) err (record_cost P ne pp size space) hj ?_ _ _
      (fun _ ↦ partition_compatible P (Or.inl rfl)) dp mp sz (word_moments P dp time big fit)⟩
  linarith only [hi]

end Branching.Program.SuperlinearTime
end

noncomputable section
namespace Branching.Program.SuperlinearTime
open Finset Real TraceBias ThreeReturns ThreeReturns.Walk Family.Canonical
open Witness Witness.Graph ClockEntropy
open scoped Classical
variable {N p t n D T : ℕ} {Q : Type} {G : Graph (Fin N) Q}
  {A B L : Finset (Bits (Fin N))} {b : Bool} {S : ℝ}

variable {d : ℕ}

/-- The nonnegative exponent of the average product of the matching-word
counts is large for every slot count in the indicated interval. -/
theorem words_necessary [Fintype Q] (hn : 5 ≤ N) (hd : D ≤ N)
    (ne : L.Nonempty) (ok : ∀ x ∈ L, quartic N x = b ∧ G.Short T x)
    (space : (Fintype.card Q:ℝ) ≤ (2:ℝ)^S)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D))
    (dp : 0 < d) (time : 128 * (T:ℝ) ≤ d * ((N/5:ℕ):ℝ))
    (big : exp (16*d) ≤ (p:ℝ)) (room : p * exp (432*d) ≤ budgetRatio N D S L.card)
    (P : Partition G L T p) (size : L.card ≤ Fintype.card Q ^ p * P.domain.card) :
      (D:ℝ) * exp (-(432*d)) ≤ matchingCharge P.domain P.word p := by
  let a := (D:ℝ) / exp (432*d)
  have pd : (1:ℝ) ≤ d := by exact_mod_cast dp
  have sp := nonnegativeSpace G space
  have hd' := deficit_nonneg L ne
  have live : 1 ≤ S + deficit N L.card + 2 := by linarith
  have hi := (le_div_iff₀ (show 0 < S + deficit N L.card + 2 by linarith)).mp room
  have hj : (4:ℝ) ≤ 432*d := by linarith
  have spare : (p:ℝ) * exp 4 ≤ D := (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hj)
    (Nat.cast_nonneg (α:=ℝ) p)).trans ((le_mul_of_one_le_right (by positivity) live).trans hi)
  obtain ⟨pp,fit,np⟩ := radius hd spare big (by positivity)
  obtain ⟨m,mp,sz,small⟩ := free_scale dp np
  have loss : deficit N P.domain.card + 2 ≤ a := by
    refine (record_cost P ne pp size space).trans ((le_div_iff₀ (exp_pos _)).mpr ?_)
    linarith only [hi]
  have eq : a * exp (432*d) ≤ D := le_of_eq (div_mul_cancel₀ _ (exp_pos _).ne')
  have law := free_information hn hd P.nonempty (fun x hx ↦ (ok x (P.sub hx)).1) err
    loss hj eq P.tested P.word (fun _ ↦ partition_compatible P (Or.inl rfl))
    dp mp sz (word_moments P dp time big fit)
  have high := charge_high P.nonempty law
  rw [matching_identity] at high
  rw [exp_neg,← div_eq_mul_inv]
  change a ≤ _
  have sl : 2 ≤ (432:ℝ)*d/12-18-3*log (((N/5:ℕ):ℝ)/m) := by linarith
  linarith only [high,loss,Nat.le_ceil a,mul_le_mul_of_nonneg_left sl
    (Nat.cast_nonneg (α:=ℝ) ⌈a⌉₊),mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)) (deficit_nonneg P.domain P.nonempty)]

end Branching.Program.SuperlinearTime
end
