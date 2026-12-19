import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Averaging the hit estimates in the continuous disclosure argument

This standalone check needs only Mathlib. It isolates the step from the
conditional probability estimates to the normalized entropy recurrence.
An index represents a history, one retained bit and one symbol.
The final sections isolate distance extraction and the two clock laws.
-/
noncomputable section
namespace Disclosure
open Real Finset

def binary (q : ℝ) := -q*logb 2 q - (1-q)*logb 2 (1-q)

private theorem log_piece {q : ℝ} (p : 0 ≤ q) : -q*log q ≤ 1-q := by
  rcases p.eq_or_lt with h|h
  · subst q; simp
  have a := log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [log_inv] at a
  have b := mul_le_mul_of_nonneg_left a h.le
  rw [mul_sub,mul_inv_cancel₀ h.ne'] at b
  linarith

theorem entropy_sqrt {q : ℝ} (h : 0 ≤ q) (u : q ≤ 1) :
    binary q ≤ 2/log 2 * √q := by
  have l := log_pos (show (1:ℝ) < 2 by norm_num)
  have m := log_piece (sub_nonneg.mpr u)
  have v := log_piece (sqrt_nonneg q)
  rw [log_sqrt h] at v
  have z := mul_le_mul_of_nonneg_left v (sqrt_nonneg q)
  have w : -q*log q/2 ≤ √q-q := by
    convert z using 1
    · rw [show -q * log q = -(√q * √q) * log q by rw [mul_self_sqrt h]]
      ring
    · rw [mul_sub,mul_self_sqrt h]; ring
  unfold binary logb
  field_simp
  linarith

/-- p is the probability of a charged literal, u bounds the contribution
of heavy coordinates missed so far, and r is the light-coordinate rate hr. -/
theorem symbol {p u q r c ε : ℝ} (p0 : 0 ≤ p) (pq : p ≤ q) (q1 : q ≤ 1)
    (u0 : 0 ≤ u) (uq : u ≤ q) (r0 : 0 ≤ r)
    (hit : p ≤ r*q + u) (err : |q*c - binary q| ≤ ε) :
    p*c ≤ r*binary q + 2/log 2*√u + ε := by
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
  have z : u*√q ≤ q*√u := by
    have w := mul_le_mul_of_nonneg_left (sqrt_le_sqrt uq)
      (show 0 ≤ √u*√q by positivity)
    rw [mul_right_comm (√u) (√q) (√u),mul_self_sqrt u0,
      mul_assoc (√u) (√q) (√q),mul_self_sqrt h.le] at w
    linarith
  have b : u*binary q ≤ q*(2/log 2*√u) := by
    apply le_trans (mul_le_mul_of_nonneg_left (entropy_sqrt h.le q1) u0)
    linarith [mul_le_mul_of_nonneg_left z (show 0 ≤ 2/log 2 by positivity)]
  apply (mul_le_mul_iff_right₀ h).mp
  linarith [mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) err) p0,
    mul_le_mul_of_nonneg_right pq ep,mul_le_mul_of_nonneg_right hit a]

/-- The square-root loss after removing conditioning. The mass of indices
counts two possible symbols per retained bit. -/
theorem average {I : Type} (s : Finset I) (w u : I → ℝ) {n z : ℝ}
    (avg : (∑ i ∈ s, w i) ≤ 2*n)
    (miss : (∑ i ∈ s, w i*u i) ≤ n*exp (-z))
    (w0 : ∀ i ∈ s, 0 ≤ w i) (u0 : ∀ i ∈ s, 0 ≤ u i) :
    (∑ i ∈ s, w i*√(u i)) ≤ 3/2*n*exp (-z/2) := by
  let t := exp (-z/2)
  have tp : 0 < t := exp_pos _
  have te : t*t = exp (-z) := by unfold t; rw [← exp_add]; congr 1; ring
  have a : ∀ i ∈ s, 2*t*(w i*√(u i)) ≤ w i*(t*t) + w i*u i := by
    intro i hi
    have b := sq_nonneg (t-√(u i))
    rw [sub_sq,Real.sq_sqrt (u0 i hi)] at b
    linarith [mul_le_mul_of_nonneg_left b (w0 i hi)]
  have b := sum_le_sum a
  rw [← mul_sum,sum_add_distrib,← sum_mul] at b
  change _ ≤ 3/2*n*t
  apply (mul_le_mul_iff_right₀ tp).mp
  rw [← te] at miss
  linarith [mul_le_mul_of_nonneg_right avg (show 0 ≤ t*t by positivity)]

/-- The one-step inequality with all error terms retained. The hypotheses
are the conditional hit bounds, marginal entropy sum, unconditional miss
estimate, weighted cost approximation and conditional entropy inequality.
There is no independence assumption on hits conditional on old labels. -/
theorem step {I : Type} (s : Finset I) (w u q p c : I → ℝ)
    {n r z ε α f g next : ℝ} (hn : 0 < n) (r0 : 0 ≤ r) (e0 : 0 ≤ ε)
    (w0 : ∀ i ∈ s, 0 ≤ w i) (u0 : ∀ i ∈ s, 0 ≤ u i)
    (p0 : ∀ i ∈ s, 0 ≤ p i) (pq : ∀ i ∈ s, p i ≤ q i)
    (q1 : ∀ i ∈ s, q i ≤ 1) (uq : ∀ i ∈ s, u i ≤ q i)
    (hit : ∀ i ∈ s, p i ≤ r*q i + u i)
    (err : ∀ i ∈ s, |q i*c i - binary (q i)| ≤ ε)
    (avg : (∑ i ∈ s, w i) ≤ 2*n)
    (miss : (∑ i ∈ s, w i*u i) ≤ n*exp (-z))
    (ent : (∑ i ∈ s, w i*binary (q i)) ≤ 2*n*(f+g))
    (cost : n*(f-next) ≤ α/(1-α)*(n*g) + ∑ i ∈ s, w i*(p i*c i)) :
    (1-2*r)*f - 3/log 2*exp (-z/2) - (2*r + α/(1-α))*g - 2*ε ≤ next := by
  have h := average s w u avg miss w0 u0
  have b : ∀ i ∈ s, w i*(p i*c i) ≤ r*(w i*binary (q i)) +
      2/log 2*(w i*√(u i)) + ε*w i := by
    intro i hi
    have a := symbol (p0 i hi) (pq i hi) (q1 i hi) (u0 i hi) (uq i hi) r0
      (hit i hi) (err i hi)
    linarith [mul_le_mul_of_nonneg_left a (w0 i hi)]
  have v := sum_le_sum b
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at v
  have l := log_pos (show (1:ℝ) < 2 by norm_num)
  apply (mul_le_mul_iff_right₀ hn).mp
  rw [show 3/log 2 = 2/log 2 * (3/2) by ring]
  linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ 2/log 2 by positivity),
    mul_le_mul_of_nonneg_left avg e0,mul_le_mul_of_nonneg_left ent r0]

#print axioms entropy_sqrt
#print axioms symbol
#print axioms average
#print axioms step

/-- Jensen for the logarithm of a class size, after setting it to zero
on the discarded event. Logarithms here use natural units. -/
theorem jensen {I : Type} (s : Finset I) (w M : I → ℝ) {a : ℝ}
    (w0 : ∀ i ∈ s, 0 ≤ w i) (w1 : ∑ i ∈ s, w i = 1)
    (p : ∀ i ∈ s, 0 < M i) (h : a ≤ ∑ i ∈ s, w i * log (M i)) :
    exp a ≤ ∑ i ∈ s, w i*M i := by
  have le : ∀ i ∈ s, exp a*(w i*log (M i) + (1-a)*w i) ≤ w i*M i := by
    intro i hi
    have t := mul_le_mul_of_nonneg_left (add_one_le_exp (log (M i)-a)) (exp_pos a).le
    rw [← exp_add,show a+(log (M i)-a) = log (M i) by ring,exp_log (p i hi)] at t
    linarith [mul_le_mul_of_nonneg_left t (w0 i hi)]
  have q := sum_le_sum le
  rw [← mul_sum,sum_add_distrib,← mul_sum,w1] at q
  linarith [mul_le_mul_of_nonneg_left h (exp_pos a).le]

/-- A generating-function version of distance extraction. The cutoff set J
is retained. The input lower bound can be supplied at any fixed allowed
omitted set. The exponential rate depends only on the entropy rate λ. -/
theorem distance {u : ℕ} {t lam : ℝ} (ht : 0 ≤ t) (hl : 0 < lam)
    (large : 4 ≤ lam*(u*t)) (J : Finset ℕ) (P : ℕ → ℝ)
    (cut : ∀ j ∈ J, (j:ℝ) ≤ 2*(u*t)) (cap : ∀ j ∈ J, P j ≤ 1)
    (lower : exp (lam*(u*t)) - 1 ≤
      ∑ j ∈ J, (u.choose j : ℝ)*t^j*P j) :
    ∃ j ∈ J, (lam/(4*(4/lam)))*(u*t) ≤ (j:ℝ) ∧ (j:ℝ) ≤ 2*(u*t) ∧
      exp (-(4/lam)*j) ≤ P j := by
  let C := 4/lam
  let a := lam*(u*t)/4
  have pos : 0 < C := by unfold C; positivity
  have aa : 1 ≤ a := by unfold a; linarith
  have p : exp (-C) ≤ lam/4 := by
    rw [exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
    have q : lam*C = 4 := by unfold C; field_simp
    linarith [mul_le_mul_of_nonneg_left (add_one_le_exp C) hl.le]
  by_contra bad
  have point (j : ℕ) (hj : j ∈ J) : P j ≤ exp (a + -C*j) := by
    by_cases wt : (lam/(4*C))*(u*t) ≤ (j:ℝ)
    · have small : P j < exp (-C*j) := lt_of_not_ge fun h ↦
        bad ⟨j,hj,wt,cut j hj,h⟩
      exact small.le.trans (exp_le_exp.mpr (by linarith))
    · have b := mul_lt_mul_of_pos_left (lt_of_not_ge wt) pos
      rw [show C*(lam/(4*C)*(u*t)) = a by unfold a; field_simp] at b
      exact (cap j hj).trans (one_le_exp_iff.mpr (by linarith))
  let f := fun j : ℕ ↦ (t*exp (-C))^j * 1^(u-j) * (u.choose j : ℝ)
  have single : ∀ j ∈ J, (u.choose j : ℝ)*t^j*P j ≤ exp a*f j := by
    intro j hj
    have h := point j hj
    rw [exp_add,mul_comm (-C),exp_nat_mul] at h
    have e := mul_le_mul_of_nonneg_left h (show 0 ≤ (u.choose j : ℝ)*t^j by positivity)
    unfold f
    rw [mul_pow,one_pow]
    linarith
  have rest : ∑ j ∈ J, f j ≤ (t*exp (-C)+1)^u := by
    rw [add_pow]
    have h : ∑ j ∈ J, f j = ∑ j ∈ J ∩ range (u+1), f j := by
      apply (sum_subset inter_subset_left ?_).symm
      intro j hj n
      have v : u < j := by
        simp [hj] at n
        omega
      simp [f,Nat.choose_eq_zero_of_lt v]
    rw [h]
    exact sum_le_sum_of_subset_of_nonneg inter_subset_right (fun i _ _ ↦ by positivity)
  have y := pow_le_pow_left₀ (show 0 ≤ t*exp (-C)+1 by positivity)
    (add_one_le_exp (t*exp (-C))) u
  rw [← exp_nat_mul] at y
  have e : (u:ℝ)*(t*exp (-C)) ≤ a := by
    unfold a
    linarith [mul_le_mul_of_nonneg_left p (show 0 ≤ (u:ℝ)*t by positivity)]
  have top := rest.trans (y.trans (exp_le_exp.mpr e))
  have mass := lower.trans (sum_le_sum single)
  rw [← mul_sum] at mass
  have eq : exp (lam*(u*t)) = exp (2*a)*exp (2*a) := by
    rw [← exp_add]; congr 1; unfold a; ring
  have b := mass.trans (mul_le_mul_of_nonneg_left top (exp_pos a).le)
  rw [eq,← exp_add a a,← two_mul] at b
  nlinarith [add_one_le_exp (2*a)]

#print axioms jensen
#print axioms distance

/- Independent clocks for the labels that can hit one fixed coordinate.
The mark function is fixed after conditioning on the input. A history can
change the remaining list before the fresh increments are sampled. -/

variable {L : Type}

def sample (t : ℝ) (f : List L → ℝ) : List L → ℝ
  | [] => f []
  | i::is => exp (-t)*sample t f is +
      (1-exp (-t))*sample t (fun v ↦ f (i::v)) is

private theorem constant (t c : ℝ) (xs : List L) :
    sample t (fun _ ↦ c) xs = c := by
  induction xs with
  | nil => rfl
  | cons i xs ih => rw [sample,ih]; ring

/-- Probability that no originally marked label is disclosed by time t. -/
theorem survival (t : ℝ) (m : L → Bool) (xs : List L) :
    sample t (fun v ↦ if v.any m then 0 else 1) xs =
      exp (-t*((xs.filter m).length : ℝ)) := by
  induction xs with
  | nil => simp [sample]
  | cons i xs ih =>
    rw [sample,ih]
    cases e : m i with
    | true =>
      simp only [List.any_cons,e,Bool.true_or,ite_true,constant,List.filter_cons,
        List.length_cons,Nat.cast_add,Nat.cast_one]
      rw [mul_zero,add_zero,← exp_add]
      congr 1
      ring
    | false =>
      simp only [List.any_cons,e,Bool.false_or,List.filter_cons,Bool.false_eq_true,ite_false,ih]
      ring

theorem light {t r : ℝ} (ht : 0 ≤ t) (m : L → Bool) (xs : List L)
    (few : ((xs.filter m).length:ℝ) ≤ r) :
    1 - sample t (fun v ↦ if v.any m then 0 else 1) xs ≤ t*r := by
  rw [survival]
  linarith [add_one_le_exp (-t*((xs.filter m).length : ℝ)),
    mul_le_mul_of_nonneg_left few ht]

theorem heavy {t r : ℝ} (ht : 0 ≤ t) (m : L → Bool) (xs : List L)
    (many : r < ((xs.filter m).length:ℝ)) :
    sample t (fun v ↦ if v.any m then 0 else 1) xs ≤ exp (-(t*r)) := by
  rw [survival,exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left many.le ht]

/-- A two-stage experiment. The statistic sees both the old disclosures
and all disclosures at the end of the interval. -/
def twoStage (s h : ℝ) (f : List L → List L → ℝ) : List L → ℝ
  | [] => f [] []
  | i::is => exp (-s)*(exp (-h)*twoStage s h f is +
      (1-exp (-h))*twoStage s h (fun a b ↦ f a (i::b)) is) +
      (1-exp (-s))*twoStage s h (fun a b ↦ f (i::a) (i::b)) is

/-- Equivalent reverse experiment. First sample the final set. Retain
each of its indices independently for the earlier time with probability p.
The thinning probability depends only on the two times. -/
def thin (p : ℝ) (f : List L → ℝ) : List L → ℝ
  | [] => f []
  | i::is => (1-p)*thin p f is + p*thin p (fun a ↦ f (i::a)) is

theorem reverse_experiment {s h : ℝ} (pos : 0 < s+h)
    (f : List L → List L → ℝ) (xs : List L) :
    twoStage s h f xs =
    sample (s+h) (fun b ↦ thin ((1-exp (-s))/(1-exp (-(s+h)))) (fun a ↦ f a b) b) xs := by
  let p := (1-exp (-s))/(1-exp (-(s+h)))
  have nz : 1-exp (-(s+h)) ≠ 0 :=
    (sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))).ne'
  have price : (1-exp (-(s+h)))*p = 1-exp (-s) := mul_div_cancel₀ _ nz
  have times : exp (-(s+h)) = exp (-s)*exp (-h) := by rw [neg_add,exp_add]
  have lin (u v : List L → ℝ) (ys : List L) :
      sample (s+h) (fun b ↦ (1-p)*u b+p*v b) ys =
      (1-p)*sample (s+h) u ys+p*sample (s+h) v ys := by
    induction ys generalizing u v with
    | nil => rfl
    | cons i ys ih =>
      rw [sample,sample,sample,ih u v,ih (fun b ↦ u (i::b)) (fun b ↦ v (i::b))]
      ring
  change twoStage s h f xs = sample (s+h) (fun b ↦ thin p (fun a ↦ f a b) b) xs
  induction xs generalizing f with
  | nil => rfl
  | cons i xs ih =>
    let u := fun b ↦ thin p (fun a ↦ f a (i::b)) b
    let v := fun b ↦ thin p (fun a ↦ f (i::a) (i::b)) b
    rw [twoStage,sample,ih f,ih (fun a b ↦ f a (i::b)),ih (fun a b ↦ f (i::a) (i::b))]
    simp only [thin]
    rw [lin u v]
    have part : (1-exp (-(s+h)))*(1-p) = exp (-s)*(1-exp (-h)) := by
      linarith
    rw [mul_add (1-exp (-(s+h))),← mul_assoc _ (1-p),← mul_assoc _ p,part,price,times]
    unfold u v
    ring

#print axioms survival
#print axioms light
#print axioms heavy
#print axioms reverse_experiment

/- Truncation for independently sampled masks and omitted sets. -/
private theorem total (p a : ℝ) (xs : List L) :
    thin p (fun _ ↦ a) xs = a := by
  induction xs with
  | nil => rfl
  | cons i xs ih => rw [thin,ih]; ring

private theorem linear (p a : ℝ) (xs : List L) (f g : List L → ℝ) :
    thin p (fun s ↦ f s + a*g s) xs = thin p f xs + a*thin p g xs := by
  induction xs generalizing f g with
  | nil => rfl
  | cons i xs ih =>
    rw [thin,thin,thin,ih f g,ih (fun s ↦ f (i::s)) (fun s ↦ g (i::s))]
    ring

private theorem mono {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (xs : List L)
    (f g : List L → ℝ) (le : ∀ s, f s ≤ g s) : thin p f xs ≤ thin p g xs := by
  induction xs generalizing f g with
  | nil => exact le []
  | cons i xs ih =>
    rw [thin,thin]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih f g le) (by linarith))
      (mul_le_mul_of_nonneg_left (ih _ _ (fun s ↦ le (i::s))) hp)

private theorem first (p : ℝ) (xs : List L) :
    thin p (fun s ↦ (s.length:ℝ)) xs = xs.length*p := by
  induction xs with
  | nil => simp [thin]
  | cons i xs ih =>
    have a := linear p 1 xs (fun s ↦ (s.length:ℝ)) (fun _ ↦ 1)
    simp only [one_mul,total,ih] at a
    rw [thin]
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,ih,a]
    ring

theorem second (p a : ℝ) (xs : List L) :
    thin p (fun s ↦ ((s.length:ℝ)+a)^2) xs =
      xs.length*p*(1-p)+(xs.length*p+a)^2 := by
  induction xs generalizing a with
  | nil => simp [thin]
  | cons i xs ih =>
    rw [thin,ih]
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,add_assoc,ih]
    ring

/-- The discarded mask contributes at most two units. This follows from
m*x ≤ 2*(x-m)^2 when x exceeds twice its mean m. -/
theorem truncate {A B : Type} (bits : List A) (labels : List B)
    (F : List A → List B → ℝ) {p q δ lam n y : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hn : n = bits.length*p) (hy : y = labels.length*q)
    (m : 0 < n) (d : 0 < δ)
    (big : 8 ≤ n*lam) (many : 16 ≤ δ^2*labels.length*lam)
    (low : 2*q ≤ δ)
    (cap : ∀ s b, F s b ≤ s.length)
    (bound : lam*n ≤ thin p (fun s ↦ thin q (F s) labels) bits) :
    lam*n/2 ≤ thin p (fun s ↦ thin q (fun b ↦
      if (s.length:ℝ) ≤ 2*n ∧ (b.length:ℝ) ≤ δ*labels.length then F s b else 0)
        labels) bits := by
  let G := fun (s : List A) (b : List B) ↦
    if (s.length:ℝ) ≤ 2*n ∧ (b.length:ℝ) ≤ δ*labels.length then F s b else 0
  let M := (labels.length:ℝ)
  have mp : 0 < M := by
    by_contra! h
    unfold M at h
    have e := le_antisymm h (Nat.cast_nonneg _)
    rw [e] at many
    linarith
  let k := 4/(δ*M)^2
  have kp : 0 ≤ k := by unfold k; positivity
  have raw (s : List A) (b : List B) :
      F s b ≤ (G s b + (2/n)*((s.length:ℝ)+ -n)^2) +
        (k*s.length)*((b.length:ℝ)+ -y)^2 := by
    have a : 0 ≤ (2/n)*((s.length:ℝ)+ -n)^2 := by positivity
    have h : 0 ≤ (k*s.length)*((b.length:ℝ)+ -y)^2 := by positivity
    unfold G
    split
    · linarith
    · rename_i bad
      rcases not_and_or.mp bad with v|v
      · have z := mul_nonneg (show 0 ≤ (s.length:ℝ)-2*n by linarith)
          (show 0 ≤ 2*(s.length:ℝ)-n by linarith)
        have w : (s.length:ℝ) ≤ 2/n*((s.length:ℝ)+ -n)^2 := by
          field_simp
          linarith
        linarith [cap s b]
      · change ¬ (b.length:ℝ) ≤ δ*M at v
        have z : δ*M ≤ 2*((b.length:ℝ)+ -y) := by
          change y = M*q at hy
          linarith [mul_le_mul_of_nonneg_left low mp.le]
        have u : 1 ≤ k*((b.length:ℝ)+ -y)^2 := by
          unfold k
          field_simp
          nlinarith [mul_pos d mp]
        linarith [cap s b,mul_le_mul_of_nonneg_right u (Nat.cast_nonneg (α:=ℝ) s.length)]
  let H := fun s ↦ thin q (G s) labels
  have tail : k*(M*q*(1-q)+(M*q + -y)^2) ≤ lam/4 := by
    change y = M*q at hy
    rw [hy,add_neg_cancel]
    have b : M*q*(1-q) ≤ M := by nlinarith [mul_nonneg mp.le (mul_self_nonneg q)]
    have v : k*M ≤ lam/4 := by
      unfold k
      field_simp
      change 16 ≤ δ^2*M*lam at many
      linarith [mul_le_mul_of_nonneg_right many mp.le]
    linarith [mul_le_mul_of_nonneg_left b kp]
  have one (s : List A) : thin q (F s) labels ≤
      (H s + (2/n)*((s.length:ℝ)+ -n)^2) + lam/4*s.length := by
    have v := mono hq hq' labels (F s) _ (raw s)
    rw [linear,linear,total,second] at v
    unfold H
    unfold M at tail
    linarith [mul_le_mul_of_nonneg_right tail (Nat.cast_nonneg (α:=ℝ) s.length)]
  have v := bound.trans (mono hp hp' bits _ _ one)
  rw [linear,linear,first,second,← hn,add_neg_cancel] at v
  have two : 2/n*(n*(1-p)+(0:ℝ)^2) ≤ 2 := by
    field_simp
    nlinarith
  change _ ≤ thin p H bits
  linarith

#print axioms second
#print axioms truncate
end Disclosure
