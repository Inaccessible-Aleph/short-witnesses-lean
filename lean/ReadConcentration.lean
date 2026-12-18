import UniformSamples

/-!
# Lower tails for the number of untouched coordinates

We use a rational supermartingale. For each coordinate still alive, let u
be the probability that it survives all remaining color choices. The
potential is (4 n - sum (u + u^2))^(r+1). The convex correction u^2 gives
enough drift to pay for the curvature of the power when r M is small.
No logarithms, roots or infinite probability spaces are used.
-/

namespace Branching.Program.Color

open scoped Classical

variable {x y z a b g u v p : Rat} {r : Nat}

theorem pow_mon (r : Nat) (hy : 0 ≤ y) (h : y ≤ x) : y^r ≤ x^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Rat.pow_succ, Rat.pow_succ]
    exact product_mono (Rat.pow_nonneg hy) (Rat.le_trans hy h) ih h

/-- Scalar secant bounds, written without division. -/
theorem slope (r : Nat) (hy : 0 ≤ y) (h : y ≤ x) :
    ((r : Rat) + 1) * (x-y) * y^r ≤ x^(r+1) - y^(r+1) ∧
    x^(r+1) - y^(r+1) ≤ ((r : Rat) + 1) * (x-y) * x^r := by
  induction r with
  | zero => simp <;> grind
  | succ r ih =>
    have g : 0 ≤ x-y := by grind
    have hx : 0 ≤ x := by grind
    have a := Rat.mul_le_mul_of_nonneg_right ih.1 hy
    have b := Rat.mul_le_mul_of_nonneg_right ih.2 hx
    have k := Rat.mul_le_mul_of_nonneg_left (pow_mon (r+1) hy h) g
    simp only [Rat.pow_succ _ (r+1),Rat.natCast_add,show ((1 : Nat) : Rat) = 1 by rfl]
    simp only [Rat.pow_succ] at a b k ⊢
    grind

theorem gap_bound (hy : 0 ≤ y) (h : y ≤ x) (ha : 0 ≤ a) (hg : 0 ≤ g)
    (budget : (r : Rat) * a * (x-y) ≤ g*x) :
    a * (x^r - y^r) ≤ g*x^r := by
  have hx : 0 ≤ x := by grind
  cases r with
  | zero => simp; grind
  | succ r =>
    rw [Rat.natCast_add,show ((1 : Nat) : Rat) = 1 by rfl] at budget
    have t := Rat.mul_le_mul_of_nonneg_left (slope r hy h).2 ha
    have k := Rat.mul_le_mul_of_nonneg_right budget (Rat.pow_nonneg (n:=r) hx)
    rw [Rat.pow_succ, Rat.pow_succ] at t ⊢
    grind

theorem mix_step (hy : 0 ≤ y) (h : y ≤ z) (k : z ≤ x)
    (hp : 0 ≤ p) (hp' : 0 ≤ 1-p) (hg : 0 ≤ g)
    (drift : (1-p)*x + p*y + g = z)
    (budget : (r : Rat) * (p*(z-y)) * (x-y) ≤ g*x) :
    (1-p)*x^(r+1) + p*y^(r+1) ≤ z^(r+1) := by
  have hz : 0 ≤ z := Rat.le_trans hy h
  have hx : y ≤ x := Rat.le_trans h k
  have hzy : 0 ≤ z-y := by grind
  have a := gap_bound hy hx (Rat.mul_nonneg hp hzy) hg budget
  have b := Rat.mul_le_mul_of_nonneg_left (slope r hz k).2 hp'
  have c := Rat.mul_le_mul_of_nonneg_left (slope r hy h).1 hp
  have e : (1-p)*(x-z) = p*(z-y)-g := by grind
  have d : (1-p)*(x-z)*x^r ≤ p*(z-y)*y^r := by rw [e]; grind
  have e' : 0 ≤ (r : Rat)+1 := by have := Rat.natCast_nonneg (a:=r); grind
  have z' := Rat.mul_le_mul_of_nonneg_left d e'
  grind

end Branching.Program.Color

namespace Branching.Program.Color

open scoped Classical

variable {K : Type} {x y z M p u v : Rat} {r : Nat}

theorem step_budget (hp : 0 ≤ p) (ht : 4*p ≤ 3) (hu : 0 ≤ u)
    (hv : 0 ≤ v) (h : v ≤ u) (hz : y ≤ z) (hx : 0 ≤ x) (k : z ≤ x)
    (dist : x-y = u+v) (cauchy : sq u ≤ M*v) (budget : 16 * (r : Rat) * M ≤ x) :
    (r : Rat) * (p*(z-y)) * (x-y) ≤ (p*(1-p)*v)*x := by
  have hr : 0 ≤ (r : Rat) := Rat.natCast_nonneg
  have rp := Rat.mul_nonneg hr hp
  have db := product_mono (show 0 ≤ z-y by grind) (show 0 ≤ 2*u by grind)
    (show z-y ≤ 2*u by grind) (show x-y ≤ 2*u by grind)
  have a := Rat.mul_le_mul_of_nonneg_left db rp
  have b := Rat.mul_le_mul_of_nonneg_left cauchy rp
  have c := Rat.mul_le_mul_of_nonneg_right budget (Rat.mul_nonneg hp hv)
  have d := Rat.mul_le_mul_of_nonneg_right ht hx
  have e := Rat.mul_le_mul_of_nonneg_left d (Rat.mul_nonneg hp hv)
  unfold sq at b
  grind

/-- At one step the set of affected coordinates contributes a sum u
of future survival probabilities and a sum v of their squares. -/
theorem single_step (hp : 0 ≤ p) (ht : 4*p ≤ 3) (hv : 0 ≤ v) (h : v ≤ u)
    (hy : 0 ≤ y) (dist : y = x-(u+v)) (before : z = x-(p*u+p*p*v))
    (cauchy : sq u ≤ M*v) (budget : 16 * (r : Rat) * M ≤ x) :
    (1-p)*x^(r+1) + p*y^(r+1) ≤ z^(r+1) := by
  have hu := Rat.le_trans hv h
  have hp' : 0 ≤ 1-p := by grind
  have p2 : p*p ≤ 1 := by
    have a := product_mono hp (show (0:Rat) ≤ 1 by decide)
      (show p ≤ 1 by grind) (show p ≤ 1 by grind)
    grind
  have yz : y ≤ z := by
    have := Rat.mul_le_mul_of_nonneg_right p2 hv
    have := Rat.mul_le_mul_of_nonneg_right (show p ≤ 1 by grind) hu
    grind
  have zx : z ≤ x := by
    have := Rat.mul_nonneg hp hu
    have := Rat.mul_nonneg (Rat.mul_nonneg hp hp) hv
    grind
  have g := Rat.mul_nonneg (Rat.mul_nonneg hp hp') hv
  exact mix_step hy yz zx hp hp' g (by grind)
    (step_budget hp ht hu hv h yz (by grind) zx (by grind) cauchy budget)

theorem size_cast (xs : List K) : Mass.size xs = (xs.length : Rat) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change 1 + Mass.size xs = _
    rw [ih,List.length_cons,Rat.natCast_add]
    grind

theorem moment_data (xs : List K) (f : K → Rat) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1)
    (bound : (xs.length : Rat) ≤ M) :
    let u := Mass.count xs f
    let v := Mass.count xs (fun i ↦ sq (f i))
    0 ≤ v ∧ v ≤ u ∧ sq u ≤ M*v := by
  have a := (Mass.count xs).cauchy f (fun _ ↦ 1)
  have e : (Mass.count xs fun _ ↦ sq 1) = (xs.length : Rat) := by
    rw [← size_cast]
    simp only [sq, Rat.one_mul, Mass.size]
  rw [e, Rat.mul_comm _ (xs.length : Rat)] at a
  simp only [Rat.mul_one] at a
  have hv := (Mass.count xs).nonneg (f := fun i ↦ sq (f i)) (fun _ ↦ sq_nonneg _)
  refine ⟨hv,(Mass.count xs).mono _ _ ?_,
    Rat.le_trans a (Rat.mul_le_mul_of_nonneg_right bound hv)⟩
  intro i
  have b := Rat.mul_le_mul_of_nonneg_left (hf i).2 (hf i).1
  simpa only [sq,Rat.mul_one] using b

end Branching.Program.Color

namespace Branching.Program.Color

open scoped Classical

variable {K : Type} {p : Rat} {r : Nat}

noncomputable def inside (xs a : List K) := xs.filter (fun i ↦ decide (i ∈ a))

theorem inside_bound (xs a : List K) (h : xs.Nodup) :
    (inside xs a).length ≤ a.length :=
  List.Nodup.length_le_of_subset (h.filter _) (fun _ t ↦ of_decide_eq_true (List.mem_filter.mp t).2)

theorem divide (xs a : List K) (f : K → Rat) :
    Mass.count xs f =
      Mass.count (Parts.free xs a) f + Mass.count (inside xs a) f := by
  induction xs with
  | nil => simp only [Parts.free,inside,List.filter_nil,Mass.count_nil]; grind
  | cons i xs ih =>
    by_cases h : i ∈ a <;>
      simp [Mass.count_cons,ih,Parts.free,inside,h] <;> grind

theorem free_join (xs a b : List K) :
    Parts.free xs (a ++ b) = Parts.free (Parts.free xs a) b := by
  simp only [Parts.free,List.filter_filter]
  apply List.filter_congr
  intro i _
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, List.mem_append, Bool.and_eq_true]
  grind

theorem size_const (xs : List K) (a : Rat) :
    (Mass.count xs fun _ ↦ a) = (xs.length : Rat) * a := by
  rw [← size_cast]
  unfold Mass.size
  rw [← Mass.right]
  simp

/-- One count for each segment that mentions the coordinate. -/
noncomputable def degree (i : K) : List (List K) → Nat
  | [] => 0
  | a :: more => if i ∈ a then degree i more + 1 else degree i more

noncomputable def survives (p : Rat) (ls : List (List K)) (i : K) := p^(degree i ls)

theorem surv_range (hp : 0 ≤ p) (ht : p ≤ 1) (ls : List (List K)) (i : K) :
    0 ≤ survives p ls i ∧ survives p ls i ≤ 1 := by
  unfold survives
  refine ⟨Rat.pow_nonneg hp, ?_⟩
  have e (d : Nat) : (1 : Rat)^d = 1 := by
    induction d with
    | zero => rfl
    | succ n ih => rw [Rat.pow_succ,ih,Rat.one_mul]
  simpa only [e] using pow_mon (degree i ls) hp ht

def phi (u : Rat) := u + sq u

noncomputable def potential (n p : Rat) (ls : List (List K)) (xs : List K) : Rat :=
  4*n - Mass.count xs (fun i ↦ phi (survives p ls i))

theorem pot_lo (hp : 0 ≤ p) (ht : p ≤ 1) (ls : List (List K)) (xs : List K)
    {n : Rat} (hn : (xs.length : Rat) ≤ n) : 2*n ≤ potential n p ls xs := by
  have k : (Mass.count xs fun i ↦ phi (survives p ls i)) ≤
      (Mass.count xs fun _ ↦ 2) := by
    apply Mass.mono
    intro i
    have h := surv_range hp ht ls i
    have u := sq_mono h.1 h.2
    unfold phi
    unfold sq at u ⊢
    grind
  rw [size_const] at k
  unfold potential
  grind

theorem pot_nil (p n : Rat) (xs : List K) :
    potential n p [] xs = 4*n - (xs.length : Rat)*2 := by
  have e (i : K) : phi (survives p [] i) = 2 := by
    simp [survives,degree,phi,sq]
    grind
  simp only [potential,e,size_const]

theorem pot_all (p n : Rat) (ls : List (List K)) (xs a : List K) :
    potential n p ls xs = potential n p ls (Parts.free xs a) -
      (Mass.count (inside xs a) (survives p ls) +
        Mass.count (inside xs a) (fun i ↦ sq (survives p ls i))) := by
  unfold potential
  rw [divide xs a]
  simp only [phi, Mass.add]
  grind

theorem pot_cons (p n : Rat) (ls : List (List K)) (xs a : List K) :
    potential n p (a :: ls) xs = potential n p ls (Parts.free xs a) -
      (p * Mass.count (inside xs a) (survives p ls) +
        p*p * Mass.count (inside xs a) (fun i ↦ sq (survives p ls i))) := by
  let f (i : K) := phi (survives p (a::ls) i)
  have g : Mass.count (Parts.free xs a) f =
      Mass.count (Parts.free xs a) (fun i ↦ phi (survives p ls i)) := by
    apply Sample.count_agree
    intro i hi
    simp [f,survives,degree,Parts.free_out hi]
  have h : Mass.count (inside xs a) f =
      Mass.count (inside xs a) (fun i ↦
        p * survives p ls i + p*p * sq (survives p ls i)) := by
    apply Sample.count_agree
    intro i hi
    have := of_decide_eq_true (List.mem_filter.mp hi).2
    simp only [f,phi,survives,degree,this,↓reduceIte,Rat.pow_succ,sq]
    grind
  change 4*n - Mass.count xs f = _
  rw [divide xs a, g, h]
  simp only [Mass.add, Mass.scale, potential]
  grind

end Branching.Program.Color

namespace Branching.Program.Color

open scoped Classical

variable {K : Type} {r : Nat} {M n : Rat}

open TraceBias.Cube

/-- Survival is the probability of the color *opposite* to c. -/
def keep (c : Bool) : Rat := if c then 3/4 else 1/4

theorem keep_range (c : Bool) : 0 ≤ keep c ∧ 4*keep c ≤ 3 ∧ keep c ≤ 1 := by
  cases c <;> decide +kernel

def coin : Mass Bool where
  eval f := (3/4)*f false + (1/4)*f true
  add f g := by grind
  scale a f := by grind
  mono f g h := sum_mono
    (Rat.mul_le_mul_of_nonneg_left (h false) (by decide +kernel))
    (Rat.mul_le_mul_of_nonneg_left (h true) (by decide +kernel))

theorem coin_avg : IsAverage coin where
  one := by decide +kernel
  swap Q f := by
    change (3/4)*Q (f false) + (1/4)*Q (f true) = _
    rw [← Q.scale, ← Q.scale, ← Q.add]
    rfl

theorem coin_step (c : Bool) (f : Bool → Rat) :
    coin f = (1-keep c)*f c + keep c*f (!c) := by
  change (3/4)*f false + (1/4)*f true = _
  cases c
  · rw [show 1-keep false = 3/4 by decide +kernel]
    rfl
  · rw [show 1-keep true = 1/4 by decide +kernel,Rat.add_comm]
    rfl

def shade : Nat → Mass (List Bool)
  | 0 => ⟨fun f ↦ f [],by intros; rfl,by intros; rfl,fun _ _ h ↦ h []⟩
  | l+1 => push (coin.pair (shade l)) (fun z ↦ z.1 :: z.2)

theorem shade_avg (l : Nat) : IsAverage (shade l) := by
  induction l with
  | zero => exact ⟨rfl, by intros; rfl⟩
  | succ l ih => exact push_avg (coin_avg.pair ih) _

theorem shade_step (c : Bool) (l : Nat) (f : List Bool → Rat) :
    shade (l+1) f = (1-keep c)*(shade l fun b ↦ f (c::b)) +
      keep c*(shade l fun b ↦ f ((!c)::b)) :=
  coin_step c (fun a ↦ shade l fun b ↦ f (a :: b))

/-- Disclose precisely the tests in segments of color c.
A short list of colors is padded with red. -/
def seen (c : Bool) : List (List K) → List Bool → List K
  | [], _ => []
  | a :: ls, b =>
    let v := seen c ls b.tail
    if b.headD false = c then a ++ v else v

noncomputable def endMoment (n : Rat) (r : Nat) (c : Bool)
    (ls : List (List K)) (xs : List K) (b : List Bool) : Rat :=
  (4*n - ((Parts.free xs (seen c ls b)).length : Rat)*2)^(r+1)

theorem pot_step (c : Bool) (ls : List (List K)) (xs a : List K)
    (nd : xs.Nodup) (hn : (xs.length : Rat) ≤ n)
    (ha : (a.length : Rat) ≤ M) (budget : 8*(r : Rat)*M ≤ n) :
    (1-keep c) * (potential n (keep c) ls (Parts.free xs a))^(r+1) +
    keep c * (potential n (keep c) ls xs)^(r+1) ≤
      (potential n (keep c) (a::ls) xs)^(r+1) := by
  obtain ⟨p,t,q⟩ := keep_range c
  have ni := Rat.le_trans (Rat.natCast_le_natCast.mpr (inside_bound xs a nd)) ha
  let f := survives (K := K) (keep c) ls
  have h := moment_data (inside xs a) f (surv_range p q ls) ni
  have k := pot_lo p q ls xs hn
  have u := Rat.le_trans
    (Rat.natCast_le_natCast.mpr (Parts.free_sub xs a).length_le) hn
  have m := pot_lo p q ls (Parts.free xs a) u
  have z : 0 ≤ (xs.length : Rat) := Rat.natCast_nonneg
  exact single_step p t h.1 h.2.1 (by grind)
    (pot_all _ _ _ _ _) (pot_cons _ _ _ _ _) h.2.2 (by grind)

end Branching.Program.Color

namespace Branching.Program.Color

open scoped Classical

variable {K : Type} {r : Nat} {M n : Rat}

/-- The power potential does not increase in expectation after all
segment colors have been exposed. -/
theorem end_bound (c : Bool) (ls : List (List K)) (xs : List K)
    (nd : xs.Nodup) (hn : (xs.length : Rat) ≤ n)
    (ha : ∀ a ∈ ls, (a.length : Rat) ≤ M) (budget : 8*(r : Rat)*M ≤ n) :
    shade ls.length (endMoment n r c ls xs) ≤
      (potential n (keep c) ls xs)^(r+1) := by
  induction ls generalizing xs with
  | nil =>
    rw [pot_nil]
    change endMoment n r c [] xs [] ≤ _
    have e : Parts.free xs [] = xs := by
      apply List.filter_eq_self.mpr
      intro i _
      simp
    simp only [endMoment,seen,e]
    exact Rat.le_refl
  | cons a ls ih =>
    have hq (v : List K) (hm : v ∈ ls) : (v.length : Rat) ≤ M :=
      ha v (List.mem_cons_of_mem _ hm)
    have e := ih (Parts.free xs a) ((Parts.free_sub xs a).nodup nd)
      (Rat.le_trans (Rat.natCast_le_natCast.mpr (Parts.free_sub xs a).length_le) hn) hq
    have f := ih xs nd hn hq
    have k := keep_range c
    rw [List.length_cons, shade_step c]
    refine Rat.le_trans ?_ (pot_step c ls xs a nd hn (ha a (by simp)) budget)
    have h1 : (fun b ↦ endMoment n r c (a::ls) xs (c::b)) =
        endMoment n r c ls (Parts.free xs a) := by
      funext b
      simp [endMoment, seen, free_join]
    have h2 : (fun b ↦ endMoment n r c (a::ls) xs ((!c)::b)) =
        endMoment n r c ls xs := by
      funext b
      simp [endMoment, seen]
    rw [h1,h2]
    exact sum_mono (Rat.mul_le_mul_of_nonneg_left e (by grind))
      (Rat.mul_le_mul_of_nonneg_left f k.1)

end Branching.Program.Color
namespace Branching.Program.Color

open scoped Classical

variable {K : Type} {p : Rat}

theorem exp_falls (hp : 0 ≤ p) (ht : p ≤ 1) {a b : Nat} (h : a ≤ b) :
    p^b ≤ p^a := by
  induction h with
  | refl => exact Rat.le_refl
  | @step n _ ih =>
    rw [Rat.pow_succ]
    have a := Rat.mul_le_mul_of_nonneg_left ht (Rat.pow_nonneg (n:=n) hp)
    grind

/-- A supporting line for the geometric sequence, including the endpoints. -/
theorem tangent (hp : 0 ≤ p) (ht : p ≤ 1) (t d : Nat) :
    p^t + ((t : Rat)-(d : Rat)) * ((1-p)*p^t) ≤ p^d := by
  have hn : 0 ≤ 1-p := by grind
  cases Nat.le_total t d with
  | inl h =>
    induction h with
    | refl => grind
    | @step j hj ih =>
      have k := Rat.mul_le_mul_of_nonneg_left (exp_falls hp ht hj) hn
      rw [Nat.succ_eq_add_one, Rat.natCast_add,Rat.pow_succ]
      grind
  | inr h =>
    induction h with
    | refl => grind
    | @step j hj ih =>
      have a : 0 ≤ (j : Rat) - (d : Rat) := by
        have := Rat.natCast_le_natCast.mpr hj
        grind
      have f := exp_falls hp ht (Nat.le_succ j)
      have k := Rat.mul_le_mul_of_nonneg_left f (Rat.mul_nonneg a hn)
      have l := Rat.mul_le_mul_of_nonneg_left f hn
      rw [Rat.pow_succ] at k l
      rw [Nat.succ_eq_add_one, Rat.natCast_add, Rat.pow_succ]
      grind

theorem lower_sum (hp : 0 ≤ p) (ht : p ≤ 1) (t : Nat) (xs : List K)
    (ls : List (List K))
    (h : (Mass.count xs fun i ↦ (degree i ls : Rat)) ≤ (xs.length : Rat) * t) :
    (xs.length : Rat)*p^t ≤ Mass.count xs (survives p ls) := by
  have a := (Mass.count xs).mono _ _ (fun i ↦ tangent hp ht t (degree i ls))
  simp only [Mass.add, Mass.right, Mass.sub, size_const] at a
  have d : 0 ≤ (xs.length : Rat)*t - Mass.count xs (fun i ↦ (degree i ls : Rat)) :=
    by grind
  have c := Rat.mul_nonneg d (Rat.mul_nonneg (show 0 ≤ 1-p by grind)
    (Rat.pow_nonneg (n:=t) hp))
  unfold survives
  grind

end Branching.Program.Color

namespace Branching.Program.Color

open scoped Classical

variable {K : Type}

/-- Actual tests in a block, counting repeats inside each segment. -/
noncomputable def occ (xs a : List K) := (inside a xs).length

noncomputable def visits (xs : List K) : List (List K) → Nat
  | [] => 0
  | a :: ls => occ xs a + visits xs ls

theorem occ_lim (xs a : List K) : occ xs a ≤ a.length :=
  List.length_filter_le _ _

theorem occ_join (xs a b : List K) : occ xs (a ++ b) = occ xs a + occ xs b := by
  simp [occ,inside,List.filter_append]

theorem distinct_le (xs a : List K) (nd : xs.Nodup) :
    (inside xs a).length ≤ occ xs a := by
  apply List.Nodup.length_le_of_subset (nd.filter _)
  intro i hi
  obtain ⟨b,c⟩ := List.mem_filter.mp hi
  exact List.mem_filter.mpr ⟨of_decide_eq_true c,decide_eq_true b⟩

theorem degree_total (xs : List K) (nd : xs.Nodup) (ls : List (List K)) :
    (Mass.count xs fun i ↦ (degree i ls : Rat)) ≤ (visits xs ls : Rat) := by
  induction ls with
  | nil =>
    simp [degree,visits,Mass.zero] <;> grind
  | cons a ls ih =>
    let f (i : K) : Rat := if i ∈ a then 1 else 0
    have d (i : K) : (degree i (a::ls) : Rat) = f i + (degree i ls : Rat) := by
      by_cases e : i ∈ a <;> simp [degree,e,f,Rat.natCast_add] <;> grind
    have e : Mass.count xs f = ((inside xs a).length : Rat) := by
      rw [divide xs a]
      have z : Mass.count (Parts.free xs a) f = 0 := by
        exact Control.count_zero _ _ (fun i h ↦ by simp [f,Parts.free_out h])
      have k : Mass.count (inside xs a) f = Mass.size (inside xs a) := by
        apply Sample.count_agree
        intro i hi
        simp [f,of_decide_eq_true (List.mem_filter.mp hi).2]
      rw [z,k,size_cast]
      grind
    simp only [d,visits,Mass.add,e,Rat.natCast_add]
    exact sum_mono (Rat.natCast_le_natCast.mpr (distinct_le xs a nd)) ih

/-- Finite arithmetic input for the lower tail. The first parameter t can
be chosen as the ceiling of d/n, the second r as the floor of n/(8M). -/
structure Tail (c : Bool) (n M d h : Nat) (b : Rat) where
  t : Nat
  r : Nat
  cover : d ≤ n*t
  budget : 8*r*M ≤ n
  pos : 0 < n
  small : h ≤ n
  price : (4*(n : Rat) - n * keep c ^ t)^(r+1) ≤
    b * (4*(n : Rat) - (h : Rat)*2)^(r+1)

noncomputable def loss (xs : List K) (c : Bool) (ls : List (List K))
    (h : Nat) (b : List Bool) : Rat :=
  if (Parts.free xs (seen c ls b)).length < h then 1 else 0

theorem loss_point (xs : List K) (c : Bool) (ls : List (List K))
    {h : Nat} (small : h ≤ xs.length) (r : Nat) (b : List Bool) :
    loss xs c ls h b * (4*(xs.length : Rat) - (h : Rat)*2)^(r+1) ≤
      endMoment xs.length r c ls xs b := by
  let ys := Parts.free xs (seen c ls b)
  have k : (ys.length : Rat) ≤ (xs.length : Rat) :=
    Rat.natCast_le_natCast.mpr (Parts.free_sub _ _).length_le
  have hn : 0 ≤ (xs.length : Rat) := Rat.natCast_nonneg
  have v := Rat.natCast_le_natCast.mpr small
  unfold loss endMoment
  split
  · rename_i e
    have u := Rat.natCast_le_natCast.mpr (Nat.le_of_lt e)
    rw [Rat.one_mul]
    exact pow_mon _ (by grind) (by grind)
  · rw [Rat.zero_mul]
    exact Rat.pow_nonneg (by change 0 ≤ 4*(xs.length : Rat)-(ys.length : Rat)*2; grind)

end Branching.Program.Color

namespace Branching.Program.Color

open scoped Classical

variable {K : Type} {M d h : Nat} {b : Rat}

theorem Tail.initial {xs : List K} {c : Bool} (T : Tail c xs.length M d h b)
    (ls : List (List K)) (nd : xs.Nodup) (total : visits xs ls ≤ d) :
    potential (xs.length : Rat) (keep c) ls xs ≤
      4*(xs.length : Rat) - xs.length * keep c ^ T.t := by
  have k := keep_range c
  have u := Rat.natCast_le_natCast.mpr (Nat.le_trans total T.cover)
  rw [Rat.natCast_mul] at u
  have s := lower_sum k.1 k.2.2 T.t xs ls (Rat.le_trans (degree_total xs nd ls) u)
  have e := (Mass.count xs).nonneg (f := fun i ↦ sq (survives (keep c) ls i))
    (fun _ ↦ sq_nonneg _)
  unfold potential phi
  rw [Mass.add]
  grind

/-- An exponentially small failure bound using only rational arithmetic. -/
theorem concentration (xs : List K) (c : Bool) (ls : List (List K))
    (T : Tail c xs.length M d h b) (nd : xs.Nodup)
    (cap : ∀ a ∈ ls, a.length ≤ M) (total : visits xs ls ≤ d) :
    shade ls.length (loss xs c ls h) ≤ b := by
  have pos : (0:Rat) < (xs.length : Rat) := by
    have v := Rat.natCast_le_natCast.mpr (show 1 ≤ xs.length from T.pos)
    grind
  have low : 0 < 4*(xs.length : Rat) - (h : Rat)*2 := by
    have := Rat.natCast_le_natCast.mpr T.small
    grind
  have u := Rat.natCast_le_natCast.mpr T.budget
  simp only [Rat.natCast_mul] at u
  have m := end_bound (n:=xs.length) (M:=M) (r:=T.r) c ls xs nd Rat.le_refl
    (fun a ha ↦ Rat.natCast_le_natCast.mpr (cap a ha)) (by simpa using u)
  refine Rat.le_of_mul_le_mul_right ?_ (Rat.pow_pos (n:=T.r+1) low)
  rw [← Mass.right]
  refine Rat.le_trans ((shade _).mono _ _ (loss_point xs c ls T.small T.r)) ?_
  have k := keep_range c
  have q := pot_lo k.1 k.2.2 ls xs Rat.le_refl
  exact Rat.le_trans m (Rat.le_trans (pow_mon _ (by grind) (T.initial ls nd total)) T.price)

end Branching.Program.Color
