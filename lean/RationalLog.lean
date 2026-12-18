import CertificatePower

/-!
# Rational lower rounding of base-two logarithms

At precision k > 0, log x is floor(log2 (x^k))/k. The proof uses
integer powers only. In particular log(xy) is never smaller than the
sum of the two rounded logs. The small one-sided error is explicit.
-/
namespace Branching.Program.Logarithm

open Branching.Program.Dyadic Color Certificate
open scoped Classical

variable {K : Type} {a b u v m n k : Nat} {x y z : Rat}

theorem large (x : Rat) : ∃ j, x < big j := by
  refine ⟨x.ceil.toNat,?_⟩
  have h : x.ceil ≤ (x.ceil.toNat : Int) := by omega
  have g := Rat.intCast_le_intCast.mpr h
  rw [Rat.intCast_natCast] at g
  have b := Rat.natCast_lt_natCast.mpr (Nat.lt_two_pow_self (n:=x.ceil.toNat))
  rw [big_cast]
  have l := Rat.le_trans (Rat.le_ceil (x:=x)) g
  grind

theorem cross (h : 1 ≤ x) {j : Nat} (e : x < big j) :
    ∃ i, big i ≤ x ∧ x < big (i+1) := by
  induction j with
  | zero =>
    rw [big0] at e
    grind
  | succ j ih =>
    by_cases a : big j ≤ x
    · exact ⟨j,a,e⟩
    exact ih (Rat.not_le.mp a)

theorem enclose (h : 0 < x) : ∃ u v, big u ≤ big v*x ∧ big v*x < big (u+1) := by
  obtain ⟨v,e⟩ := large x⁻¹
  have a := Rat.mul_lt_mul_of_pos_left e h
  rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt h), Rat.mul_comm x] at a
  obtain ⟨j,k⟩ := large (big v*x)
  obtain ⟨u,b,c⟩ := cross (Rat.le_of_lt a) k
  exact ⟨u,v,b,c⟩

/-- An integral exponent stored as the difference of two naturals. -/
structure Window (x : Rat) where
  top : Nat
  bot : Nat
  lo : big top ≤ big bot*x
  hi : big bot*x < big (top+1)

noncomputable def select (x : Rat) (h : 0 < x) : Window x :=
  Classical.choice (show Nonempty (Window x) by
    obtain ⟨u,v,a,b⟩ := enclose h
    exact ⟨u,v,a,b⟩)

def Window.height (D : Window x) := (D.top:Rat) - (D.bot:Rat)

theorem cancel_index (h : big u < big (v+1)) : (u:Rat) ≤ v := by
  apply Rat.natCast_le_natCast.mpr
  by_cases k : v+1 ≤ u
  · exact False.elim (Rat.not_lt.mpr (big_mono k) h)
  omega

theorem Window.below (D : Window x) (h : big a ≤ big b*x) :
    (a:Rat) - (b:Rat) ≤ D.height := by
  have f := Rat.mul_le_mul_of_nonneg_left h (big_nn D.bot)
  have g := Rat.mul_lt_mul_of_pos_left D.hi (big_pos b)
  have l : big (D.bot+a) < big (b+D.top+1) := by
    rw [Nat.add_assoc, ← big_prod, ← big_prod]
    grind
  have k := cancel_index l
  rw [Rat.natCast_add, Rat.natCast_add] at k
  unfold height
  grind

theorem big_lt (i : Nat) : big i < big (i+1) := by
  rw [← big_prod]
  have h := big_pos i
  rw [show big 1 = 2 from rfl]
  grind

theorem Window.above (D : Window x) (h : big b*x ≤ big a) :
    D.height ≤ (a:Rat) - (b:Rat) := by
  have f := Rat.mul_le_mul_of_nonneg_left h (big_nn D.bot)
  have g := Rat.mul_le_mul_of_nonneg_left D.lo (big_nn b)
  have l : big (b+D.top) < big (D.bot+a+1) := by
    have q := big_lt (D.bot+a)
    rw [← big_prod] at q
    rw [← big_prod]
    grind
  have k := cancel_index l
  rw [Rat.natCast_add, Rat.natCast_add] at k
  unfold height
  grind

theorem Window.monotone (D : Window x) (E : Window y) (h : x ≤ y) :
    D.height ≤ E.height := E.below
  (Rat.le_trans D.lo (Rat.mul_le_mul_of_nonneg_left h (big_nn _)))

theorem Window.product (D : Window x) (E : Window y) (F : Window z) (eq : z=x*y) :
    D.height + E.height ≤ F.height ∧ F.height ≤ D.height + E.height + 2 := by
  subst z
  have g := product_mono (big_nn _) (Rat.le_trans (big_nn _) E.lo) D.lo E.lo
  have h := product_mono (Rat.le_trans (big_nn _) D.lo) (big_nn _)
    (Rat.le_of_lt D.hi) (Rat.le_of_lt E.hi)
  have i : big (D.top+E.top) ≤ big (D.bot+E.bot)*(x*y) := by
    rw [← big_prod,← big_prod]
    grind
  have j : big (D.bot+E.bot)*(x*y) ≤ big ((D.top+1)+(E.top+1)) := by
    rw [← big_prod,← big_prod]
    grind
  have l := F.below i
  have r := F.above j
  simp only [Rat.natCast_add,height] at l r ⊢
  grind

noncomputable def lg (k : Nat) (x : Rat) : Rat :=
  if hx : 0 < x then (k:Rat)⁻¹ * (select (x^k) (Rat.pow_pos hx)).height else 0

def prec (k : Nat) := (k:Rat)⁻¹ * 2

theorem prec_pos (hk : 0 < k) : 0 < prec k :=
  Rat.mul_pos (Rat.inv_pos.mpr (rn hk)) (by decide)

theorem lg_scale (hk : 0 < k) (hx : 0 < x) :
    (k:Rat)*lg k x = (select (x^k) (Rat.pow_pos hx)).height := by
  rw [lg,dite_eq_left hx,← Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt (rn hk)),Rat.one_mul]

theorem lg_mono (hk : 0 < k) (hx : 0 < x) (e : x ≤ y) : lg k x ≤ lg k y := by
  have hy : 0 < y := by grind
  apply Rat.le_of_mul_le_mul_left _ (rn hk)
  rw [lg_scale hk hx,lg_scale hk hy]
  exact Window.monotone _ _ (pow_mon k (Rat.le_of_lt hx) e)

theorem lg_mul (hk : 0 < k) (hx : 0 < x) (hy : 0 < y) :
    lg k x + lg k y ≤ lg k (x*y) ∧ lg k (x*y) ≤ lg k x + lg k y + prec k := by
  let D := select (x^k) (Rat.pow_pos hx)
  let E := select (y^k) (Rat.pow_pos hy)
  let F := select ((x*y)^k) (Rat.pow_pos (Rat.mul_pos hx hy))
  have h : D.height + E.height ≤ F.height ∧ F.height ≤ D.height + E.height + 2 := by
    exact D.product E F (prod_pow x y k)
  have p := Rat.le_of_lt (Rat.inv_pos.mpr (rn hk))
  have a := Rat.mul_le_mul_of_nonneg_left h.1 p
  have b := Rat.mul_le_mul_of_nonneg_left h.2 p
  rw [lg,dite_eq_left hx,lg,dite_eq_left hy,lg,dite_eq_left (Rat.mul_pos hx hy),prec]
  change (k:Rat)⁻¹*D.height + (k:Rat)⁻¹*E.height ≤ (k:Rat)⁻¹*F.height ∧
    (k:Rat)⁻¹*F.height ≤ (k:Rat)⁻¹*D.height+(k:Rat)⁻¹*E.height+(k:Rat)⁻¹*2
  grind

theorem lg_dyadic (hk : 0 < k) (hx : 0 < x) (h : big v*x = big u) :
    lg k x = (u:Rat) - (v:Rat) := by
  let D := select (x^k) (Rat.pow_pos hx)
  have eq : big (v*k)*x^k = big (u*k) := by
    rw [← power_big,← power_big,← prod_pow,h]
  have a := D.below (a:=u*k) (b:=v*k) (by rw [eq]; exact Rat.le_refl)
  have b := D.above (a:=u*k) (b:=v*k) (by rw [eq]; exact Rat.le_refl)
  rw [Rat.natCast_mul,Rat.natCast_mul] at a b
  have e : (k:Rat)*lg k x = D.height := lg_scale hk hx
  have h₀ := rn hk
  have z : (k:Rat) * (lg k x - ((u:Rat)-(v:Rat))) = 0 := by grind
  have q := congrArg (fun t ↦ (k:Rat)⁻¹*t) z
  rw [← Rat.mul_assoc,Rat.inv_mul_cancel _ (Rat.ne_of_gt h₀)] at q
  grind

theorem lg_big (hk : 0 < k) (m : Nat) : lg k (big m) = (m:Rat) := by
  have h := lg_dyadic hk (big_pos m) (v:=0) (u:=m) (by rw [big0,Rat.one_mul])
  grind

theorem lg_one (hk : 0 < k) : lg k 1 = 0 := lg_big hk 0

theorem lg_tiny (hk : 0 < k) (m : Nat) : lg k (tiny m) = -(m:Rat) := by
  have h := lg_dyadic hk (tiny_pos m) (v:=m) (u:=0) (two_one m)
  grind

theorem lg_power (hk : 0 < k) (hx : 0 < x) (n : Nat) :
    (n:Rat) * lg k x ≤ lg k (x^n) ∧
      lg k (x^n) ≤ (n:Rat) * (lg k x + prec k) := by
  induction n with
  | zero =>
    rw [Rat.pow_zero,lg_one hk]
    grind
  | succ n ih =>
    have h := lg_mul hk (Rat.pow_pos (n:=n) hx) hx
    rw [Rat.pow_succ,Rat.natCast_add]
    grind

/-- Generic finite product, with no decidable equality or order required. -/
def prod : List K → (K → Rat) → Rat
  | [], _ => 1
  | i::xs, f => f i * prod xs f

variable {xs : List K} {f : K → Rat}

theorem prod_pos (h : ∀ i ∈ xs, 0 < f i) : 0 < prod xs f := by
  induction xs with
  | nil => exact (show (0:Rat) < 1 by decide)
  | cons i xs ih =>
    exact Rat.mul_pos (h _ (by simp)) (ih (fun j k ↦ h _ (List.mem_cons_of_mem _ k)))

theorem lg_prod (hk : 0 < k) (h : ∀ i ∈ xs, 0 < f i) :
    (Mass.count xs fun i ↦ lg k (f i)) ≤ lg k (prod xs f) ∧
    lg k (prod xs f) ≤ (Mass.count xs fun i ↦ lg k (f i)) + (xs.length:Rat)*prec k := by
  induction xs with
  | nil => rw [Mass.count_nil,prod,lg_one hk,List.length_nil]; grind
  | cons i xs ih =>
    have b (j) (e : j ∈ xs) := h j (List.mem_cons_of_mem i e)
    have d := ih b
    have m := lg_mul hk (h i (by simp)) (prod_pos b)
    rw [Mass.count_cons,prod,List.length_cons,Rat.natCast_add]
    grind

theorem am_step (hy : 0 ≤ y) (hz : 0 ≤ z) (h : x+(n:Rat)*y ≤ ((n:Rat)+1)*z) :
    x*y^n ≤ z^(n+1) := by
  have p := Rat.mul_le_mul_of_nonneg_right h (Rat.pow_nonneg (n:=n) hy)
  rcases (Rat.le_total : z ≤ y ∨ y ≤ z) with e | e
  · have r := (slope n hz e).2
    rw [Rat.pow_succ y] at r
    grind
  · have r := (slope n hy e).1
    rw [Rat.pow_succ y] at r
    grind

theorem mean_on (xs : List K) (f : K → Rat) :
    ∃ t, Mass.count xs f = (xs.length:Rat)*t := by
  by_cases e : xs = []
  · exact ⟨0,by rw [e,Mass.count_nil,Rat.mul_zero]⟩
  refine ⟨Mass.uniform xs e f,?_⟩
  rw [Mass.uniform_eval,← size_cast,← Rat.mul_assoc,
    Rat.mul_inv_cancel _ (Rat.ne_of_gt (Mass.size_pos e)),Rat.one_mul]

theorem am_gm (h : ∀ i ∈ xs, 0 ≤ f i) (hy : 0 ≤ y)
    (p : Mass.count xs f ≤ (xs.length:Rat)*y) : prod xs f ≤ y^xs.length := by
  induction xs generalizing y with
  | nil => rw [prod,List.length_nil,Rat.pow_zero]; exact Rat.le_refl
  | cons x xs ih =>
    have a := h _ (List.mem_cons_self ..)
    have b (i) (e : i ∈ xs) := h i (List.mem_cons_of_mem x e)
    by_cases e : xs = []
    · subst xs
      simp only [Mass.count_cons,Mass.count_nil,List.length_cons,List.length_nil] at p
      rw [prod,prod,List.length_cons,List.length_nil,Rat.pow_succ,Rat.pow_zero]
      grind
    let t := Mass.uniform xs e f
    have m : (xs.length:Rat)*t = Mass.count xs f := by
      unfold t
      rw [Mass.uniform_eval,← size_cast,← Rat.mul_assoc,
        Rat.mul_inv_cancel _ (Rat.ne_of_gt (Mass.size_pos e)),Rat.one_mul]
    have nn : 0 ≤ t := by
      rw [show t = _ from Mass.uniform_eval xs e f]
      apply Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr (Mass.size_pos e)))
      rw [← (Mass.count xs).zero]
      exact Sample.count_le _ _ _ (fun i hi ↦ b i hi)
    rw [Mass.count_cons,List.length_cons,Rat.natCast_add,← m] at p
    rw [prod,List.length_cons]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (ih b nn (by rw [m]; exact Rat.le_refl)) a)
      (am_step nn hy p)

/-- If a uniform list of positive weights has mean at most one then
the sum of their lower-rounded binary logarithms is nonpositive. -/
theorem log_sum (hk : 0 < k) (h : ∀ i ∈ xs, 0 < f i)
    (p : Mass.count xs f ≤ (xs.length:Rat)) :
    (Mass.count xs fun i ↦ lg k (f i)) ≤ 0 := by
  have e := am_gm (fun i hi ↦ Rat.le_of_lt (h i hi)) (show (0:Rat) ≤ 1 by decide)
    (by rw [Rat.mul_one]; exact p)
  rw [opower] at e
  exact Rat.le_trans (lg_prod hk h).1
    (by simpa only [lg_one hk] using lg_mono hk (prod_pos h) e)

theorem lg_inv (hk : 0 < k) (hx : 0 < x) :
    lg k x + lg k x⁻¹ ≤ 0 ∧ 0 ≤ lg k x + lg k x⁻¹ + prec k := by
  have z := lg_mul hk hx (Rat.inv_pos.mpr hx)
  rwa [Rat.mul_inv_cancel _ (Rat.ne_of_gt hx),lg_one hk] at z

theorem ratio_lower (hk : 0 < k) (hx : 0 < x) (hy : 0 < y) :
    lg k x - lg k y - prec k ≤ lg k (x*y⁻¹) := by
  have a := (lg_inv hk hy).2
  have b := (lg_mul hk hx (Rat.inv_pos.mpr hy)).1
  grind

theorem relative_entropy (hk : 0 < k) (h : ∀ i ∈ xs, 0 < f i)
    (hy : 0 < y) (p : Mass.count xs f ≤ (xs.length:Rat)*y) :
    (Mass.count xs fun i ↦ lg k (f i)) ≤ (xs.length:Rat)*(lg k y + prec k) := by
  have q := Rat.inv_pos.mpr hy
  have u : (Mass.count xs fun i ↦ f i * y⁻¹) ≤ (xs.length:Rat) := by
    rw [Mass.right]
    have t := Rat.mul_le_mul_of_nonneg_right p (Rat.le_of_lt q)
    rwa [Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt hy),Rat.mul_one] at t
  have r := log_sum hk (fun i hi ↦ Rat.mul_pos (h i hi) q) u
  have a := Sample.count_le xs _ _ (fun i hi ↦ ratio_lower hk (h i hi) hy)
  rw [Mass.sub,Mass.sub,Color.size_const,Color.size_const] at a
  grind

end Branching.Program.Logarithm
