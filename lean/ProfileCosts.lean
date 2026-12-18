import CertificateInfo

/-!
# Charges under smoothed binary marginals

Everything is rational. A sampling profile is chosen below the smoothed
marginals. Its cross entropy differs from the true marginal entropy by a
uniform small amount. Even when a symbol is deterministic, both pinning
probabilities are strictly positive.
-/
namespace Branching.Program.Information

open Logarithm Certificate Branching.Program.Dyadic Color
open scoped Classical

variable {x y t r p u : Rat} {n k m : Nat}

theorem near_scale (ht : 0 < t) (l : t ≤ x) :
    ∃ j : Nat, 0 < j ∧ (j:Rat)*t ≤ x ∧ x ≤ 2*(j:Rat)*t := by
  have i := Rat.inv_mul_cancel _ (Rat.ne_of_gt ht)
  have a : 1 ≤ t⁻¹*x := by
    have h := Rat.mul_le_mul_of_nonneg_left l (Rat.le_of_lt (Rat.inv_pos.mpr ht))
    grind
  obtain ⟨s,b⟩ := large (t⁻¹*x)
  obtain ⟨d,c,e⟩ := cross a b
  have f := Rat.mul_le_mul_of_nonneg_right c (Rat.le_of_lt ht)
  have g := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt e) (Rat.le_of_lt ht)
  have z : t⁻¹*x*t = x := by rw [Rat.mul_assoc,Rat.mul_comm x,←Rat.mul_assoc,i,Rat.one_mul]
  rw [eq_exp, Rat.pow_succ,←eq_exp] at g
  refine ⟨2^d,p2 d,?_⟩
  rw [←big_cast]
  grind

theorem tangent (m : Nat) (hx : 0 ≤ x) (l : x ≤ 1) :
    (m:Rat)*(1-x)*x^m ≤ 1-x^m ∧ 1-x^m ≤ (m:Rat)*(1-x) := by
  cases m with
  | zero => rw [Rat.pow_zero]; grind
  | succ m =>
    have h := slope m hx l
    rw [opower,opower] at h
    have a := Rat.mul_le_mul_of_nonneg_left l (Rat.pow_nonneg (n:=m) hx)
    have b := Rat.mul_le_mul_of_nonneg_left a
      (Rat.mul_nonneg (Rat.le_of_lt (s_pos m)) (show 0 ≤ 1-x by grind))
    rw [Rat.natCast_add] at b ⊢
    rw [Rat.pow_succ]
    rw [Rat.pow_succ] at h
    grind

theorem log_loss (hk : 0 < k) (hx : 0 < x) (l : x ≤ 1) :
    1-x ≤ 2*(-lg k x) := by
  by_cases lt : x < 1
  · obtain ⟨j,hj,c,d⟩ := near_scale (show 0 < 1-x by grind) (show 1-x ≤ 1 by grind)
    have a := (tangent (2*j) (Rat.le_of_lt hx) l).1
    have b := Rat.mul_le_mul_of_nonneg_right d (Rat.pow_nonneg (n:=2*j) (Rat.le_of_lt hx))
    have h : x^(2*j) ≤ tiny 1 := by
      rw [Rat.natCast_mul] at a
      have : (2:Rat)*tiny 1 = 1 := two_one 1
      grind
    have z := lg_mono hk (Rat.pow_pos hx) h
    rw [lg_tiny hk] at z
    have e := (lg_power hk hx (2*j)).1
    rw [Rat.natCast_mul] at e
    apply Rat.le_of_mul_le_mul_left _ (rn hj)
    grind
  have : x = 1 := by grind
  rw [this,lg_one hk]
  grind

theorem log_small (hk : 0 < k) (ht : 0 ≤ t) (l : 2*t ≤ 1) :
    -4*t - prec k ≤ lg k (1-t) := by
  have hx : 0 < 1-t := by grind
  by_cases p : 0 < t
  · obtain ⟨j,hj,c,d⟩ := near_scale (show 0 < 2*t by grind) l
    have a := (tangent j (Rat.le_of_lt hx) (show 1-t ≤ 1 by grind)).2
    have h : tiny 1 ≤ (1-t)^j := by
      have : (2:Rat)*tiny 1 = 1 := two_one 1
      grind
    have z := lg_mono hk (tiny_pos _) h
    rw [lg_tiny hk] at z
    have e := (lg_power hk hx j).2
    apply Rat.le_of_mul_le_mul_left _ (rn hj)
    grind
  have : t = 0 := by grind
  rw [this, show (1:Rat)-0 = 1 by grind,lg_one hk]
  have := prec_pos hk
  grind

theorem log_discount (hk : 0 < k) (ht : 0 ≤ t) (l : 2*t ≤ 1)
    (hx : 0 < x) (h : x*(1-t) ≤ y) :
    lg k x - lg k y ≤ 4*t + prec k := by
  have a : 0 < 1-t := by grind
  have b := (lg_mul hk hx a).1
  have c := lg_mono hk (Rat.mul_pos hx a) h
  have d := log_small hk ht l
  grind

theorem cut_root (h₀ : tiny (n+1) ≤ u) (h₁ : u ≤ 1) (s : Nat) :
    ∃ f g : Rat, 1 ≤ 2*f ∧ f ≤ g ∧ g ≤ 1 ∧
      f^(n+1) ≤ u ∧ u ≤ g^(n+1) ∧ g-f ≤ tiny s := by
  have z : 2*tiny 1 = 1 := two_one 1
  induction s with
  | zero =>
    refine ⟨tiny 1,1,?_⟩
    rw [power_tiny,Nat.one_mul,opower,tiny0]
    grind
  | succ s ih =>
    obtain ⟨f,g,a,b,c,d,e,h⟩ := ih
    have l : tiny s = 2*tiny (s+1) := by
      rw [←tiny_prod,Rat.mul_comm (tiny s),← Rat.mul_assoc,z,Rat.one_mul]
    let y := tiny 1*(f+g)
    have m : 2*y = f+g := by rw [show y=tiny 1*(f+g) by rfl,←Rat.mul_assoc,z,Rat.one_mul]
    by_cases j : y^(n+1) ≤ u
    · exact ⟨y,g,by grind⟩
    exact ⟨f,y,by grind⟩

theorem small_dyadic (hy : 0 < y) (x : Rat) :
    ∃ s : Nat, x*tiny s ≤ y := by
  obtain ⟨s,k⟩ := large (x*y⁻¹)
  have q := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt k) (Rat.le_of_lt hy)
  rw [Rat.mul_assoc, Rat.inv_mul_cancel _ (Rat.ne_of_gt hy), Rat.mul_one] at q
  have p := Rat.mul_le_mul_of_nonneg_left q (tiny_nn s)
  rw [←Rat.mul_assoc, Rat.mul_comm (tiny s) (big s), two_one] at p
  exact ⟨s,by grind⟩

theorem choose_root (h₀ : tiny (n+1) ≤ u) (h₁ : u ≤ 1) (hr : 0 < r) :
    ∃ f : Rat, 1 ≤ 2*f ∧ f ≤ 1 ∧ f^(n+1) ≤ u ∧ u ≤ f^(n+1)+r := by
  obtain ⟨s,b⟩ := small_dyadic hr ((n:Rat)+1)
  obtain ⟨f,g,a,l,c,d,e,h⟩ := cut_root h₀ h₁ s
  have z := (slope n (show 0 ≤ f by grind) l).2
  have k := pow_mon n (show 0 ≤ g by grind) c
  rw [opower] at k
  have m : 0 ≤ (n:Rat)+1 := by grind
  have p := Rat.mul_le_mul_of_nonneg_left k
    (Rat.mul_nonneg m (show 0 ≤ g-f by grind))
  have q := Rat.mul_le_mul_of_nonneg_left h m
  exact ⟨f,by grind⟩

/-- Parameters for the smoothing. There is no dependence on the input list. -/
structure Resolution (n k : Nat) (r : Rat) : Prop where
  degree : 8 ≤ n
  fine : 0 < k
  positive : 0 < r
  small : 32*((n:Rat)+1)*r ≤ 1
  above : tiny (n+1) ≤ r

variable (D : Resolution n k r)

namespace Resolution

theorem nonzero (D : Resolution n k r) : 0 < n := by have := D.degree; omega

theorem degree_bound (D : Resolution n k r) : 8 ≤ (n:Rat) :=
  Rat.natCast_le_natCast.mpr D.degree

theorem cap (D : Resolution n k r) : 32*r ≤ 1 := by
  have := D.positive
  have := D.small
  have := Rat.mul_nonneg (Rat.le_of_lt (rn D.nonzero)) (Rat.le_of_lt D.positive)
  grind

end Resolution

def smooth (r x : Rat) := (1-2*r)*x+r

structure Root (n : Nat) (r x f : Rat) : Prop where
  base : 1 ≤ 2*f
  top : f ≤ 1
  hi : f^(n+1) ≤ smooth r x
  lo : smooth r x ≤ f^(n+1)+r*r

include D in
theorem exists_root (hx : 0 ≤ x) (lx : x ≤ 1) : ∃ f, Root n r x f := by
  have a : 0 ≤ 1-2*r := by have := D.cap; grind
  have b := Rat.mul_nonneg a hx
  have c := Rat.mul_le_mul_of_nonneg_left lx a
  have z := D.positive
  have h₀ : tiny (n+1) ≤ smooth r x := by have := D.above; unfold smooth; grind
  have h₁ : smooth r x ≤ 1 := by unfold smooth; grind
  obtain ⟨f,j,g,h,l⟩ := choose_root h₀ h₁ (Rat.mul_pos z z)
  exact ⟨f,j,g,h,l⟩

variable {f g : Rat}

namespace Root
variable (A : Root n r x f)
include A

theorem positive : 0 < f := by have := A.base; grind

theorem pos : 0 < f^(n+1) := Rat.pow_pos A.positive

include D

theorem interval (hx : 0 ≤ x) (lx : x ≤ 1) :
    (1-2*r)*x ≤ f^(n+1) ∧ f^(n+1) ≤ x+r ∧
    r ≤ 2*f^(n+1) ∧ f^(n+1) ≤ 1-r := by
  have z := D.cap
  have p := D.positive
  have a := Rat.mul_le_mul_of_nonneg_left lx (show 0 ≤ 1-2*r by grind)
  have b := Rat.mul_nonneg (show 0 ≤ 1-2*r by grind) hx
  have c := Rat.mul_le_mul_of_nonneg_right z (Rat.le_of_lt p)
  have d := Rat.mul_nonneg (Rat.le_of_lt p) hx
  have e := A.lo
  have h := A.hi
  unfold smooth at e h
  grind

theorem gain (hx : 0 ≤ x) (lx : x ≤ 1) :
    smooth r x ≤ f^n := by
  obtain ⟨_,_,h,l⟩ := A.interval D hx lx
  have u : r ≤ 4*f^(n+1)*(1-f^(n+1)) := by
    have a := D.positive
    by_cases c : 2*f^(n+1) ≤ 1
    · have b := Rat.mul_le_mul_of_nonneg_right c (Rat.le_of_lt A.pos)
      grind
    have b := Rat.mul_le_mul_of_nonneg_right (Rat.not_le.mp c |> Rat.le_of_lt)
      (show 0 ≤ 1-f^(n+1) by grind)
    grind
  have p := Rat.le_of_lt D.positive
  have j := Rat.mul_le_mul_of_nonneg_right D.small p
  have v := (tangent (n+1) (Rat.le_of_lt A.positive) A.top).2
  rw [Rat.natCast_add] at v
  have b := Rat.mul_le_mul_of_nonneg_left v (Rat.le_of_lt A.pos)
  have e : r*r ≤ f^(n+1)*(1-f) := by
    apply Rat.le_of_mul_le_mul_left _ (s_pos n)
    rw [Rat.natCast_add]
    have := Rat.mul_nonneg (Rat.le_of_lt (rn D.nonzero)) (Rat.mul_nonneg p p)
    have := Rat.mul_nonneg p p
    grind
  have a := Rat.mul_le_mul_of_nonneg_left A.top
    (Rat.pow_nonneg (n:=n) (Rat.le_of_lt A.positive))
  rw [Rat.mul_one,←Rat.pow_succ] at a
  have d := Rat.mul_le_mul_of_nonneg_right a (show 0 ≤ 1-f by have := A.top; grind)
  have w := A.lo
  rw [Rat.pow_succ] at d e w
  grind

omit D in
theorem floor_log (hk : 0 < k) : -lg k (f^(n+1)) ≤ (n:Rat)+1 := by
  have v : 2*tiny 1 = 1 := two_one 1
  have b := pow_mon (n+1) (tiny_nn 1) (show tiny 1 ≤ f by have := A.base; grind)
  rw [power_tiny,Nat.one_mul] at b
  have h := lg_mono hk (tiny_pos _) b
  rw [lg_tiny hk,Rat.natCast_add] at h
  grind

theorem ceiling_log : 0 ≤ -lg k (f^(n+1)) := by
  have e := pow_mon (n+1) (Rat.le_of_lt A.positive) A.top
  rw [opower] at e
  have a := lg_mono D.fine A.pos e
  rw [lg_one D.fine] at a
  grind

theorem loss {m z : Rat} (hm : 0 < m) (hz : 0 < z) (eq : z*x = m)
    (hx : 0 ≤ x) (lx : x ≤ 1) :
    -lg k (f^(n+1)) ≤ lg k z - lg k m + 8*r + 2*prec k := by
  have a := Rat.mul_le_mul_of_nonneg_left (A.interval D hx lx).1 (Rat.le_of_lt hz)
  have b : m*(1-2*r) ≤ z*f^(n+1) := by rw [←eq]; grind
  have c := log_discount D.fine (show 0 ≤ 2*r by have := D.positive; grind)
    (show 2*(2*r) ≤ 1 by have := D.cap; grind) hm b
  have d := (lg_mul D.fine hz A.pos).2
  grind

end Root

theorem two_masses (A : Root n r x f) (B : Root n r y g) (z : x+y=1) :
    f^(n+1)+g^(n+1) ≤ 1 := by
  have a := A.hi
  have b := B.hi
  have c := congrArg (fun w ↦ (1-2*r)*w) z
  unfold smooth at a b
  grind

include D in
theorem pin_slack (A : Root n r x f) (B : Root n r y g) (z : x+y=1) :
    ∃ t : Rat, 0 ≤ t ∧ 2*t ≤ 1 ∧ f^(n+1)*(1-t) ≤ 1-g^n ∧
                       f^(n+1)*t ≤ g^n*(1-g) := by
  have q := two_masses A B z
  have d := A.pos
  by_cases e : f^(n+1) ≤ 1-g^n
  · refine ⟨0,by grind,by grind,by grind,?_⟩
    rw [Rat.mul_zero]
    exact Rat.mul_nonneg (Rat.pow_nonneg (Rat.le_of_lt B.positive))
      (show 0 ≤ 1-g by have := B.top; grind)
  let t := (f^(n+1)-(1-g^n))*(f^(n+1))⁻¹
  have eq : f^(n+1)*t = f^(n+1)-(1-g^n) := by
    unfold t
    rw [Rat.mul_comm (f^(n+1)),Rat.mul_assoc,
      Rat.inv_mul_cancel _ (Rat.ne_of_gt d), Rat.mul_one]
  have h := curve D.nonzero (Rat.le_of_lt B.positive) B.top
  have a := Rat.mul_le_mul_of_nonneg_left q (Rat.le_of_lt (rn D.nonzero))
  have b := Rat.mul_le_mul_of_nonneg_right D.degree_bound
    (show 0 ≤ f^(n+1)-(1-g^n) by grind)
  refine ⟨t,Rat.le_of_mul_le_mul_left (by grind) d,
    Rat.le_of_mul_le_mul_left (by grind) d,by grind,?_⟩
  rw [Rat.pow_succ g] at q
  grind

include D in
theorem pin_is_pos (A : Root n r x f) (B : Root n r y g) (z : x+y=1) :
    0 < 1-g^n := by
  obtain ⟨t,_,h,b,_⟩ := pin_slack D A B z
  have := Rat.mul_pos A.pos (show 0 < 1-t by grind)
  grind

theorem opposite_log (hk : 0 < k) (B : Root n r y g) :
    ((n:Rat)+1)*(1-g) ≤ 2*(-lg k (g^(n+1))+((n:Rat)+1)*prec k) := by
  have a := Rat.mul_le_mul_of_nonneg_left (log_loss hk B.positive B.top)
    (Rat.le_of_lt (s_pos n))
  have b := (lg_power hk B.positive (n+1)).2
  rw [Rat.natCast_add] at a b
  grind

include D in
theorem weighted_slack (A : Root n r x f) (B : Root n r y g) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (z : x+y=1) (ht : 0 ≤ t) (h : f^(n+1)*t ≤ g^n*(1-g)) :
    x*((n:Rat)+1)*t ≤ 8*y*(-lg k (g^(n+1))) + 8*((n:Rat)+1)*(r+prec k) := by
  have lx : x ≤ 1 := by grind
  have ly : y ≤ 1 := by grind
  have i := (A.interval D hx lx).1
  have z' := D.cap
  have j := Rat.mul_le_mul_of_nonneg_right z' hx
  have l := Rat.mul_le_mul_of_nonneg_right (show x ≤ 2*f^(n+1) by grind) ht
  have e := Rat.mul_le_mul_of_nonneg_left B.base (Rat.pow_nonneg (n:=n) (Rat.le_of_lt B.positive))
  have a : g^n ≤ 2*g^(n+1) := by rw [Rat.pow_succ]; grind
  have b := Rat.mul_le_mul_of_nonneg_right a (show 0 ≤ 1-g by have := B.top; grind)
  have c := Rat.mul_le_mul_of_nonneg_left
    (show x*t ≤ 4*g^(n+1)*(1-g) by grind) (Rat.le_of_lt (s_pos n))
  have d := Rat.mul_le_mul_of_nonneg_left (opposite_log D.fine B) (Rat.le_of_lt B.pos)
  have u := B.interval D hy ly
  have v := Rat.mul_le_mul_of_nonneg_right u.2.1 (B.ceiling_log D)
  have w := Rat.mul_le_mul_of_nonneg_left (B.floor_log D.fine) (Rat.le_of_lt D.positive)
  have q := Rat.mul_le_mul_of_nonneg_right
    (show g^(n+1) ≤ 1 by have := D.positive; grind)
    (Rat.mul_nonneg (Rat.le_of_lt (s_pos n)) (Rat.le_of_lt (prec_pos D.fine)))
  rw [Rat.natCast_add] at q c
  grind

def clip (x : Rat) : Rat := if 0 ≤ x then x else 0

theorem clip_ge (x : Rat) : 0 ≤ clip x ∧ x ≤ clip x := by
  unfold clip
  split <;> grind

include D in
theorem charge (A : Root n r x f) (B : Root n r y g) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (z : x+y=1) :
    x * clip ((n:Rat)*lg k (f^(n+1))-((n:Rat)+1)*lg k (1-g^n)) ≤
      x*(-lg k (f^(n+1))) + 32*y*(-lg k (g^(n+1))) + 33*((n:Rat)+1)*(r+prec k) := by
  have h : 0 ≤ (n:Rat)+1 := by grind
  have a := prec_pos D.fine
  have b := D.positive
  have c := Rat.mul_nonneg h (Rat.le_of_lt a)
  have d := Rat.mul_nonneg h (Rat.le_of_lt b)
  by_cases e : 0 ≤ (n:Rat)*lg k (f^(n+1))-((n:Rat)+1)*lg k (1-g^n)
  · obtain ⟨t,u,l,v,w⟩ := pin_slack D A B z
    have p := Rat.mul_le_mul_of_nonneg_left (log_discount D.fine u l A.pos v)
      (Rat.mul_nonneg hx h)
    have q := weighted_slack D A B hx hy z u w
    have j := Rat.mul_le_mul_of_nonneg_right (show x ≤ 1 by grind) c
    rw [clip,ite_eq_left e]
    grind
  have i := Rat.mul_nonneg hx (A.ceiling_log D)
  have j := Rat.mul_nonneg hy (B.ceiling_log D)
  rw [clip,ite_eq_right e]
  grind

variable {K : Type}

/-- A marginal for each input coordinate, before smoothing. -/
structure Marginal (K : Type) where
  q : K → Bool → Rat
  nn : ∀ i e, 0 ≤ q i e
  full : ∀ i, q i false + q i true = 1

namespace Marginal
variable (Q : Marginal K)

theorem both (i : K) (e : Bool) : Q.q i e + Q.q i (!e) = 1 := by
  cases e
  · exact Q.full i
  · rw [Rat.add_comm]; exact Q.full i

theorem le (i : K) (e : Bool) : Q.q i e ≤ 1 := by
  have := Q.both i e
  have := Q.nn i (!e)
  grind

theorem build (D : Resolution n k r) :
    ∃ A : Profile K n, Strong A ∧ ∀ i e, Root n r (Q.q i e) (A.f i e) := by
  let f := fun (i : K) e ↦ Classical.choose (exists_root D (Q.nn i e) (Q.le i e))
  have h (i : K) (e : Bool) : Root n r (Q.q i e) (f i e) :=
    Classical.choose_spec (exists_root D (Q.nn i e) (Q.le i e))
  have u (i : K) : 1 ≤ (f i false)^n+(f i true)^n := by
    have a := (h i false).gain D (Q.nn _ _) (Q.le _ _)
    have b := (h i true).gain D (Q.nn _ _) (Q.le _ _)
    have c := congrArg (fun w ↦ (1-2*r)*w) (Q.full i)
    unfold smooth at a b
    grind
  let A : Profile K n := ⟨f,fun i e ↦ Rat.le_of_lt (h i e).positive,
    fun i e ↦ (h i e).top, fun i ↦ two_masses (h i _) (h i _) (Q.full i),u⟩
  exact ⟨A,fun i e ↦ ⟨(h i e).pos,pin_is_pos D (h i e) (h i (!e)) (Q.both i e)⟩,h⟩

theorem charges (D : Resolution n k r) (A : Profile K n)
    (h : ∀ i e, Root n r (Q.q i e) (A.f i e)) (i : K) :
    Q.q i false * clip (cost k A i false) + Q.q i true * clip (cost k A i true) ≤
    33*(Q.q i false*(-lg k (A.p i false)) + Q.q i true*(-lg k (A.p i true))) +
      66*((n:Rat)+1)*(r+prec k) := by
  have a := charge D (h i false) (h i true) (Q.nn i false) (Q.nn i true) (Q.full i)
  have b := charge D (h i true) (h i false) (Q.nn i true) (Q.nn i false) (Q.both i true)
  simp only [cost,Profile.p,Profile.pin,Profile.allow,Bool.not_false,Bool.not_true] at *
  grind

end Marginal
end Branching.Program.Information
