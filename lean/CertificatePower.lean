import DyadicCosts

/-!
# A rational two-section inequality for random subcubes

For n positive, replace a marginal probability by f^(n+1) and use f^n
as the probability that the corresponding symbol is allowed. The two
marginal masses may sum to less than one. The inequalities give a
root-free form of the exponent n/(n+1), at arbitrary positive n.
-/
namespace Branching.Program.Certificate

open Color Branching.Program.Dyadic

variable {n : Nat} {a b c d f g t x y z u v : Rat}

theorem rn (hn : 0 < n) : 0 < (n:Rat) := by
  cases n with
  | zero => omega
  | succ r => exact s_pos _

theorem zpower (hn : 0 < n) : (0:Rat)^n = 0 := by
  cases n with
  | zero => omega
  | succ r => rw [Rat.pow_succ,Rat.mul_zero]

theorem opower (n : Nat) : (1:Rat)^n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Rat.pow_succ,Rat.mul_one,ih]

theorem trivial_zero (hn : 0 < n) (ha : 0 ≤ a) (h : a^n ≤ 0) : a = 0 := by
  have neg : ¬ 0 < a := fun h' ↦ Rat.not_lt.mpr h (Rat.pow_pos h')
  have : 0 < (n : Rat) := rn hn
  grind

/-- If a/A and b/B both have nth power at most t then the same
holds after adding the numerators and the denominators separately. -/
def Cap (n : Nat) (t a b : Rat) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ a^n ≤ b^n*t

namespace Cap

theorem scale (h : Cap n t a b) (hc : 0 ≤ c) : Cap n t (c*a) (c*b) := by
  refine ⟨Rat.mul_nonneg hc h.1,Rat.mul_nonneg hc h.2.1,?_⟩
  rw [prod_pow,prod_pow,Rat.mul_assoc]
  exact Rat.mul_le_mul_of_nonneg_left h.2.2 (Rat.pow_nonneg hc)

theorem widen (h : Cap n t a b) (ht : 0 ≤ t) (e : b ≤ c) : Cap n t a c :=
  ⟨h.1,Rat.le_trans h.2.1 e,Rat.le_trans h.2.2
    (Rat.mul_le_mul_of_nonneg_right (pow_mon n h.2.1 e) ht)⟩

theorem add_side (h : Cap n t a b) (k : Cap n t c d) (hb : 0 < b)
    (e : b*c ≤ a*d) : Cap n t (a+c) (b+d) := by
  have ha := h.1
  have hc := k.1
  have hd := k.2.1
  have u : 0 ≤ a+c := by grind
  have v : 0 ≤ b+d := by grind
  refine ⟨u,v,Rat.le_of_mul_le_mul_left ?_ (Rat.pow_pos (n:=n) hb)⟩
  have m := pow_mon n (Rat.mul_nonneg h.2.1 u)
    (show b*(a+c) ≤ (b+d)*a by grind)
  rw [prod_pow,prod_pow] at m
  have s := Rat.mul_le_mul_of_nonneg_left h.2.2 (Rat.pow_nonneg (n:=n) v)
  grind

theorem add (h : Cap n t a b) (k : Cap n t c d) (hn : 0 < n) :
    Cap n t (a+c) (b+d) := by
  have hb := h.2.1
  have hd := k.2.1
  by_cases z : b = 0
  · have u := h.2.2
    rw [z, zpower hn,Rat.zero_mul] at u
    rw [trivial_zero hn h.1 u,z,Rat.zero_add,Rat.zero_add]
    exact k
  by_cases z' : d = 0
  · have u := k.2.2
    rw [z',zpower hn,Rat.zero_mul] at u
    rw [trivial_zero hn k.1 u,z',Rat.add_zero,Rat.add_zero]
    exact h
  rcases (Rat.le_total : b*c ≤ a*d ∨ a*d ≤ b*c) with r | r
  · exact h.add_side k (by grind) r
  · rw [Rat.add_comm a c,Rat.add_comm b d]
    exact k.add_side h (by grind) (by grind)

end Cap

/-- Bernoulli in the form that pays one tangent line. -/
theorem absorb (hn : 0 < n) (ht : 0 ≤ t) (e : t ≤ z)
    (hu : 0 ≤ u) (h : (n:Rat)*u ≤ (n:Rat)*z+(z-t)) :
    u^n*t ≤ z^(n+1) := by
  have hz : 0 ≤ z := Rat.le_trans ht e
  rw [Rat.pow_succ]
  rcases (Rat.le_total : u ≤ z ∨ z ≤ u) with q | q
  · exact product_mono (Rat.pow_nonneg hu) hz (pow_mon n hu q) e
  have h₁ : 0 ≤ z-t := by grind
  have h₂ := Rat.mul_le_mul_of_nonneg_left
    (show (n:Rat)*(u-z) ≤ z-t by grind) hz
  have h₃ := Rat.mul_le_mul_of_nonneg_left q h₁
  have g := gap_bound (r:=n) hz q hz h₁ (by grind)
  have h₄ := Rat.mul_le_mul_of_nonneg_left (pow_mon n hz q) h₁
  have := rn hn
  grind

theorem finish (hn : 0 < n) (ht : 0 ≤ t) (e : t ≤ z)
    (h : Cap n t ((n:Rat)*u) ((n:Rat)*z+(z-t))) :
    u^n ≤ z^(n+1) := by
  have k := rn hn
  have r := Rat.le_of_lt k
  have m := Rat.mul_le_mul_of_nonneg_left e r
  have b := absorb hn (Rat.mul_nonneg r ht) m h.2.1 (by grind)
  have a := Rat.mul_le_mul_of_nonneg_right h.2.2 r
  rw [prod_pow] at a
  rw [prod_pow _ z,Rat.pow_succ (n:Rat)] at b
  apply Rat.le_of_mul_le_mul_left _ (Rat.pow_pos (n:=n+1) k)
  rw [Rat.pow_succ (n:Rat)]
  grind

theorem curve (hn : 0 < n) (hf : 0 ≤ f) (le : f ≤ 1) :
    (n:Rat)*(1-f^(n+1)) ≤ ((n:Rat)+1)*(1-f^n) := by
  cases n with
  | zero => omega
  | succ r =>
    have h := (slope r hf le).1
    rw [opower] at h
    have u := Rat.mul_le_mul_of_nonneg_left
      (pow_mon (r+1) hf le) (show (0:Rat) ≤ 1 by decide)
    have k := Rat.mul_le_mul_of_nonneg_right h hf
    have k' := Rat.mul_le_mul_of_nonneg_left
      (show f ≤ 1 by grind) (show 0 ≤ 1-f^(r+1) by rw [opower] at u; grind)
    simp only [Rat.natCast_add,show ((1:Nat):Rat) = 1 by rfl, Rat.pow_succ] at k k' ⊢
    grind

theorem bridge (hn : 0 < n) (hy : 0 ≤ y) (e : y ≤ x) :
    ((n:Rat)*y)^n*x ≤ ((n:Rat)*y+(x-y))^n*y := by
  cases n with
  | zero => omega
  | succ r =>
    have m := Rat.le_of_lt (s_pos r)
    let u := ((r+1:Nat):Rat)*y
    have hu : 0 ≤ u := Rat.mul_nonneg m hy
    have he : u ≤ u+(x-y) := by grind
    have k := Rat.mul_le_mul_of_nonneg_right (slope r hu he).1 hy
    have hz : ((r:Rat)+1)*y = u := by
      simp [u,Rat.natCast_add]
    rw [Rat.pow_succ, Rat.pow_succ] at k ⊢
    grind

theorem spread (hn : 0 < n) (hy : 0 ≤ y) (e : y ≤ x)
    (hu : 0 ≤ u) (ku : u^n ≤ x^(n+1)) :
    Cap n y ((n:Rat)*y*u) (((n:Rat)*y+(x-y))*x) := by
  have hx := Rat.le_trans hy e
  have q := Rat.mul_nonneg (Rat.le_of_lt (rn hn)) hy
  refine ⟨Rat.mul_nonneg q hu,Rat.mul_nonneg (by grind) hx,?_⟩
  have h := Rat.mul_le_mul_of_nonneg_left ku (Rat.pow_nonneg (n:=n) q)
  have k := Rat.mul_le_mul_of_nonneg_right (bridge hn hy e) (Rat.pow_nonneg (n:=n) hx)
  rw [prod_pow,prod_pow _ x]
  rw [Rat.pow_succ] at h
  grind

theorem left_cap (hf : 0 ≤ f) (hx : 0 ≤ x)
    (hu : 0 ≤ u) (ku : u^n ≤ x^(n+1)) (e : f^n*x ≤ t) :
    Cap n t (f*u) x := by
  refine ⟨Rat.mul_nonneg hf hu,hx,?_⟩
  have h := Rat.mul_le_mul_of_nonneg_left ku (Rat.pow_nonneg (n:=n) hf)
  have k := Rat.mul_le_mul_of_nonneg_left e (Rat.pow_nonneg (n:=n) hx)
  rw [prod_pow]
  rw [Rat.pow_succ] at h
  grind

theorem right_cap (hy : 0 ≤ y)
    (hv : 0 ≤ v) (kv : v^n ≤ y^(n+1)) (e : y ≤ t) :
    Cap n t v y := by
  refine ⟨hv,hy,Rat.le_trans kv ?_⟩
  rw [Rat.pow_succ]
  exact Rat.mul_le_mul_of_nonneg_left e (Rat.pow_nonneg hy)

theorem restrict_right (hf : 0 ≤ f) (le : f ≤ 1) (n : Nat) : 0 ≤ 1-f^n := by
  have t := pow_mon n hf le
  rw [opower] at t
  grind

theorem mix_first (hn : 0 < n) (hf : 0 ≤ f) (le : f ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ku : u^n ≤ x^(n+1)) (kv : v^n ≤ y^(n+1)) (h : y ≤ f^n*x) :
    (f^(n+1)*u+(1-f^(n+1))*v)^n ≤ (f^n*x+(1-f^n)*y)^(n+1) := by
  have m := Rat.le_of_lt (rn hn)
  have r := Rat.pow_nonneg (n:=n) hf
  have t := Rat.mul_nonneg r hx
  have e := Rat.mul_nonneg (restrict_right hf le n) hy
  have a := (left_cap hf hx hu ku (Rat.le_refl (a:=f^n*x))).scale (Rat.mul_nonneg m r)
  have b := (right_cap hy hv kv h).scale
    (Rat.mul_nonneg m (restrict_right hf le (n+1)))
  have k := Rat.mul_le_mul_of_nonneg_right (curve hn hf le) hy
  have s := a.add b hn
  apply finish hn t (by grind)
  rw [show (n:Rat)*(f^(n+1)*u+(1-f^(n+1))*v) =
      (n:Rat)*f^n*(f*u)+(n:Rat)*(1-f^(n+1))*v by rw [Rat.pow_succ]; grind]
  exact s.widen t (by grind)

/-- Clear a common positive factor in both quantities. -/
theorem remove_scale (k : Cap n t (x*a) (x*b)) (hx : 0 < x) : Cap n t a b := by
  have u := k.scale (Rat.le_of_lt (Rat.inv_pos.mpr hx))
  rwa [← Rat.mul_assoc,Rat.inv_mul_cancel _ (Rat.ne_of_gt hx),Rat.one_mul,
    ← Rat.mul_assoc,Rat.inv_mul_cancel _ (Rat.ne_of_gt hx),Rat.one_mul] at u

theorem mix_second (hn : 0 < n) (hf : 0 ≤ f) (le : f ≤ 1)
    (hx : 0 < x) (hy : 0 ≤ y) (e : y ≤ x) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ku : u^n ≤ x^(n+1)) (kv : v^n ≤ y^(n+1)) (h : f^n*x ≤ y) :
    (f^(n+1)*u+(1-f^(n+1))*v)^n ≤ (f^n*x+(1-f^n)*y)^(n+1) := by
  have m := Rat.le_of_lt (rn hn)
  have r := Rat.pow_nonneg (n:=n) hf
  have d : 0 ≤ x-y := by grind
  have t := Rat.mul_nonneg r d
  have a := (left_cap hf (Rat.le_of_lt hx) hu ku h).scale
    (Rat.mul_nonneg (Rat.mul_nonneg m r) d)
  have b := (right_cap hy hv kv (Rat.le_refl (a:=y))).scale
    (Rat.mul_nonneg (Rat.mul_nonneg m (Rat.le_of_lt hx)) (restrict_right hf le (n+1)))
  have c := (spread hn hy e hu ku).scale (Rat.pow_nonneg (n:=n+1) hf)
  have k := Rat.mul_le_mul_of_nonneg_right
    (Rat.mul_le_mul_of_nonneg_left le r) (Rat.mul_nonneg d (Rat.le_of_lt hx))
  have s := (a.add b hn).add c hn
  apply finish hn hy (by grind)
  apply remove_scale _ hx
  rw [show x*((n:Rat)*(f^(n+1)*u+(1-f^(n+1))*v)) =
      (n:Rat)*f^n*(x-y)*(f*u)+(n:Rat)*x*(1-f^(n+1))*v+
      f^(n+1)*((n:Rat)*y*u) by rw [Rat.pow_succ]; grind]
  apply s.widen hy
  rw [Rat.pow_succ]
  grind

/-- If x is the larger of the two subcube success probabilities, a
free first coordinate can be resolved towards its section. -/
theorem sections (hn : 0 < n) (hf : 0 ≤ f) (le : f ≤ 1)
    (hy : 0 ≤ y) (e : y ≤ x) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ku : u^n ≤ x^(n+1)) (kv : v^n ≤ y^(n+1)) :
    (f^(n+1)*u+(1-f^(n+1))*v)^n ≤ (f^n*x+(1-f^n)*y)^(n+1) := by
  have hx := Rat.le_trans hy e
  rcases (Rat.le_total : y ≤ f^n*x ∨ f^n*x ≤ y) with h | h
  · exact mix_first hn hf le hx hy hu hv ku kv h
  by_cases z : x = 0
  · exact mix_first hn hf le hx hy hu hv ku kv (by rw [z,Rat.mul_zero]; grind)
  exact mix_second hn hf le (by grind) hy e hu hv ku kv h

/-- Both marginal masses can be rounded down to rational (n+1)st powers. -/
theorem two_branches (hn : 0 < n) (hf : 0 ≤ f) (le : f ≤ 1)
    (hg : 0 ≤ g) (sub : f^(n+1)+g^(n+1) ≤ 1)
    (hy : 0 ≤ y) (e : y ≤ x) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ku : u^n ≤ x^(n+1)) (kv : v^n ≤ y^(n+1)) :
    (f^(n+1)*u+g^(n+1)*v)^n ≤ (f^n*x+(1-f^n)*y)^(n+1) := by
  refine Rat.le_trans ?_ (sections hn hf le hy e hu hv ku kv)
  have h := Rat.mul_nonneg (Rat.pow_nonneg (n:=n+1) hf) hu
  have k := Rat.mul_nonneg (Rat.pow_nonneg (n:=n+1) hg) hv
  have b := Rat.mul_le_mul_of_nonneg_right (show g^(n+1) ≤ 1-f^(n+1) by grind) hv
  exact pow_mon n (by grind) (by grind)

end Branching.Program.Certificate
