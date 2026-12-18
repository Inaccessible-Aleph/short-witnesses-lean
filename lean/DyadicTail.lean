import DyadicCosts

/-!
# Rational parameters for the coloring tails

A loss of one half in a block of 2^(u+3) powers is iterated D times.
The chosen lower threshold is floor(n / 2^(u+2)).
-/

namespace Branching.Program.Dyadic

open Sample Color
open scoped Classical

variable {x y p : Rat} {n s u v M d D t : Nat}

theorem halve (n : Nat) (hn : 0 < n) (hx : 0 ≤ x) (h : x ≤ y)
    (q : x ≤ (n : Rat) * (y-x)) : 2*x^n ≤ y^n := by
  cases n with
  | zero => omega
  | succ n =>
    have a := (slope n hx h).1
    have b := Rat.mul_le_mul_of_nonneg_right q (Rat.pow_nonneg (n:=n) hx)
    rw [Rat.natCast_add] at b
    rw [Rat.pow_succ,Rat.pow_succ] at a ⊢
    grind

theorem decay (n D : Nat) (hn : 0 < n) (hx : 0 ≤ x) (h : x ≤ y)
    (q : x ≤ (n : Rat) * (y-x)) :
    x^(n*D+1) ≤ tiny D * y^(n*D+1) := by
  have a := pow_mon D (Rat.mul_nonneg (show (0:Rat) ≤ 2 by decide) (Rat.pow_nonneg hx))
    (halve n hn hx h q)
  rw [prod_pow,pow_pow,pow_pow] at a
  have hy := Rat.le_trans hx h
  have m := product_mono
    (Rat.mul_nonneg (big_nn D) (Rat.pow_nonneg (n:=n*D) hx)) hy a h
  refine Rat.le_of_mul_le_mul_left ?_ (big_pos D)
  rw [cancel,Rat.pow_succ,Rat.pow_succ,← Rat.mul_assoc]
  exact m

def threshold (n u : Nat) := n / 2^(u+2)

theorem low_threshold (h : 2^(u+2) ≤ n) : n ≤ 2^(u+3) * threshold n u := by
  have g := Nat.lt_mul_div_succ n (p2 (u+2))
  have e : 1 ≤ threshold n u := Nat.div_pos h (p2 _)
  have k := Nat.mul_le_mul_left (2^(u+2))
    (show threshold n u + 1 ≤ 2 * threshold n u by omega)
  rw [← Nat.mul_assoc,← Nat.pow_succ] at k
  exact Nat.le_trans (Nat.le_of_lt g) k

theorem high_threshold (n u : Nat) : 2^(u+2) * threshold n u ≤ n :=
  Nat.mul_div_le _ _

theorem thresh_n (n u : Nat) : threshold n u ≤ n := Nat.div_le_self _ _

theorem tail_price (hp : tiny u ≤ p) (hq : p ≤ 1) (n D : Nat) :
    (4*(n : Rat)-n*p)^(2^(u+3)*D+1) ≤
    tiny D * (4*(n : Rat) - (threshold n u : Rat)*2)^(2^(u+3)*D+1) := by
  let a := (n : Rat)
  let h := (threshold n u : Rat)
  have ha : 0 ≤ a := Rat.natCast_nonneg
  have e : a*p ≤ a := by
    have := Rat.mul_le_mul_of_nonneg_left hq ha
    grind
  have q : 0 ≤ a*p :=
    Rat.mul_nonneg ha (Rat.le_trans (tiny_nn _) hp)
  have l : big (u+2)*h ≤ a := cast_scale (high_threshold n u)
  have k : a ≤ big u * (a*p) := by
    have t := Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_left hp ha)
      (big_nn u)
    have i := cancel u a
    rw [Rat.mul_comm a (tiny _),i] at t
    exact t
  have r : h*4 ≤ a*p := by
    refine Rat.le_of_mul_le_mul_left ?_ (big_pos u)
    rw [← big_prod, show big 2 = 4 by decide +kernel] at l
    grind
  refine decay _ _ (p2 _) (by change 0 ≤ 4*a-a*p; grind)
    (by change 4*a-a*p ≤ 4*a-h*2; grind) ?_
  change 4*a-a*p ≤ ((2^(u+3) : Nat) : Rat) * (4*a-h*2-(4*a-a*p))
  rw [← big_cast,← big_prod,show big 3 = 8 by decide +kernel]
  rw [← big_prod,show big 2 = 4 by decide +kernel] at l
  grind

end Branching.Program.Dyadic

namespace Branching.Program.Dyadic

open Sample Color
open scoped Classical

variable {n s u v M d D t : Nat} {c : Bool}

theorem budget_eq (u D M : Nat) :
    8*(2^(u+3)*D)*M = 2^(u+6)*D*M := by
  rw [show u+6 = 3+(u+3) by omega,Nat.pow_add]
  grind

def tail (c : Bool) (n d M t u D : Nat)
    (hn : 0 < n) (cover : d ≤ n*t)
    (prob : tiny u ≤ keep c ^ t)
    (work : 2^(u+6)*D*M ≤ n) :
    Tail c n M d (threshold n u) (tiny D) where
  t := t
  r := 2^(u+3)*D
  cover := cover
  budget := by rw [budget_eq]; exact work
  pos := hn
  small := thresh_n n u
  price := tail_price prob (by
    simpa only [Rat.pow_zero] using
      exp_falls (keep_range c).1 (keep_range c).2.2 (Nat.zero_le t)) n D

/-- Rational underestimates for the probability of avoiding a color.
The second uses the exact inequality (3/4)^12 > 1/32. -/
theorem red_ge (j : Nat) : tiny (2*j) ≤ keep false ^ j := by
  rw [← power_tiny]
  exact pow_mon _ (tiny_nn _) (by decide +kernel)

theorem blue_ge (j : Nat) : tiny (5*j) ≤ keep true ^ (12*j) := by
  rw [← power_tiny,← pow_pow]
  exact pow_mon _ (tiny_nn _) (by decide +kernel)

def redRuns (n d : Nat) := d/(3*n)+1
def blueRuns (n d : Nat) := d/(12*n)+1
def redExp (n d : Nat) := 2 * redRuns n d
def blueExp (n d : Nat) := 5 * blueRuns n d

theorem red_cover (hn : 0 < n) (d : Nat) {r : Nat} (hr : 3*n ≤ r) :
    d ≤ r * redRuns n d :=
  Nat.le_trans (Nat.le_of_lt (Nat.lt_mul_div_succ d (show 0 < 3*n by omega)))
    (Nat.mul_le_mul_right _ hr)

theorem blue_cover (hn : 0 < n) (d : Nat) :
    d ≤ n * (12 * blueRuns n d) := by
  have z := Nat.lt_mul_div_succ d (show 0 < 12*n by omega)
  have e : n * (12 * blueRuns n d) = 12*n * (d/(12*n)+1) := by
    unfold blueRuns
    grind
  rw [e]
  exact Nat.le_of_lt z

theorem red_cost (n d : Nat) : 3*n * redExp n d ≤ 2*d + 6*n := by
  have h := Nat.mul_div_le d (3*n)
  unfold redExp redRuns
  grind

theorem blue_cost (n d : Nat) : 12*n * blueExp n d ≤ 5*d + 60*n := by
  have h := Nat.mul_div_le d (12*n)
  unfold blueExp blueRuns
  grind

theorem aggregate {a b z l k : Nat} (hn : 0 < n)
    (ht : 2*(a+b+z)+3*k*n ≤ 6*l*n) :
    5 * redExp n a + 8 * blueExp n b + 8 * blueExp n z + 5*k ≤ 10*l + 90 := by
  have u := red_cost n a
  have v := blue_cost n b
  have w := blue_cost n z
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 3*n by omega)
  grind

end Branching.Program.Dyadic

namespace Branching.Program.Dyadic

open Sample Color
open scoped Classical

variable {n s u v M d D t l k : Nat}

structure Window (n l k D M : Nat) : Prop where
  large : 32 ≤ l
  slack : 64 ≤ k
  room : k ≤ 2*l
  base : 2^(10*l) ≤ n
  target : 2^26 * l * D ≤ 2^k
  segments : M * 2^(2*l) ≤ 4*l*n

namespace Window

variable (H : Window n l k D M)

include H in
theorem pos : 0 < n := Nat.lt_of_lt_of_le (p2 _) H.base

include H in
theorem targets : D ≤ 2^(2*l) := by
  have f : 1 ≤ 2^26*l := Nat.mul_pos (p2 _) (by have := H.large; omega)
  exact Nat.le_trans (Nat.le_mul_of_pos_left _ f)
    (Nat.le_trans H.target (p2_le H.room))

include H in
theorem work (hu : u+k ≤ 2*l+18) : 2^(u+6)*D*M ≤ n := by
  refine Nat.le_of_mul_le_mul_left ?_ (p2 (2*l))
  have a := Nat.mul_le_mul_left (2^(u+6)*D) H.segments
  have c := p2_le (show u+6+k+2 ≤ 2*l+26 by omega)
  rw [Nat.pow_add 2 (u+6+k) 2,Nat.pow_add 2 (u+6) k,Nat.pow_add 2 (2*l) 26] at c
  have j := Nat.mul_le_mul_right (2^(u+6)*4) H.target
  have h : 2^(u+6)*D*(4*l) ≤ 2^(2*l) := by
    refine Nat.le_of_mul_le_mul_left ?_ (p2 26)
    grind
  have f := Nat.mul_le_mul_right n h
  grind

include H in
theorem high_enough (hu : u+k ≤ 2*l+18) :
    2^(u+2) ≤ n := by
  have := H.slack
  exact Nat.le_trans (p2_le (by omega)) H.base

include H in
theorem red {a r : Nat} (ar : 3*n ≤ r) (hu : redExp n a + k ≤ 2*l+18) :
    Nonempty (Tail false r M a (threshold r (redExp n a)) (tiny D)) := by
  have p := H.pos
  exact ⟨tail false r a M (redRuns n a) (redExp n a) D
    (by omega) (red_cover p a ar) (red_ge _) (Nat.le_trans (H.work hu) (by omega))⟩

include H in
theorem blue {a : Nat} (hu : blueExp n a + k ≤ 2*l+18) :
    Nonempty (Tail true n M a (threshold n (blueExp n a)) (tiny D)) :=
  ⟨tail true n a M (12*blueRuns n a) (blueExp n a) D H.pos (blue_cover H.pos a)
    (blue_ge _) (H.work hu)⟩

end Window
end Branching.Program.Dyadic
