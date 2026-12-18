import TripleTests

/-!
# Testing a small probability gap with common samples

The count of successes is enough to distinguish rates 2^(-u)
and 2^(-u-6). Different tests can use exactly the same sample.
-/
namespace Branching.Program.Three.Probe
open Branching.Program.Dyadic Color

variable {u B : Nat} {p : Rat} {X : Type} {P : Mass X}

def length (u B : Nat) := 2^(u+2) * B

theorem unity (n : Nat) : (1:Rat)^n = 1 := by
  induction n with
  | zero => exact Rat.pow_zero _
  | succ n ih => rw [Rat.pow_succ,ih,Rat.mul_one]

theorem times_two (h : tiny u ≤ p) (hp : p ≤ 1) :
    2 * (1-p/2)^(2^(u+1)) ≤ 1 := by
  have d : 2 ≤ big (u+1) * p := by
    have k := Rat.mul_le_mul_of_nonneg_left h (big_nn u)
    rw [two_one] at k
    rw [← big_prod, show big 1 = 2 by decide +kernel]
    grind
  have g := tiny_nn u
  have a : 1-p/2 ≤ (↑(2^(u+1) : Nat) : Rat) * (1-(1-p/2)) := by
    rw [← big_cast]
    grind
  have r := halve _ (p2 _) (show 0 ≤ 1-p/2 by grind) (by grind) a
  simpa only [unity] using r

theorem high_rate (B : Nat) (h : tiny u ≤ p) (hp : p ≤ 1) :
    big B * (1-p/2)^length u B ≤ tiny B := by
  have v := times_two h hp
  have q : 1-p/2 ≥ 0 := by grind
  have l := pow_mon (2*B) (Rat.mul_nonneg (by decide : (0:Rat) ≤ 2)
    (Rat.pow_nonneg q)) v
  rw [prod_pow,pow_pow,unity] at l
  have e : length u B = 2^(u+1)*(2*B) := by
    rw [length, show u+2 = (u+1)+1 by omega,Nat.pow_succ,Nat.mul_assoc]
  apply le_tiny
  rw [← Rat.mul_assoc, big_prod, ← Nat.two_mul, e]
  exact l

theorem one_step {x : Rat} (h : 0 ≤ x) (h' : x ≤ 1) (n : Nat) :
    1 - (↑n : Rat)*x ≤ (1-x)^n := by
  cases n with
  | zero => simp; grind
  | succ n =>
    have a := (slope n (y:=1-x) (x:=1) (by grind) (by grind)).2
    simp only [unity, Rat.natCast_add] at *
    grind

theorem times_four (h : p ≤ tiny (u+6)) (hp : 0 ≤ p) :
    (1+3*p)^(2^(u+2)) ≤ 2 := by
  have q := Rat.mul_le_mul_of_nonneg_left h (big_nn (u+2))
  have e := Rat.le_trans q (shift_small (u:=u+2) (v:=4) (by omega))
  rw [show tiny 4 = 1/16 by decide +kernel] at e
  have b := Rat.mul_le_mul_of_nonneg_right (big_one (u+2)) hp
  have a := one_step (x:=3*p) (by grind) (by grind) (2^(u+2))
  rw [← big_cast] at a
  have d := pow_mon (2^(u+2))
    (Rat.mul_nonneg (show 0 ≤ 1-3*p by grind) (show 0 ≤ 1+3*p by grind))
    (show (1-3*p)*(1+3*p) ≤ 1 by have := Rat.mul_nonneg hp hp; grind)
  rw [prod_pow,unity] at d
  have t := Rat.mul_le_mul_of_nonneg_right a (Rat.pow_nonneg (n:=2^(u+2))
    (show 0 ≤ 1+3*p by grind))
  have j := Rat.mul_le_mul_of_nonneg_right (show 1/2 ≤ 1-big (u+2)*(3*p) by grind)
    (Rat.pow_nonneg (n:=2^(u+2)) (show 0 ≤ 1+3*p by grind))
  grind

theorem low_rate (B : Nat) (h : p ≤ tiny (u+6)) (hp : 0 ≤ p) :
    tiny (2*B) * (1+3*p)^length u B ≤ tiny B := by
  have a := pow_mon B (Rat.pow_nonneg (show 0 ≤ 1+3*p by grind)) (times_four h hp)
  rw [pow_pow, ← eq_exp] at a
  rw [Rat.mul_comm]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right a (tiny_nn _))
    (shift_small (by omega))

def hits (f : X → Bool) : List X → Nat
  | [] => 0
  | x :: xs => hits f xs + if f x then 1 else 0

def accept (B : Nat) (f : X → Bool) (l : List X) := decide (B ≤ hits f l)

def rate (P : Mass X) (f : X → Bool) := P fun i ↦ Leaf.bit (f i)

theorem rate_range (av : IsAverage P) (f : X → Bool) :
    0 ≤ rate P f ∧ rate P f ≤ 1 := by
  have a := P.mono (fun _ ↦ 0) (fun i ↦ Leaf.bit (f i))
    (fun i ↦ by cases f i <;> decide)
  rw [av.const] at a
  exact ⟨a,av.bound (fun i ↦ by cases f i <;> decide)⟩

theorem misses (av : IsAverage P) (f : X → Bool) (B : Nat) (h : tiny u ≤ rate P f) :
    (draws P (length u B) fun l ↦ if accept B f l then 0 else 1) ≤ tiny B := by
  let g := fun l ↦ tiny (hits f l)
  have v := draws_product P (length u B) g (fun i ↦ 1-Leaf.bit (f i)/2)
    (fun i l ↦ by
      simp only [g,hits]
      cases f i <;> simp only [Leaf.bit, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      · grind
      · rw [← tiny_prod, show tiny 1 = 1/2 by decide +kernel]
        grind)
  have a : (P fun i ↦ 1-Leaf.bit (f i)/2) = 1-rate P f/2 := by
    rw [show (fun i ↦ (1:Rat)-Leaf.bit (f i)/2) =
        (fun i ↦ 1-(1/2)*Leaf.bit (f i)) by funext i; grind]
    rw [P.sub,av.const,P.scale]
    unfold rate
    grind
  have c : g [] = 1 := tiny0
  rw [a,c,Rat.mul_one] at v
  refine Rat.le_trans ((draws P (length u B)).mono _
    (fun l ↦ big B * g l) ?_) ?_
  · intro l
    have := big_pos B
    by_cases k : B ≤ hits f l
    · simp only [accept,k,decide_true,↓reduceIte]
      exact Rat.mul_nonneg (big_nn _) (tiny_nn _)
    · simp only [accept,k,decide_false,Bool.false_eq_true,↓reduceIte]
      rw [← two_one B]
      exact Rat.mul_le_mul_of_nonneg_left (tiny_anti (by omega)) (big_nn B)
  · rw [Mass.scale,v]
    exact high_rate B h (rate_range av f).2

theorem false_hits (av : IsAverage P) (f : X → Bool) (B : Nat) (h : rate P f ≤ tiny (u+6)) :
    (draws P (length u B) fun l ↦ if accept B f l then 1 else 0) ≤ tiny B := by
  let g := fun l ↦ big (2*hits f l)
  have v := draws_product P (length u B) g (fun i ↦ 1+3*Leaf.bit (f i))
    (fun i l ↦ by
      simp only [g,hits]
      cases f i <;> simp only [Leaf.bit, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      · grind
      · rw [Nat.mul_add,Nat.mul_one,← big_prod, show big 2 = 4 by decide +kernel]
        grind)
  have c : g [] = 1 := big0
  rw [P.add,av.const,P.scale,c,Rat.mul_one] at v
  refine Rat.le_trans ((draws P (length u B)).mono _
    (fun l ↦ tiny (2*B)*g l) ?_) ?_
  · intro l
    by_cases k : B ≤ hits f l
    · simp only [accept,k,decide_true,↓reduceIte]
      have a := Rat.mul_le_mul_of_nonneg_left (big_mono (Nat.mul_le_mul_left 2 k)) (tiny_nn (2*B))
      rw [Rat.mul_comm _ (big _),two_one] at a
      exact a
    · simp only [accept,k,decide_false,Bool.false_eq_true,↓reduceIte]
      exact Rat.mul_nonneg (tiny_nn _) (big_nn _)
  · rw [Mass.scale,v]
    exact low_rate B h (rate_range av f).1

end Branching.Program.Three.Probe
