import FiniteMachine

/-!
# Binomial probabilities and powers of two

The tail and rank estimates will be compared on a common integer scale.
We use only exact rational inequalities, and do not evaluate large powers.
-/

namespace Branching.Program.Dyadic

open Sample Color
open scoped Classical

variable {n h s r u v : Nat} {a b c d : Rat}

theorem ways_zero (z : n < s) : ways n s = 0 := by
  induction n generalizing s with
  | zero => cases s with
    | zero => omega
    | succ s => rfl
  | succ n ih =>
    cases s with
    | zero => omega
    | succ s =>
      rw [ways, ih (show n < s+1 by omega), ih (show n < s by omega)]
      grind

theorem ways_self (n : Nat) : ways n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ways, ways_zero (Nat.lt_succ_self n), ih]
    grind

/-- Pascal recurrence, with one marked element of the chosen subset. -/
theorem mark (n s : Nat) :
    ((s+1 : Nat) : Rat) * ways (n+1) (s+1) =
      ((n+1 : Nat) : Rat) * ways n s := by
  induction n generalizing s with
  | zero =>
    cases s with
    | zero => decide +kernel
    | succ s =>
      rw [ways_zero (show 1 < s+1+1 by omega), ways_zero (show 0 < s+1 by omega)]
      grind
  | succ n ih =>
    cases s with
    | zero =>
      have k := ih 0
      simp only [ways,Rat.natCast_add] at k ⊢
      grind
    | succ s =>
      have k := ih s
      have l := ih (s+1)
      rw [show ways (n+1+1) (s+1+1) = ways (n+1) (s+1+1) + ways (n+1) (s+1) by rw [ways],
        show ways (n+1) (s+1) = ways n (s+1) + ways n s by rw [ways]] at *
      simp only [Rat.natCast_add] at k l ⊢
      grind

theorem s_pos (s : Nat) : (0 : Rat) < ((s+1 : Nat) : Rat) := by
  rw [Rat.natCast_add]
  have := Rat.natCast_nonneg (a:=s)
  grind

theorem compare (h n s : Nat) (a : Rat) (ha : 0 ≤ a)
    (step : ∀ i < s, a*((h-i : Nat) : Rat) ≤ ((n-i : Nat) : Rat)) (hn : s ≤ n) :
    a^s * ways h s ≤ ways n s := by
  induction s generalizing n h with
  | zero => simp only [Rat.pow_zero,ways]; grind
  | succ s ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases h with
      | zero =>
        rw [ways_zero (Nat.succ_pos _), Rat.mul_zero]
        exact ways_nonneg _ _
      | succ h =>
        have z := step 0 (Nat.succ_pos _)
        simp only [Nat.sub_zero] at z
        have k := ih h n (fun i hi ↦ by
          simpa only [Nat.succ_sub_succ_eq_sub] using step (i+1) (Nat.succ_lt_succ hi))
          (Nat.le_of_succ_le_succ hn)
        have q := product_mono (Rat.mul_nonneg ha Rat.natCast_nonneg)
          (ways_nonneg n s) z k
        refine Rat.le_of_mul_le_mul_left ?_ (s_pos s)
        have swap (u v w : Rat) : u*(v*w) = v*(u*w) := by grind
        rw [swap,mark,mark,Rat.pow_succ]
        grind

end Branching.Program.Dyadic

namespace Branching.Program.Dyadic

open Sample Color
open scoped Classical
open Lean.Grind

variable {n h s r u v : Nat} {a b c d : Rat}

def big (u : Nat) : Rat := (2:Rat)^u
def tiny (u : Nat) : Rat := (big u)⁻¹

theorem big_cast (u : Nat) : big u = ((2^u : Nat) : Rat) := by
  rw [Rat.natCast_pow]
  rfl

theorem big_pos (u : Nat) : 0 < big u := Rat.pow_pos (by decide)
theorem big_nn (u : Nat) : 0 ≤ big u := Rat.le_of_lt (big_pos _)
theorem tiny_pos (u : Nat) : 0 < tiny u := Rat.inv_pos.mpr (big_pos _)
theorem tiny_nn (u : Nat) : 0 ≤ tiny u := Rat.le_of_lt (tiny_pos _)
theorem big0 : big 0 = 1 := rfl
theorem tiny0 : tiny 0 = 1 := by decide +kernel

theorem big_mono (h : u ≤ v) : big u ≤ big v := by
  rw [big_cast,big_cast]
  exact Rat.natCast_le_natCast.mpr (Nat.pow_le_pow_right (by decide) h)

theorem big_one (u : Nat) : 1 ≤ big u := big_mono (Nat.zero_le _)

theorem tiny_anti (h : u ≤ v) : tiny v ≤ tiny u :=
  reciprocal (big_pos _) (big_mono h)

theorem two_one (u : Nat) : big u * tiny u = 1 :=
  Rat.mul_inv_cancel _ (Rat.ne_of_gt (big_pos _))

theorem cancel (u : Nat) (a : Rat) : big u * (tiny u * a) = a := by
  rw [← Rat.mul_assoc,two_one,Rat.one_mul]

theorem big_prod (u v : Nat) : big u * big v = big (u+v) := by
  simp only [big_cast,Nat.pow_add,Rat.natCast_mul]

theorem tiny_prod (u v : Nat) : tiny u * tiny v = tiny (u+v) := by
  have a : big (u+v) * (tiny u * tiny v) = 1 := by
    rw [← big_prod]
    have h : big u * big v * (tiny u * tiny v) =
        (big u*tiny u)*(big v*tiny v) := by grind
    rw [h,two_one,two_one,Rat.one_mul]
  have k := congrArg (fun q ↦ tiny (u+v)*q) a
  rw [← Rat.mul_assoc, Rat.mul_comm (tiny _), two_one, Rat.one_mul, Rat.mul_one] at k
  exact k

theorem power_big (u v : Nat) : (big u)^v = big (u*v) := by
  induction v with
  | zero => rw [Rat.pow_zero,Nat.mul_zero,big0]
  | succ v ih => rw [Rat.pow_succ,ih,big_prod,Nat.mul_succ]

theorem power_tiny (u v : Nat) : (tiny u)^v = tiny (u*v) := by
  induction v with
  | zero => rw [Rat.pow_zero,Nat.mul_zero,tiny0]
  | succ v ih => rw [Rat.pow_succ,ih,tiny_prod,Nat.mul_succ]

theorem prod_pow (a b : Rat) (n : Nat) : (a*b)^n = a^n * b^n := by
  induction n with
  | zero => simp only [Rat.pow_zero, Rat.one_mul]
  | succ n ih => rw [Rat.pow_succ,ih,Rat.pow_succ,Rat.pow_succ]; grind

theorem pow_pow (a : Rat) (n m : Nat) : (a^n)^m = a^(n*m) := by
  induction m with
  | zero => rw [Rat.pow_zero,Nat.mul_zero,Rat.pow_zero]
  | succ m ih => rw [Rat.pow_succ,ih,Nat.mul_succ,Semiring.pow_add]

theorem shift_small (h : u+v ≤ s) : big u * tiny s ≤ tiny v := by
  have e := Rat.mul_le_mul_of_nonneg_left (tiny_anti h) (big_nn u)
  rw [← tiny_prod, cancel] at e
  exact e

theorem shift_big (h : s ≤ u+v) : tiny v ≤ big u * tiny s := by
  have e := Rat.mul_le_mul_of_nonneg_left (tiny_anti h) (big_nn u)
  rw [← tiny_prod, cancel] at e
  exact e

theorem inv_to_big (h : tiny u ≤ a) : a⁻¹ ≤ big u := by
  have k := reciprocal (tiny_pos _) h
  simpa only [tiny,Rat.inv_inv] using k

theorem eq_exp (u : Nat) : big u = (2:Rat)^u := rfl

theorem ge_tiny {a : Rat} (h : 1 ≤ big u * a) : tiny u ≤ a := by
  refine Rat.le_of_mul_le_mul_left ?_ (big_pos u)
  rw [two_one]
  exact h

theorem le_tiny {a : Rat} (h : big u * a ≤ 1) : a ≤ tiny u := by
  refine Rat.le_of_mul_le_mul_left ?_ (big_pos u)
  rw [two_one]
  exact h

end Branching.Program.Dyadic

namespace Branching.Program.Dyadic

open Sample Color
open scoped Classical

variable {n h s r u v : Nat} {a b c d : Rat}

theorem p2 (k : Nat) : 0 < 2^k := Nat.pow_pos (by decide)
theorem p2_le (h : u ≤ v) : 2^u ≤ 2^v := Nat.pow_le_pow_right (by decide) h

theorem cast_scale (h : 2^u * s ≤ n) : big u * (s : Rat) ≤ n := by
  rw [big_cast, ← Rat.natCast_mul]
  exact Rat.natCast_le_natCast.mpr h

theorem cast_lower (h : n ≤ 2^u * s) : tiny u * (n : Rat) ≤ s := by
  refine Rat.le_of_mul_le_mul_left ?_ (big_pos u)
  rw [cancel,big_cast,← Rat.natCast_mul]
  exact Rat.natCast_le_natCast.mpr h

theorem compare_up (bound : 2^u * h ≤ n) (hs : s ≤ n) :
    big (u*s) * ways h s ≤ ways n s := by
  rw [← power_big]
  refine compare h n s _ (big_nn _) ?_ hs
  intro i hi
  apply cast_scale
  by_cases k : i ≤ h
  · have a : i ≤ 2^u * i := Nat.le_mul_of_pos_left _ (p2 _)
    have z := Nat.mul_sub_left_distrib (2^u) h i
    omega
  · rw [Nat.sub_eq_zero_of_le (by omega : h ≤ i),Nat.mul_zero]
    exact Nat.zero_le _

theorem compare_down (bound : n ≤ 2^u * (h-s)) (hs : s ≤ h) :
    tiny (u*s) * ways n s ≤ ways h s := by
  rw [← power_tiny]
  refine compare n h s _ (tiny_nn _) ?_ hs
  intro i hi
  exact cast_lower (Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans bound
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (Nat.le_of_lt hi) h))))

theorem scale_chance (s h n : Nat) (hn : s ≤ n) :
    ways n s * chance n s h = ways h s := by
  rw [chance,← Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt (ways_pos hn)),Rat.one_mul]

theorem chance_up (bound : 2^u * h ≤ n) (hs : s ≤ n) :
    chance n s h ≤ tiny (u*s) := by
  apply le_tiny
  refine Rat.le_of_mul_le_mul_right ?_ (ways_pos hs)
  rw [Rat.mul_assoc,Rat.mul_comm (chance _ _ _),scale_chance s h n hs,Rat.one_mul]
  exact compare_up bound hs

theorem chance_down (bound : n ≤ 2^u * (h-s)) (hs : s ≤ h) (hn : s ≤ n) :
    tiny (u*s) ≤ chance n s h := by
  refine Rat.le_of_mul_le_mul_right ?_ (ways_pos hn)
  rw [Rat.mul_comm (chance _ _ _),scale_chance s h n hn]
  exact compare_down bound hs

theorem rare_up (bound : 2^u * s ≤ n) (hs : s ≤ n) :
    (ways n s)⁻¹ ≤ tiny (u*s) := by
  have k := compare_up bound hs
  rw [ways_self,Rat.mul_one] at k
  exact reciprocal (big_pos _) k

theorem poor (hs : 2*s ≤ h) (bound : 2*n ≤ 2^u * h) (hn : s ≤ n) :
    tiny (u*s) ≤ chance n s h := by
  have t : h ≤ (h-s)*2 := by omega
  have q := Nat.mul_le_mul_left (2^u) t
  rw [← Nat.mul_assoc] at q
  exact chance_down (by omega) (by omega) hn

end Branching.Program.Dyadic

namespace Branching.Program.Dyadic

open Sample Color
open scoped Classical

variable {n h s r u v : Nat} {a b c d : Rat} {K : Type} {P : Parts K}

theorem four_tiny (u : Nat) : sq (sq (tiny u)) = tiny (4*u) := by
  simp only [sq,tiny_prod]
  congr 1
  omega

theorem four_big (u : Nat) : sq (sq (big u)) = big (4*u) := by
  simp only [sq,big_prod]
  congr 1
  omega

theorem pack_four (x y : Rat) :
    sq x * sq x * sq (sq y) = sq (sq (x*y)) := by
  unfold sq
  grind

theorem few_terms {k : Nat}
    (h : a ≤ tiny (k+3)) (i : b ≤ tiny (k+3)) (j : c ≤ tiny (k+3))
    (l : d ≤ tiny (k+3)) :
    (3*a + (b+c) + d) ≤ tiny k := by
  have m : 3+k ≤ k+3 := by omega
  have u := shift_small m
  rw [show big 3 = 8 by decide +kernel] at u
  have z := tiny_nn (k+3)
  grind

/-- Four exponents bound the inverse sampling weights and the desired
per-record error. Two more specify the geometric tail estimates. -/
structure Bounds (L : Sizes P) (w E : Nat) where
  U : Nat
  Y : Nat
  Z : Nat
  A : Nat
  B : Nat
  us : 2*L.s ≤ L.u
  ys : 2*L.r ≤ L.y
  zs : 2*L.r ≤ L.z
  ur : 2*P.u.length ≤ 2^U * L.u
  yr : 2*P.y.length ≤ 2^Y * L.y
  zr : 2*P.z.length ≤ 2^Z * L.z
  ra : 2^A * L.s ≤ P.u.length
  ty : 2^B * (w + 8*L.s) ≤ P.y.length
  tz : 2^B * w ≤ P.z.length
  cover : let k := 4*(U*L.s + (Y*L.r + Z*L.r)) + 4*E + 3
          k ≤ A*L.s ∧ k ≤ B*L.r ∧ k ≤ (w+31)/32

variable {L : Sizes P} {w E : Nat}

theorem weight_bound (R : Bounds L w E) :
    L.redCost * L.blueCost ≤ big (R.U*L.s + (R.Y*L.r + R.Z*L.r)) := by
  have hu := poor R.us R.ur L.row_len
  have hy := poor R.ys R.yr L.y_len
  have hz := poor R.zs R.zr L.z_len
  have bc : tiny (R.Y*L.r + R.Z*L.r) ≤ L.probY L.y * L.probZ L.z := by
    rw [← tiny_prod]
    exact product_mono (tiny_nn _) (Rat.le_of_lt (chance_pos L.z_len L.rz)) hy hz
  rw [← big_prod]
  exact product_mono (Rat.le_of_lt L.red_pos) (big_nn _) (inv_to_big hu) (inv_to_big bc)

theorem loss_bound (R : Bounds L w E) : L.loss w ≤ sq (sq (tiny E)) := by
  let g := R.U*L.s + (R.Y*L.r + R.Z*L.r)
  let k := 4*g + 4*E
  have z := R.cover
  have a := Rat.le_trans (rare_up R.ra L.row_len) (tiny_anti z.1)
  have b := Rat.le_trans (chance_up R.ty L.y_len) (tiny_anti z.2.1)
  have c := Rat.le_trans (chance_up R.tz L.z_len) (tiny_anti z.2.1)
  have d : ((2 : Rat)^((w+31)/32))⁻¹ ≤ tiny (k+3) := tiny_anti z.2.2
  have u : L.rareCost + L.tightCost w + ((2 : Rat)^((w+31)/32))⁻¹ ≤ tiny k :=
    few_terms a b c d
  have t := sq_mono (Rat.mul_nonneg (Rat.le_of_lt L.red_pos)
    (Rat.le_of_lt L.blue_pos)) (weight_bound R)
  have q := sq_mono (sq_nonneg _) t
  rw [four_big] at q
  unfold Sizes.loss Sizes.bound4
  rw [← Rat.mul_assoc,pack_four,four_tiny]
  exact Rat.le_trans (product_mono (sq_nonneg _) (tiny_nn k) q u)
    (shift_small (Nat.le_refl k))

end Branching.Program.Dyadic
