import TripleMarks
import TripleScale

/-!
# Trading a power of the zero fraction for a shorter test

The nonnegative payment is at least one on lists whose zero
fraction exceeds the prescribed threshold.
-/
open Lean.Grind
namespace Branching.Program.Three.Deck
open TraceBias TraceBias.Cube Branching.Program.Dyadic
open scoped Classical

variable {F : Type} [Field F] (D : Deck F) {s t z m : Nat}

noncomputable def payment (z s : Nat) (l : Slots F) :=
  big (z*s) * D.chance s l

theorem payment_nn (z s : Nat) (l : Slots F) : 0 ≤ D.payment z s l :=
  Rat.mul_nonneg (big_nn _) (D.chance_nn _ _)

theorem payment_large (room : 2^(z+1)*s ≤ D.items.length)
    (l : Slots F) (high : 2*tiny z ≤ D.zeroRate l) :
    1 ≤ D.payment z s l := by
  have h : 2^z*s ≤ D.items.length :=
    Nat.le_trans (Nat.mul_le_mul_right s (p2_le (Nat.le_succ z))) room
  have n : 0 < D.items.length := List.length_pos_iff.mpr D.ne
  have r := small_ratio h n
  have a := D.chance_lower (tiny_nn z) s l (by grind)
  rw [power_tiny] at a
  have u := Rat.mul_le_mul_of_nonneg_left a (big_nn (z*s))
  rw [two_one] at u
  exact u

theorem charge_long (hz : 4 ≤ z) (room : 2^(z+1)*s ≤ D.items.length)
    (t : Nat) (a b : Slots F) :
    sq ((D.rate a b)^t) ≤ tiny (z*t) + D.payment z s a + D.payment z s b := by
  have zero := tiny_nn (z*t)
  have x := D.payment_nn z s a
  have y := D.payment_nn z s b
  obtain ⟨r,u⟩ := D.rate_range a b
  have v := Color.pow_mon t r u
  have one (i : Nat) : (1:Rat)^i = 1 := by
    induction i with
    | zero => rw [Rat.pow_zero]
    | succ i ih => rw [Rat.pow_succ,ih,Rat.mul_one]
  rw [one] at v
  have z₀ := Rat.pow_nonneg (n:=t) r
  have le := sq_mono z₀ v
  rw [show sq (1:Rat) = 1 by exact Rat.one_mul _] at le
  by_cases ha : 2*tiny z ≤ D.zeroRate a
  · have := D.payment_large room a ha
    grind
  by_cases hb : 2*tiny z ≤ D.zeroRate b
  · have := D.payment_large room b hb
    grind
  have h := D.total_rate a b
  have s₁ := shift_small (show 2+(z-2) ≤ z by omega)
  rw [show big 2 = 4 by decide +kernel] at s₁
  have low := sq_mono z₀ (Color.pow_mon t r (show D.rate a b ≤ tiny (z-2) by grind))
  rw [power_tiny,sq,sq,tiny_prod] at low
  have cost : z*t ≤ (z-2)*t+(z-2)*t := by
    rw [←Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  refine Rat.le_trans (Rat.le_trans low (tiny_anti cost)) ?_
  grind

variable [IsCharP F 2]

theorem payment_mean (period : ∀ x : F, x^(2^m) = x) (odd : ∃ i, m = 2*i+1)
    (card : D.items.length = 2^m) (st : s ≤ t)
    (room : 2^(z+1)*s ≤ D.items.length) (spent : z*s+z*t ≤ m*s) :
    D.average t (D.payment z s) ≤ 2*tiny (z*t) := by
  have c := D.probe_bound period odd (t+t) s
  have h : (D.items.length:Rat)⁻¹ = tiny m := by rw [tiny,big_cast,card]
  have room₁ : 2^z*(2*s) ≤ D.items.length := by
    rw [←Nat.mul_assoc,←Nat.pow_succ]
    exact room
  have n := List.length_pos_iff.mpr D.ne
  have v := small_ratio room₁ n
  have p := Color.pow_mon (t+t)
    (Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr D.pos)) Rat.natCast_nonneg) v
  have w : draws D.cell (t+t) (D.chance s) ≤ ((D.items.length:Rat)⁻¹)^s + (tiny z)^(t+t) := by
    grind
  rw [h,power_tiny,power_tiny] at w
  have a := Rat.mul_le_mul_of_nonneg_left w (big_nn (z*s))
  rw [Rat.mul_add] at a
  have l := shift_small spent
  have r := shift_small (show z*s+z*t ≤ z*(t+t) by
    rw [Nat.mul_add]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ st) _)
  unfold average payment
  rw [Mass.scale]
  grind

end Branching.Program.Three.Deck
