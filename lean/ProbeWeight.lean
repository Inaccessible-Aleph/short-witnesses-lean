import ProbeLogs
import ProbeChoice

/-!
# Charging public profile bits

The coefficient for one coloring can depend on the entire sample profile.
Its description length and the number of possible colorings need not be paid.
-/
namespace Branching.Program.Three.Probe
open TraceBias TraceBias.Cube Finite Color Branching.Program.Dyadic
open scoped Classical

variable {K Q A : Type} {S : Nat} {e d : Rat} {U : Mass (Bits K)}

noncomputable def menu (qs : List Q) (n p : Nat) :=
  uniqueList (cross (words qs p) (cards n p))

theorem menu_bounds (qs : List Q) (n p : Nat) (size : qs.length ≤ 2^S) :
    (menu qs n p).Nodup ∧ Mass.size (menu qs n p) ≤ big ((S+n)*p) := by
  rw [size_cast,big_cast]
  have l := unique_data (cross (words qs p) (cards n p))
  rw [cross_length, words_length, cards_length] at l
  refine ⟨l.1,Rat.natCast_le_natCast.mpr (Nat.le_trans l.2 ?_)⟩
  rw [Nat.add_mul, Nat.pow_add,Nat.pow_mul 2 S p]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left size _)

noncomputable def representative {X Y : Type} (f : X → Rat) (g : X → Y) (t : Y) :=
  if h : ∃ x, g x = t then f h.choose else 0

theorem rep_bounds {X Y : Type} (f : X → Rat) (g : X → Y)
    (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 2) (t : Y) :
    0 ≤ representative f g t ∧ representative f g t ≤ 2 := by
  unfold representative
  split
  · exact hb _
  · decide

theorem rep_eq {X Y : Type} (f : X → Rat) (g : X → Y)
    (locality : ∀ x y, g x = g y → f x = f y) (x : X) :
    representative f g (g x) = f x := by
  have h : ∃ y, g y = g x := ⟨x,rfl⟩
  rw [representative,dite_eq_left h]
  exact locality _ _ h.choose_spec

theorem charge {a z : Rat} (hb : 0 ≤ a ∧ a ≤ 2) (he : 0 ≤ e)
    (hz : -e ≤ z ∧ z ≤ e) : -(2*e) ≤ a*z ∧ a*z ≤ 2*e := by
  have l := Rat.mul_le_mul_of_nonneg_left hz.1 hb.1
  have u := Rat.mul_le_mul_of_nonneg_left hz.2 hb.1
  have t := Rat.mul_le_mul_of_nonneg_right hb.2 he
  grind

end Branching.Program.Three.Probe
