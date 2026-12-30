import FiniteMachine

/-!
# SamplingBounds sampling of input positions with replacement

Every slot must avoid the other two logs, including a repeated slot whose
effect on the input cancels. The two tests use the same sampled list.
-/
namespace Branching.Program.Three

open TraceBias TraceBias.Cube Sample
open scoped Classical

variable {X K : Type}

def draws (P : Mass X) : Nat → Mass (List X)
  | 0 => ⟨fun f ↦ f [], by intros; rfl, by intros; rfl, fun _ _ h ↦ h []⟩
  | t+1 => push (P.pair (draws P t)) fun z ↦ z.1 :: z.2

theorem draws_step (P : Mass X) (t : Nat) (f : List X → Rat) :
    draws P (t+1) f = P fun i ↦ draws P t fun l ↦ f (i::l) := rfl

theorem draws_avg {P : Mass X} (p : IsAverage P) (t : Nat) : IsAverage (draws P t) := by
  induction t with
  | zero => exact ⟨rfl, by intros; rfl⟩
  | succ t ih => exact push_avg (p.pair ih) _

theorem draws_only (P : Mass X) (t : Nat) (f g : List X → Rat)
    (h : ∀ l, l.length = t → f l ≤ g l) : draws P t f ≤ draws P t g := by
  induction t generalizing f g with
  | zero => exact h [] rfl
  | succ t ih =>
    rw [draws_step, draws_step]
    apply P.mono
    intro x
    exact ih _ _ fun l hl ↦ h (x::l) (by simp [hl])

theorem draws_product (P : Mass X) (t : Nat) (f : List X → Rat) (g : X → Rat)
    (h : ∀ i l, f (i::l) = g i * f l) :
    draws P t f = (P g)^t * f [] := by
  induction t with
  | zero => rw [Rat.pow_zero, Rat.one_mul]; rfl
  | succ t ih =>
    rw [draws_step]
    simp only [h, Mass.scale, ih, Mass.right, Rat.pow_succ]
    grind

theorem avoid_count (xs seen : List K) :
    (Mass.count xs fun i ↦ Leaf.bit (decide (i ∉ seen))) =
      ((Parts.free xs seen).length : Rat) := by
  induction xs with
  | nil => simp [Parts.free, Mass.count_nil]
  | cons i xs ih =>
    rw [Mass.count_cons, ih]
    by_cases h : i ∈ seen <;> simp [Parts.free, Leaf.bit, h, Rat.natCast_add] <;> grind

end Branching.Program.Three
