import TripleOutput

/-!
# Eight-corner bound for the explicit field function

The first two directions lose probability only if a residue vector vanishes.
Otherwise every slot of the third direction contributes at most 8t/q.
-/
open Lean.Grind
namespace Branching.Program.Three.Deck

open TraceBias TraceBias.Cube Triple
open scoped Classical

variable {F K Q : Type} [Field F] [IsCharP F 2]
  (D : Deck F) (L : Layout K F) {m : Nat} {ρ d e : Rat}

def average (t : Nat) := draws D.cell (t+t)

omit [Field F] [IsCharP F 2] in
theorem average_avg (t : Nat) : IsAverage (D.average t) := draws_avg D.cell_avg _

def scale (t : Nat) := (D.items.length : Rat)⁻¹ * ↑(8*t)

def error (t : Nat) (ρ : Rat) := sq ((D.scale t)^t) + 2 * (2*ρ)^(t+t)

theorem corners (period : ∀ x : F, x^(2^m) = x) (odd : ∃ i, m = 2*i+1)
    (t : Nat) (x : Bits K) :
    cube (draws D.cell t) (draws D.cell t) (draws D.cell t) (D.test L m t x) =
      D.average t fun b ↦ D.average t fun a ↦ sq ((D.rate a b)^t) := by
  rw [cube_expand _ _ (draws_avg D.cell_avg _)]
  simp only [Mass.pair_eval, D.face_eval L period odd, average, draws_add]

omit [IsCharP F 2] in
theorem rare (hp : 0 < ρ) (ht : ρ ≤ 1) (t : Nat)
    (hv : (D.items.length : Rat)⁻¹ * ↑(t+t) ≤ ρ * ρ) :
    D.average t D.vanished ≤ (2*ρ)^(t+t) := by
  rw [average, draws_add]
  exact D.collision hp ht t hv

theorem charge (t : Nat) (a b : Slots F) (ha : a.length = t+t) (hb : b.length = t+t) :
    sq ((D.rate a b)^t) ≤ sq ((D.scale t)^t) + D.vanished a + D.vanished b := by
  obtain ⟨h,j⟩ := D.rate_range a b
  have lo := Rat.pow_nonneg (n := t) h
  have cap := Color.pow_mon t h j
  have u : (1 : Rat)^t = 1 := by
    clear ha hb lo cap
    induction t with
    | zero => rw [Rat.pow_zero]
    | succ r ih => rw [Rat.pow_succ, ih, Rat.mul_one]
  rw [u] at cap
  have v := sq_mono lo cap
  have z := sq_nonneg ((D.scale t)^t)
  rw [show sq (1 : Rat) = 1 by exact Rat.one_mul _] at v
  have nn (l : Slots F) : 0 ≤ D.vanished l := by unfold vanished; split <;> decide
  by_cases ea : D.support a = []
  · have ne := nn b
    rw [show D.vanished a = 1 by rw [vanished, ite_eq_left ea]]
    grind
  by_cases eb : D.support b = []
  · have ne := nn a
    rw [show D.vanished b = 1 by rw [vanished, ite_eq_left eb]]
    grind
  have k := D.rate_bound a b ea eb
  rw [show 2 * (a.length + b.length) = 8*t by omega] at k
  have r : sq ((D.rate a b)^t) ≤ sq ((D.scale t)^t) := sq_mono lo (Color.pow_mon _ h k)
  have := nn a
  have := nn b
  grind

theorem average_bound (hp : 0 < ρ) (ht : ρ ≤ 1) (t : Nat)
    (hv : (D.items.length : Rat)⁻¹ * ↑(t+t) ≤ ρ * ρ) :
    (D.average t fun b ↦ D.average t fun a ↦ sq ((D.rate a b)^t)) ≤ D.error t ρ := by
  let P := D.average t
  have A := D.average_avg t
  have r := D.rare hp ht t hv
  have u : (P fun b ↦ P fun a ↦ sq ((D.rate a b)^t)) ≤
      P fun b ↦ P fun a ↦ sq ((D.scale t)^t) + D.vanished a + D.vanished b := by
    apply draws_only
    intro b hb
    apply draws_only
    intro a ha
    exact D.charge t a b ha hb
  refine Rat.le_trans u ?_
  have av : IsAverage P := A
  rw [show (fun b ↦ P fun a ↦ sq ((D.scale t)^t) + D.vanished a + D.vanished b) =
      (fun b ↦ sq ((D.scale t)^t) + P D.vanished + D.vanished b) by
        funext b; rw [P.add, P.add, av.const, av.const]]
  rw [P.add, av.const]
  unfold P error
  grind

theorem bias (period : ∀ x : F, x^(2^m) = x) (odd : ∃ i, m = 2*i+1)
    (all : List K) (ha : ∀ i, i ∈ all) (hp : 0 < ρ) (ht : ρ ≤ 1) (t : Nat)
    (hv : (D.items.length : Rat)⁻¹ * ↑(t+t) ≤ ρ * ρ)
    (hd : 0 < d) (he : 0 ≤ e) (budget : D.error t ρ ≤ eighth (d*d*d*e)) :
    Bias (law all) (D.arm L.u t) (D.arm L.v t) (D.arm L.w t) d e (D.chi L m) := by
  refine ⟨law_avg _, act_preserves _ _ _ _ _ ha, act_preserves _ _ _ _ _ ha,
    act_preserves _ _ _ _ _ ha, hd, he, ?_, ?_⟩
  · intro x
    unfold chi
    cases D.out L m x <;> decide
  · apply (law_avg all).bound
    intro x
    change cube (draws D.cell t) (draws D.cell t) (draws D.cell t) (D.test L m t x) ≤ _
    rw [D.corners L period odd]
    exact Rat.le_trans (D.average_bound hp ht t hv) budget

end Branching.Program.Three.Deck
