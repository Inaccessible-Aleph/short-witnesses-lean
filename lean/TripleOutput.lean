import TripleLinear

/-!
# A trilinear Boolean output and its four-corner difference

Evaluate two reciprocal sums and weight their product with the bits in
the third grid. Take the Boolean field trace after summing. The product
of four signs for the first two directions is one character in the third.
-/
open Lean.Grind

namespace Branching.Program.Three.Deck

open TraceBias TraceBias.Cube Triple

variable {F K : Type} [Field F] (D : Deck F) (L : Layout K F)

/-- The input grid indexed by f specifies a binary linear combination
of reciprocal functions with field coefficients. -/
def row (f : F × F → K) (x : Bits K) (y : F) :=
  lin f x (fun z ↦ z.2 / (y + z.1)) D.grid

def eval (x : Bits K) : F :=
  lin L.w x (fun z ↦ z.2 * (D.row L.u x z.1 * D.row L.v x z.1)) D.grid

noncomputable def out (m : Nat) (x : Bits K) : Bool := Block.tr m (D.eval L x)

noncomputable def chi (m : Nat) (x : Bits K) := Polar.sign (D.out L m x)

noncomputable def test (m t : Nat) (x : Bits K) :=
  phase (D.arm L.u t) (D.arm L.v t) (D.arm L.w t) (D.chi L m) x

def shifted (x : Bits K) (a b : Slots F) (z : F × F) :=
  z.2 * ((D.row L.u x z.1 + reply a z.1) * (D.row L.v x z.1 + reply b z.1))

def diff (a b : Slots F × Slots F) (z : F × F) :=
  z.2 * coupled (a.1 ++ a.2) (b.1 ++ b.2) z.1

variable [IsCharP F 2]

theorem test_value (m t : Nat) (x : Bits K) (a b c : Slots F) :
    D.test L m t x a b c = psi m (lin L.w ((D.arm L.w t).act c x) (D.shifted L x a b) D.grid) := by
  let y := (D.arm L.v t).act b ((D.arm L.u t).act a x)
  let z := (D.arm L.w t).act c y
  have u (i : F) : D.row L.u z i = D.row L.u x i + reply a i := by
    unfold row z y
    rw [D.lin_other L.w L.u t (fun a b ↦ Ne.symm (L.uw b a)),
      D.lin_other L.v L.u t (fun a b ↦ Ne.symm (L.uv b a)), D.lin_reply L.u L.iu]
  have v (i : F) : D.row L.v z i = D.row L.v x i + reply b i := by
    unfold row z y
    rw [D.lin_other L.w L.v t (fun a b ↦ Ne.symm (L.vw b a)),
      D.lin_reply L.v L.iv, D.lin_other L.u L.v t L.uv]
  have w (i : F × F) : z (L.w i) = (D.arm L.w t).act c x (L.w i) := by
    unfold z Move.act y
    rw [D.other_arm L.v L.w t L.vw, D.other_arm L.u L.w t L.uw]
  change psi m (D.eval L z) = _
  simp only [eval, u, v]
  exact congrArg (psi m) (lin_agree _ _ _ _ _ fun i _ ↦ w i)

theorem shifted_sum (x : Bits K) (a b : Slots F × Slots F) (z : F × F) :
    D.shifted L x a.1 b.1 z + D.shifted L x a.1 b.2 z +
      (D.shifted L x a.2 b.1 z + D.shifted L x a.2 b.2 z) = diff a b z := by
  simp only [shifted, diff, coupled, reply_add]
  grind

variable {m : Nat}

theorem face_value (period : ∀ x : F, x^(2^m) = x) (t : Nat) (x : Bits K)
    (a b : Slots F × Slots F) (c : Slots F) :
    face (D.test L m t x) a b c =
      psi m (lin L.w ((D.arm L.w t).act c x) (diff a b) D.grid) := by
  unfold face
  simp only [test_value, ← psi_add period, lin_add]
  have h := funext (D.shifted_sum L x a b)
  rw [h]

theorem face_cons (period : ∀ x : F, x^(2^m) = x) (t : Nat) (x : Bits K)
    (a b : Slots F × Slots F) (z : F × F) (c : Slots F) :
    face (D.test L m t x) a b (z::c) =
      psi m (diff a b z) * face (D.test L m t x) a b c := by
  rw [D.face_value L period, D.face_value L period,
    D.lin_flip L.w L.iw _ _ _ _ _ _ D.grid_nd (D.grid_mem z), psi_add period, Rat.mul_comm]

theorem face_eval (period : ∀ x : F, x^(2^m) = x) (odd : ∃ d, m = 2*d+1)
    (t : Nat) (x : Bits K) (a b : Slots F × Slots F) :
    sq (draws D.cell t (face (D.test L m t x) a b)) =
      sq ((D.rate (a.1 ++ a.2) (b.1 ++ b.2))^t) := by
  rw [draws_product _ _ _ _ (D.face_cons L period t x a b), sq_mul, D.face_value L period,
    psi_sq, Rat.mul_one]
  exact congrArg (fun v ↦ sq (v^t)) (D.rate_eval period odd (a.1 ++ a.2) (b.1 ++ b.2))

end Branching.Program.Three.Deck
