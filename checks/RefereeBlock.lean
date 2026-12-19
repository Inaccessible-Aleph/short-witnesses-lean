import CubeProgram

/- Referee check for both signs on every live square used in Lemma 2. -/
namespace Branching.Program.Parts
open TraceBias TraceBias.Cube TraceBias.Block Lean.Grind
variable {K : Type} [Field K] [IsCharP K 2] {m w : Nat}

theorem referee_block (P : Parts K) (B : Block K m w)
    (rows : B.xs.Sublist P.y) (cols : B.ys.Sublist P.z)
    (r : P.Four) (hc : B.c = Pole.weight (P.dx r) (P.dy r)) (x : Bits K)
    (s : Bool) :
    Polar.sign s * (law B.ys fun z ↦ law B.xs fun y ↦
      P.product m r (turnList B.xs y (turnList B.ys z x))) ≤
        ((2 : Rat)^((w+31)/32))⁻¹ := by
  simp only [P.block_product B rows cols r hc x]
  have pos : 0 < (2 : Rat)^((w+31)/32) := Rat.pow_pos (by decide)
  apply Rat.le_of_mul_le_mul_left _ pos
  rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt pos)]
  exact B.affine_average (fun i ↦ tr m (B.c i * poles P.z x i))
    (fun q ↦ tr m (P.interaction B.c (turnList B.ys q x))) s

#check referee_block
#print axioms referee_block
end Branching.Program.Parts
