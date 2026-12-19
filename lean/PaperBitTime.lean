import PaperBitInterpreter
import UniformMain

noncomputable section
namespace Branching.Program.Paper.Unary
open Family Family.Uniform

def work (xs : List Bool) (e : Expr) :=
  logWork xs.length (xs.length-1) + shiftWork 1 (bits xs.length) +
    8*(xs.length+1) + cost xs e (fun _ ↦ 0)

/-- The program and interpreter are chosen before the input length. -/
theorem polynomial_bits :
    ∃ e : Expr, ∀ {n : ℕ} (x : Fin n → Bool),
      run (List.ofFn x) e (fun _ ↦ 0) = digit (Canonical.quartic n x) ∧
      work (List.ofFn x) e ≤
        64*((2*(n+1))^4+1)^2 * (1+(2*(2*(n+1))^4+4)^33) := by
  refine ⟨fixedProgram,?_⟩
  intro n x
  have h := uniform_time x (fun _ ↦ 0)
  constructor
  · rw [sound]
    exact h.1
  rw [work,List.length_ofFn]
  have g := Nat.add_le_add (setup n) ((cost_bound x fixedProgram (fun _ ↦ 0)).trans
    (Nat.mul_le_mul_left (per n) h.2))
  apply le_trans g
  refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left
    (Nat.add_le_add_right (cap_upper n) 1) 2)))
  unfold per
  rw [Nat.mul_add _ 1,Nat.mul_one]

end Branching.Program.Paper.Unary
