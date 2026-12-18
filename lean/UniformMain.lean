import UniformResult

/-! An entry point stated using the algorithm's output bits. The expression
is chosen once before any size exponent, running-time factor or input length. -/
namespace Branching.Program.Family.Uniform

open TraceBias Witness Information Branching.Program.Dyadic Canonical

def output (e : Expr) (N : ℕ) : Boolean N :=
  fun x ↦ decide (e.eval x (fun _ ↦ 0) = 1)

structure Result (e : Expr) : Prop where
  runs : ∀ {N : ℕ} (x : Fin N → Bool) (r : Env),
    e.eval x r = digit (output e N x) ∧ e.steps x r ≤ (2*(2*(N+1))^4+4)^33
  small : ∀ N, Formula.Realizes (output e N) ∧ Formula.Upper (output e N)
  finite_bounds : ∀ N ≥ 5, Bounds (output e N)
  deterministic : ∀ C M : ℕ, 1 ≤ C → ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ {Q : Type} {T : ℕ} (A : Machine (Fin N) Q) (qs : List Q),
      (∀ q, q ∈ qs) → qs.length ≤ N^C → Computes A (output e N) T →
      (M*N)^2*N.log2 < T^2
  short : ∀ C t : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ {Q : Type} {b : Bool}
    (G : Graph (Fin N) Q), Correct G (output e N) b → Witnesses G (output e N) b t →
      ∀ es, Covers G es → N^C < es.length
  twice : ∀ C : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ {Q : Type} {b : Bool}
    (G : Graph (Fin N) Q), Correct G (output e N) b → SemanticTwo G →
      ∀ es, Covers G es → N^C < es.length

theorem output_eq : output fixedProgram = quartic := by
  funext N x
  rw [output,(uniform_time x _).1]
  cases quartic N x <;> rfl

theorem fixed_result : Result fixedProgram := by
  constructor
  · intro N x r
    rw [output_eq]
    exact uniform_time x r
  · intro N
    rw [output_eq]
    exact ⟨has_formula N,upper N⟩
  · rw [output_eq]
    exact bounds
  · rw [output_eq]
    exact target_A
  · rw [output_eq]
    exact target_B_short
  · rw [output_eq]
    exact target_B

theorem combined : ∃ e : Expr, e.depth = 33 ∧ Result e :=
  ⟨fixedProgram, program_depth, fixed_result⟩

end Branching.Program.Family.Uniform
