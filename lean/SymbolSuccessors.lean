import SymbolConversion

noncomputable section
namespace Branching.Program.Symbol
open Branching.Program Branching.Program.Witness
open scoped Classical

variable {N T H m D p E : ℕ} {Q : Type} [Fintype Q] {η S : ℝ}

omit [Fintype Q] in
/-- Each value has a live successor, even on the final query of the cutoff program. -/
theorem all_answers {M n k : ℕ} {A : Type}
    (C : Symbol.Code M n A) (G : Graph (Fin M) Q) {v : Symbol.Node Q M k}
    (h : Symbol.Live C G v) (test : ∀ b : Bool, v ≠ some (.inl b)) (a : A) :
    ∃ w, Symbol.Live C G w ∧ Symbol.arc C G v a w ∧ Symbol.rank w < Symbol.rank v := by
  have e : Symbol.arc C G v a (some (.inl false)) := by
    rcases v with _|(_|⟨q,i,j⟩)
    · trivial
    · exact False.elim (test _ rfl)
    · exact Or.inl rfl
  exact ⟨_,.step h e,e,Symbol.decreases C G e⟩

end Branching.Program.Symbol
end
