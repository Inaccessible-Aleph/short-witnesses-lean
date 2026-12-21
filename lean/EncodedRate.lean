import EncodedCount

noncomputable section
namespace Branching.Program.Paper.Encoded
open Real Finset Witness Filter
open scoped Classical

variable {I J K Q : Type} [Fintype I] [Fintype J] [Field K] [Fintype K]
    (A : I → I → K) (owner : J → I) (code : J → K → Bool)
    (G : Graph J Q) (T : ℕ)

/-- Dot-product sign computed by counting the common one-bits of the two
binary indices. The diagonal is erased before evaluating the form. -/
def sylvester (q n : ℕ) (i j : Fin n) : ZMod q :=
  if i = j then 0 else (-1) ^ (Nat.digits 2 (i.val &&& j.val)).sum

theorem sylvester_mix {q n : ℕ} [Fact q.Prime] (hq : 2 < q)
    (i j : Fin n) (ne : i ≠ j) :
    sylvester q n i j + sylvester q n j i ≠ 0 := by
  have two : (2:ZMod q) ≠ 0 := by
    intro h
    have m := (CharP.cast_eq_zero_iff (ZMod q) q 2).mp (by simpa using h)
    exact (not_le_of_gt hq) (Nat.le_of_dvd (by decide) m)
  refine symmetric (sylvester q n) ?_ ?_ two
  · simp only [sylvester,ne,ne.symm,↓reduceIte,Nat.and_comm i.val j.val]
  · simp [sylvester,ne]

end Branching.Program.Paper.Encoded
end
