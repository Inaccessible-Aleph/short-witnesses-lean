import HarmonicCells
import FirstTight
import PrimeTransfer

noncomputable section
namespace Branching.Program.Paper.Encoded.HarmonicBound
open Finset Witness TraceBias Real Filter Coding Reconstruction
open scoped Classical Topology

/-- A simultaneous bound for the very same graph and cutoff. -/
theorem both_bounds {n q w : ℕ} [Fact q.Prime] {V : Type}
    (A : Fin n → Fin n → ZMod q) (G : Graph (Fin n × Fin w) V) (T : ℕ)
    (big : 4 ≤ n) (nq : n ≤ q)
    (zero : ∀ i, A i i = 0) (mix : ∀ i j, i ≠ j → A i j + A j i ≠ 0) :
    ((correct A Prod.fst binary G T).card:ℝ) ≤
      min ((q:ℝ)*monomials (n*w) T) ((q:ℝ)*2^T*(harmonicSum q)^(n-1)) +
      32*n^2/(log n)^2 * (errors A Prod.fst binary G T).card := by
  let : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have h := all_codes A Prod.fst binary G T zero mix
  rw [ZMod.card,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at h
  refine le_trans ?_ (add_le_add_right
    (mul_le_mul_of_nonneg_right (factor_rate big nq) (Nat.cast_nonneg _)) _)
  rw [← min_add_add_right]
  exact le_min h (ordinary A G T zero mix)

/-- Unconditional matching in the error-dominated regime on every
admissible prime, including the least one. -/
theorem error_matching (δ η ε : ℝ) (dl : 1/2 < δ) (hp : 0 < η)
    (h : η ≤ 1-δ) (ep : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ q : ℕ, ∀ [Fact q.Prime], 2^d < q → q ≤ 2*2^d →
      BinaryAchieved q (2^d) δ η (min (1-δ) η+ε) False := by
  rw [min_eq_right h]
  exact error_digits δ η ε hp (by linarith) (by linarith) ep

end Branching.Program.Paper.Encoded.HarmonicBound
end
