import MatchingErrorRate
import CoverageNumbers

noncomputable section
namespace Branching.Program.Encoded.BitBounds
open Finset Witness TraceBias Real Filter
open scoped Classical Topology
set_option maxHeartbeats 1000000

open Encoded Encoded.Coding Encoded.HarmonicBound Encoded.Coverage
open Encoded.Reconstruction
variable {n q w : ℕ} [Fact q.Prime] {I V : Type}

/-- Arbitrary ownership, no assumption that the local bit functions are injective. -/
theorem arbitrary_code_bound [Fintype I] (owner : I → Fin n) (code : I → ZMod q → Bool)
    (G : Graph I V) (T : ℕ) (h : 2 ≤ n) (p : n < q) :
    let enc := fun x : Vec n q ↦ fun j ↦ code j (x (owner j))
    (win G T enc:ℝ) ≤ (q:ℝ) *
      (∑ i ∈ range (min T (Fintype.card I)+1), (Fintype.card I).choose i : ℕ) +
      ((n:ℝ) + (n:ℝ)*((n-1:ℕ):ℝ)/(2*min ((logb 2 q)^2/4) (√(q:ℝ)-1))) *
        (err G T enc:ℝ) := by
  have b := all_codes (sylvester q n) owner code G T (by simp [sylvester])
    (sylvester_mix (by omega))
  rw [ZMod.card,Fintype.card_fin,eWin,eErr] at b
  exact b

/-- The logarithm-free minimum in the leading term uses the very same graph. -/
theorem joint {w : ℕ} (G : Graph (Fin n × Fin w) V) (T : ℕ) (h : 2 ≤ n) (p : n < q) :
    (win G T (std (q:=q)):ℝ) ≤
    min ((q:ℝ)*monomials (n*w) T) ((q:ℝ)*2^T*(∑ i ∈ range q, (((i:ℝ)+1)⁻¹))^(n-1)) +
    factor n q * (err G T (std (q:=q)):ℝ) := by
  let : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have b := all_codes (sylvester q n) Prod.fst binary G T
    (by simp [sylvester]) (sylvester_mix (by omega))
  have c := HarmonicBound.ordinary (sylvester q n) G T
    (by simp [sylvester]) (sylvester_mix (by omega))
  rw [ZMod.card,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,eWin,eErr] at b
  rw [eWin,eErr] at c
  rw [← min_add_add_right]
  exact le_min b c

end Branching.Program.Encoded.BitBounds
end
