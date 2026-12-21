import HarmonicChecks
import ReviewEndpoints

/-! Referee applications at the statements on pp. 22–23 and 33–36.
No fixed subset size, independent-bit mask, faithful code, or DAG hypothesis
is imposed in the upper estimates. -/
noncomputable section
namespace Branching.Program.Paper.Referee40
open Finset Witness TraceBias Real Filter
open scoped Classical Topology
open ClockProof ClockProof.EqualMarginal
set_option maxHeartbeats 1000000

/-- The literal local inequality, with coefficient 66 and no grid restrictions. -/
theorem eq22 {n p : ℕ} {M : Model n p} (μ : Law M) {s h r z : ℝ}
    (hs : 0 ≤ s) (hh : 0 ≤ h) (hr : 0 < r) (cap : 2*h*r ≤ 1)
    (hz : 0 < z) (zu : z ≤ 1/2) (gap : μ.G s ≤ z^2) :
    (1-2*h*r)*μ.F s - ((2+s*r)/log 2)*exp (-(s*r)) - 66*z ≤ μ.F (s+h) := by
  have a := μ.step hs hr.le hh (show 1/2 ≤ 1-z by linarith) (by linarith)
  have c : 2*(h*r) ≤ 1 := by linarith
  have b := slackErrors (by positivity) c hz zu gap
  have low := Strong.half_two
  have l : 32/log 2 ≤ 64 := (div_le_iff₀ (by linarith : 0 < log 2)).mpr (by linarith)
  have d := b.trans (mul_le_mul_of_nonneg_right (by linarith : 2+32/log 2 ≤ 66) hz.le)
  simp only [div_eq_mul_inv] at a d ⊢
  linarith

open Encoded Encoded.Coding Encoded.HarmonicBound Independent39
open Encoded.Reconstruction
variable {n q w : ℕ} [Fact q.Prime] {I V : Type}

/-- Arbitrary ownership, no assumption that the local bit functions are injective. -/
theorem eq26 [Fintype I] (owner : I → Fin n) (code : I → ZMod q → Bool)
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

#check eq22
#check eq26
#check joint
#check first_tight
#check error_digits
#check binary_partial
#print axioms eq22
#print axioms eq26
#print axioms joint
end Branching.Program.Paper.Referee40
end
