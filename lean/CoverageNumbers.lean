import UniformRates
import TightCodes

noncomputable section
namespace Branching.Program.Encoded.Coverage
open Branching.Program ShortWitness Finset Real Witness
open scoped Classical
variable {I V : Type}

section Counts
open Encoded Encoded.Coding
variable {n q w : ℕ} [Fact q.Prime]
abbrev Vec (n q : ℕ) := Fin n → ZMod q
def Qf (x : Vec n q) : ZMod q :=
  ∑ i, ∑ j, x i * (if i = j then 0 else (-1 : ZMod q)^
    (Nat.digits 2 (i.val &&& j.val)).sum) * x j
def den (n q : ℕ) [Fact q.Prime] := (univ.filter (fun x : Vec n q ↦ Qf x = 0)).card
def win (G : Graph I V) (T : ℕ) (enc : Vec n q → I → Bool) :=
  (univ.filter (fun x ↦ Qf x = 0 ∧ short G T (enc x))).card
def err (G : Graph I V) (T : ℕ) (enc : Vec n q → I → Bool) :=
  (univ.filter (fun x ↦ Qf x ≠ 0 ∧ short G T (enc x))).card
def std (x : Vec n q) (i : Fin n × Fin w) := (x i.1).val.testBit i.2.val

-- The generic field and the concrete residues can use different
-- decision procedures for the two Finset filters. Compare their members.
set_option maxHeartbeats 1200000

theorem eDen : (pos (sylvester q n)).card = den n q := by
  unfold den pos
  apply congrArg Finset.card
  ext x
  simp only [mem_filter, mem_univ, true_and]
  exact Iff.rfl

theorem eWin (owner : I → Fin n) (value : I → ZMod q → Bool)
    (G : Graph I V) (T : ℕ) :
    (correct (sylvester q n) owner value G T).card =
      win G T (fun x ↦ fun j ↦ value j (x (owner j))) := by
  unfold win correct
  apply congrArg Finset.card
  ext x
  simp only [mem_filter, mem_univ, true_and]
  exact Iff.rfl

theorem eErr (owner : I → Fin n) (value : I → ZMod q → Bool)
    (G : Graph I V) (T : ℕ) :
    (errors (sylvester q n) owner value G T).card =
      err G T (fun x ↦ fun j ↦ value j (x (owner j))) := by
  unfold err errors
  apply congrArg Finset.card
  ext x
  simp only [mem_filter, mem_univ, true_and]
  exact Iff.rfl

theorem rate (η δ : ℝ) (dl : 0 < δ) (du : δ < 1/2)
    [Fintype I] (owner : I → Fin n) (value : I → ZMod q → Bool)
    (G : Graph I V) (T : ℕ) (count : Fintype.card I = n*w)
    (width : w = Nat.clog 2 q) (big : 2 ≤ n) (nq : n ≤ q) (odd : 2 < q)
    (low : (T:ℝ) ≤ δ*(n*w:ℕ))
    (h : (err G T (fun x : Vec n q ↦ fun j ↦ value j (x (owner j))) : ℝ) ≤
      (2:ℝ)^((1-η)*(n*w:ℕ))) :
    0 < den n q ∧
      (win G T (fun x : Vec n q ↦ fun j ↦ value j (x (owner j))) : ℝ)/(den n q : ℝ) ≤
        (2:ℝ)^(-min (1-Hbits δ) η*(n*w:ℕ) + 3*w+n+2) := by
  have a := arbitrary_bound η δ dl du owner value G T count width big nq odd low
  simp only [eDen,eWin,eErr] at a
  exact a h

end Counts
end Branching.Program.Encoded.Coverage
end
