import FineChecks
import SymbolConversion
import EqualMarginal
import UniformRates
import TightCodes

/-! Printed types expose the two grids, finite bounds, upper rates and
    existence quantifiers. The remaining declarations are audited by name. -/

#print axioms Branching.Program.Paper.ClockProof.EqualMarginal.Law.mono
#print axioms Branching.Program.Paper.ClockProof.EqualMarginal.Law.const
#print axioms Branching.Program.Paper.ClockProof.EqualMarginal.Law.minus'
#print axioms Branching.Program.Paper.ClockProof.EqualMarginal.Law.plus'
#print axioms Branching.Program.Paper.ClockProof.EqualMarginal.Law.times'
#print axioms Branching.Program.Paper.ClockProof.EqualMarginal.Law.retain
#print axioms Branching.Program.Paper.ClockProof.EqualMarginal.Law.cardinal
#print axioms Branching.Program.Paper.ClockProof.EqualMarginal.Law.sp
#print axioms Branching.Program.Paper.ClockProof.EqualMarginal.Law.start
#check Branching.Program.Paper.ClockProof.EqualMarginal.Law.step
#print axioms Branching.Program.Paper.ClockProof.EqualMarginal.Law.step
#print axioms Branching.Program.Paper.ClockProof.EqualMarginal.Law.advanceFine
#print axioms Branching.Program.Paper.ClockProof.EqualMarginal.Law.envelopeFine
#check Branching.Program.Paper.ClockProof.EqualMarginal.Law.paper_grid
#print axioms Branching.Program.Paper.ClockProof.EqualMarginal.Law.paper_grid
#print axioms Branching.Program.Paper.Encoded.Reconstruction.charges_le
#print axioms Branching.Program.Paper.Encoded.Reconstruction.restore
#print axioms Branching.Program.Paper.Encoded.Reconstruction.undo
#print axioms Branching.Program.Paper.Encoded.Reconstruction.liftError
#print axioms Branching.Program.Paper.Encoded.Reconstruction.one_free
#print axioms Branching.Program.Paper.Encoded.Reconstruction.thin
#print axioms Branching.Program.Paper.Encoded.Reconstruction.remote
#check Branching.Program.Paper.Encoded.Reconstruction.sharp
#print axioms Branching.Program.Paper.Encoded.Reconstruction.sharp
#print axioms Branching.Program.Paper.Encoded.Coding.in_cell
#print axioms Branching.Program.Paper.Encoded.Coding.right
#print axioms Branching.Program.Paper.Encoded.Coding.wrong
#print axioms Branching.Program.Paper.Encoded.Coding.frozen
#print axioms Branching.Program.Paper.Encoded.Coding.pos_upper
#print axioms Branching.Program.Paper.Encoded.Coding.toggle
#print axioms Branching.Program.Paper.Encoded.Coding.tail
#print axioms Branching.Program.Paper.Encoded.Coding.fiber
#print axioms Branching.Program.Paper.Encoded.Coding.cost
#print axioms Branching.Program.Paper.Encoded.Coding.inside
#check Branching.Program.Paper.Encoded.Coding.binary_finite
#print axioms Branching.Program.Paper.Encoded.Coding.binary_finite
#print axioms Branching.Program.Paper.Encoded.Coding.overhead
#print axioms Branching.Program.Paper.Encoded.Coding.eventual_cost
#print axioms Branching.Program.Paper.Encoded.Coding.adjust
#check Branching.Program.Paper.Encoded.Coding.density
#print axioms Branching.Program.Paper.Encoded.Coding.density
#print axioms Branching.Program.Paper.Encoded.Coding.labelCost
#print axioms Branching.Program.Paper.Encoded.Coding.denominator
#print axioms Branching.Program.Paper.Encoded.Coding.width_bound
#print axioms Branching.Program.Paper.Encoded.Coding.normalizeCounts
#print axioms Branching.Program.Paper.Encoded.Coding.data_bound
#print axioms Branching.Program.Paper.Encoded.Coding.sqCost
#check Branching.Program.Paper.Encoded.Coding.arbitrary_bound
#print axioms Branching.Program.Paper.Encoded.Coding.arbitrary_bound
#check Branching.Program.Paper.Encoded.Coding.binary_bound
#print axioms Branching.Program.Paper.Encoded.Coding.binary_bound
#print axioms Branching.Program.Paper.Encoded.Coding.pay
#print axioms Branching.Program.Paper.Encoded.Coding.binary_injective
#check Branching.Program.Paper.Encoded.Coding.ordinary
#print axioms Branching.Program.Paper.Encoded.Coding.ordinary
#check Branching.Program.Paper.Encoded.Coding.arbitrary_code
#print axioms Branching.Program.Paper.Encoded.Coding.arbitrary_code
#print axioms Branching.Program.Paper.Encoded.Coding.acyclic
#print axioms Branching.Program.Paper.Encoded.Coding.back
#print axioms Branching.Program.Paper.Encoded.Coding.finish
#print axioms Branching.Program.Paper.Encoded.Coding.accepts
#print axioms Branching.Program.Paper.Encoded.Coding.layer_card
#print axioms Branching.Program.Paper.Encoded.Coding.reserve
#print axioms Branching.Program.Paper.Encoded.Coding.realize
#print axioms Branching.Program.Paper.Encoded.Coding.finish_two
#check Branching.Program.Paper.Encoded.Coding.sound
#print axioms Branching.Program.Paper.Encoded.Coding.sound
#check Branching.Program.Paper.Encoded.Coding.leak
#print axioms Branching.Program.Paper.Encoded.Coding.leak
#print axioms Branching.Program.Paper.Encoded.Coding.lower_mode
#print axioms Branching.Program.Paper.Encoded.Coding.interior
#print axioms Branching.Program.Paper.Encoded.Coding.gap
#print axioms Branching.Program.Paper.Encoded.Coding.primes
#check Branching.Program.Paper.Encoded.Coding.windows
#print axioms Branching.Program.Paper.Encoded.Coding.windows
#print axioms Branching.Program.Paper.Encoded.Coding.layer_log
#print axioms Branching.Program.Paper.Encoded.Coding.leak_log
#print axioms Branching.Program.Paper.Encoded.Coding.error_log
#print axioms Branching.Program.Paper.Encoded.Coding.convert
#print axioms Branching.Program.Paper.Encoded.Coding.exact_window
#print axioms Branching.Program.Paper.Encoded.Coding.error_window
#print axioms Branching.Program.Paper.Encoded.Coding.Hnonneg
#check Branching.Program.Paper.Encoded.Coding.tight
#print axioms Branching.Program.Paper.Encoded.Coding.tight
#check Branching.Program.Paper.Encoded.Coding.half
#print axioms Branching.Program.Paper.Encoded.Coding.half

/-! Nine additional type applications. The first two unfold the short event
    down to the list of literals. The final application instantiates the
    sharper finite bound on the bit set Fin (n * Nat.clog 2 q). -/
noncomputable section
namespace Branching.Program.Paper.ExpandedApplications
open Branching.Program Branching.Program.Paper Family.Canonical Family.Formula
open TraceBias Witness Real Filter
open scoped Classical
abbrev X (n : ℕ) := Fin n → Bool
def pop {n : ℕ} (e : X n → Prop) : ℝ := (Finset.univ.filter e).card
def early {n : ℕ} {Q : Type} (G : Graph (Fin n) Q) (t : ℕ) (x : X n) :=
  ∃ w : List (Fin n × Bool), G.Walk G.source w G.sink ∧
    (∀ l ∈ w, x l.1 = l.2) ∧ w.length ≤ t
def R (n : ℕ) (s : ℝ) (l : Finset (X n)) : ℝ := n/(s+((n:ℝ)-logb 2 l.card)+2)

example (η : ℝ) (hη : 0 < η) :
    ∃ R₀ : ℝ, ∀ {N T : ℕ} {Q : Type} [Fintype Q] (G : Graph (Fin N) Q)
      (b : Bool) (S : ℝ), (Fintype.card Q:ℝ) ≤ (2:ℝ)^S →
      pop (fun x ↦ early G T x ∧ quartic N x ≠ b) ≤ (2:ℝ)^((1-η)*N) →
      ∀ L : Finset (X N), L.Nonempty →
      (∀ x ∈ L, quartic N x = b ∧ early G T x) → R₀ ≤ R N S L →
      (N:ℝ) * (√(log (log (R N S L))) / log (log (log (R N S L)))) / (2:ℝ)^45 ≤ T :=
  DirectFine.paper_time η hη

example {a : ℝ → ℝ} (ha : Tendsto a atTop atTop) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ {T : ℕ} {Q : Type} [Fintype Q] (G : Graph (Fin n) Q)
      (b : Bool) (S : ℝ), (T:ℝ) < (n:ℝ) * (√(a n) / log (a n)) / (2:ℝ)^47 →
      (Fintype.card Q:ℝ) ≤ (2:ℝ)^S →
      pop (fun x ↦ early G T x ∧ quartic n x ≠ b) ≤ (2:ℝ)^((1-η)*n) →
      (∃ x, quartic n x = b) ∧
      pop (fun x ↦ quartic n x = b ∧ early G T x) / (2:ℝ)^n <
        (2:ℝ)^(S + 2 - (n:ℝ)/exp (exp (a n / 4))) ∧
      pop (fun x ↦ quartic n x = b ∧ early G T x) / pop (fun x ↦ quartic n x = b) <
        (2:ℝ)^(S + 6 - (n:ℝ)/exp (exp (a n / 4))) :=
  DirectFine.paper_pair ha η hη

example {c : ℝ} (hc : 1/5 ≤ c) :
    ∀ᶠ n : ℕ in atTop, ∀ b : Bool,
      ∃ (Q : Type) (_fq : Fintype Q) (G : Graph (Fin n) Q) (ρ : Q → ℕ),
        (∀ a l d, G.edge a l d → ρ d < ρ a) ∧ Fintype.card Q ≤ 73728*n^6 + 2 ∧
        (∀ x, G.Accepts x ↔ quartic n x = b) ∧ (fiber n b).Nonempty ∧
        (2:ℝ)^(-(c*n)) <
          pop (fun x ↦ quartic n x = b ∧
            ¬ (G.Accepts x ∧ ∀ w, G.Walk G.source w G.sink → (∀ l ∈ w, x l.1 = l.2) →
              (n:ℝ)*(√(log (log n)) / log (log (log n)))/2^47 ≤ (w.length:ℝ))) /
          pop (fun x ↦ quartic n x = b) :=
  DirectFine.paper_obstruction hc

section
open Information TraceBias.Cube Strong Branching.Program.Dyadic Review Witness.Graph
example {N S t d h : ℕ} {Q : Type} [Fintype Q]
    (hn : 5 ≤ N) (G : Graph (Fin N) Q) (b : Bool) (size : Fintype.card Q ≤ 2^S)
    (ht : 2^20*(t+1) ≤ h)
    (good : ((2:Rat)^d)⁻¹ ≤ probability (G.Short (t*N)))
    (err : probability (fun x ↦ G.Accepts x ∧ quartic N x ≠ b) ≤ ((2:Rat)^(N/h))⁻¹) :
    ∃ m r p W : ℕ, FineScales (h+2^360) m r p W ∧ N < W^32*(S+d+2) :=
  DirectFine.paper_finite hn G b size ht good err
variable {N A p S d t : ℕ} {Q : Type} [Fintype Q]
example (hn : 5 ≤ N) (G : Graph (Fin N) Q) (value : Bool)
    (size : Fintype.card Q ≤ 2^S) (r : ratio t ≤ A) (slots : p = slotCount A)
    (large : reserve p * reserve p ≤ N/5)
    (good : ((2:Rat)^d)⁻¹ ≤ probability (G.Short (t*N)))
    (err : probability (fun x ↦ G.Accepts x ∧ quartic N x ≠ value) ≤
      ((2:Rat)^(7*(2^height p*((N/5)/reserve p))+2))⁻¹) :
    (N/5)/reserve p < 16*(d+S*p+1)+16 :=
  FixedReview.fixed_interval hn G value size r slots large good err

example (hn : 5 ≤ N) (G : Graph (Fin N) Q) (value : Bool)
    (size : Fintype.card Q ≤ 2^S) (r : ratio t ≤ A) (slots : p = slotCount A)
    (large : reserve p * reserve p ≤ N/5)
    (good : ((2:Rat)^d)⁻¹ ≤ probability (G.Short (t*N)))
    (err : probability (fun x ↦ G.Accepts x ∧ quartic N x ≠ value) ≤
      ((2:Rat)^(N/A))⁻¹) :
    N < 80 * (p+1) * reserve p * (d+S+2) :=
  FixedReview.fixed_error hn G value size r slots large good err

end
section
variable {N : ℕ}
example (big : 4096 ≤ N/5) :
    ∃ (Q : Type) (_inst : Fintype Q) (G : Graph (Fin N) Q) (ρ : Q → ℕ),
      (∀ a l d, G.edge a l d → ρ d < ρ a) ∧ Fintype.card Q ≤ 32*N^4 ∧
      (∀ x, G.Accepts x ↔ quartic N x = false) ∧ (fiber N false).Nonempty ∧
      (2:ℝ)^(-((N:ℝ)/5)) <
        ((events (fun x ↦ quartic N x = false ∧ G.Short (N/5) x)).card:ℝ) /
          (fiber N false).card :=
  ZeroSlice.finite_zero big
example (hn : 4096 ≤ N/5) :
    ∃ (Q : Type) (_inst : Fintype Q) (G : Graph (Fin N) Q) (ρ : Q → ℕ),
      (∀ a l d, G.edge a l d → ρ d < ρ a) ∧ Fintype.card Q ≤ (N/5)*(8192*N^6) + 2 ∧
      (∀ x, G.Accepts x ↔ quartic N x = true) ∧ (fiber N true).Nonempty ∧
      2*(fiber N true).card ≤ (Time.quick G true N).card * 2^(N/5) :=
  LinearSlice.one hn
end
section
open Encoded
example (η δ : ℝ) (dl : 0 < δ) (du : δ < 1/2)
    {n q : ℕ} [Fact q.Prime] {V : Type}
    (owner : Fin (n * Nat.clog 2 q) → Fin n)
    (code : Fin (n * Nat.clog 2 q) → ZMod q → Bool)
    (G : Graph (Fin (n * Nat.clog 2 q)) V) (T : ℕ)
    (big : 2 ≤ n) (nq : n ≤ q) (hq : 2 < q)
    (low : (T:ℝ) ≤ δ*(n * Nat.clog 2 q:ℕ))
    (err : ((errors (sylvester q n) owner code G T).card:ℝ) ≤ (2:ℝ)^((1-η)*(n * Nat.clog 2 q:ℕ))) :
    0 < (pos (sylvester q n)).card ∧
      ((correct (sylvester q n) owner code G T).card:ℝ)/(pos (sylvester q n)).card ≤
        (2:ℝ)^(-min (1-Hbits δ) η*(n * Nat.clog 2 q:ℕ) + 3*(Nat.clog 2 q:ℝ) + n + 2) :=
  Encoded.Coding.arbitrary_bound (w:=Nat.clog 2 q) η δ dl du owner code G T
    (Fintype.card_fin _) rfl big nq hq low err
end
end Branching.Program.Paper.ExpandedApplications
end
