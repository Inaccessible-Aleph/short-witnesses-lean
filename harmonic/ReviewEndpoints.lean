import CodingChecks
import SymbolConversion
import PaperPrediction
import PaperContinuous
import PaperLemmaFour

/- Expanded interfaces checked independently on the previous version. -/
noncomputable section
namespace Branching.Program.Paper.Independent39
open Branching.Program Branching.Program.Paper
open Family.Canonical Family.Formula TraceBias Witness Real Filter Finset
open scoped Classical

variable {I V : Type}

def short (G : Graph I V) (T : ℕ) (z : I → Bool) :=
  ∃ l : List (I × Bool), G.Walk G.source l G.sink ∧
    (∀ d ∈ l, z d.1 = d.2) ∧ l.length ≤ T
def mass {n : ℕ} (P : (Fin n → Bool) → Prop) : ℝ := (univ.filter P).card
def ratio {n : ℕ} (S : ℝ) (L : Finset (Fin n → Bool)) :=
  n / (S + ((n:ℝ)-logb 2 L.card) + 2)

theorem atCutoff (η : ℝ) (hp : 0 < η) :
    ∃ R : ℝ, ∀ {n T : ℕ} {Q : Type} [Fintype Q] (G : Graph (Fin n) Q) (b : Bool) (S : ℝ),
      (Fintype.card Q : ℝ) ≤ (2:ℝ)^S →
      mass (fun x ↦ short G T x ∧ quartic n x ≠ b) ≤ (2:ℝ)^((1-η)*n) →
      ∀ L : Finset (Fin n → Bool), L.Nonempty →
      (∀ x ∈ L, quartic n x = b ∧ short G T x) → R ≤ ratio S L →
      (n:ℝ) * (√(log (log (ratio S L))) / log (log (log (ratio S L)))) / (2:ℝ)^45 ≤ T :=
  DirectFine.paper_time η hp

theorem bothTails {a : ℝ → ℝ} (ha : Tendsto a atTop atTop) (η : ℝ) (hp : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ {T : ℕ} {Q : Type} [Fintype Q] (G : Graph (Fin n) Q)
      (b : Bool) (S : ℝ), (T:ℝ) < (n:ℝ) * (√(a n) / log (a n)) / (2:ℝ)^47 →
      (Fintype.card Q:ℝ) ≤ (2:ℝ)^S →
      mass (fun x ↦ short G T x ∧ quartic n x ≠ b) ≤ (2:ℝ)^((1-η)*n) →
      (∃ x, quartic n x = b) ∧
      mass (fun x ↦ quartic n x = b ∧ short G T x) / (2:ℝ)^n <
        (2:ℝ)^(S + 2 - (n:ℝ)/exp (exp (a n / 4))) ∧
      mass (fun x ↦ quartic n x = b ∧ short G T x) / mass (fun x ↦ quartic n x = b) <
        (2:ℝ)^(S + 6 - (n:ℝ)/exp (exp (a n / 4))) :=
  DirectFine.paper_pair ha η hp

theorem state {n B S T : ℕ} [Fintype V] (hn : 0 < n) (hb : 0 < B)
    (A : Machine (Fin n) V) (size : Fintype.card V ≤ 2^S)
    (adv : 10*((2 : Rat)^B)⁻¹ < Readout.stateBias A (quartic n) T univ.toList) :
    let L := (n/(S+B)).log2
    3*n*L < 50*T + 3*n*(512+7*L.log2) :=
  Review.finite_bias hn hb A size adv

section Grid
open ClockProof ClockProof.EqualMarginal
variable {n p H : ℕ} (M : Model n p)

def extremes (u : 0 < M.U.card) : Law M where
  weight D := (if D = ∅ then 1/2 else 0) + (if D = M.U then 1/2 else 0)
  nn _ _ := by split_ifs <;> norm_num
  mass := by rw [sum_add_distrib]; simp; norm_num
  t := 1/2
  tp := by norm_num
  un := u
  common k hk := by
    calc
      _ = ∑ D ∈ M.U.powerset, if D = M.U then (1:ℝ)/2 else 0 := by
        apply sum_congr rfl
        intro D _
        by_cases he : k ∈ D
        · have ne : D ≠ ∅ := by intro e; rw [e] at he; simp at he
          simp [he,ne]
        · have ne : D ≠ M.U := fun h ↦ he (by rw [h]; exact hk)
          simp [he,ne]
      _ = _ := by simp

theorem averaged (μ : Law M) (f : Fin n → ℝ) :
    ∑ D ∈ M.U.powerset, μ.weight D * ∑ j ∈ D, f j = μ.t * ∑ j ∈ M.U, f j :=
  μ.retain f

theorem mesh (μ : Law M) (big : 2^360 ≤ H) (z : ℝ) (pos : 0 < z) (sm : z ≤ 1/2)
    (slack : 66*z ≤ exp (-(8*(distance H : ℝ)^2))/128)
    (cost : ∀ x ∈ M.X,
      ((∑ i, (univ.filter fun v ↦ (M.c i (M.f i x) v).isSome).card : ℕ) : ℝ) ≤
        (H:ℝ)*M.U.card)
    (lo : 8*M.delta ≤ μ.t*M.U.card)
    (g : ∀ j ∈ range ((distance H)^3+1), μ.G (instant H j) ≤ z^2) :
    (∀ j ≤ (distance H)^3, exp (-((speed j)^2)) ≤ μ.F (instant H j)) ∧
    exp (-(8*(distance H : ℝ)^2)) ≤ μ.F (instant H ((distance H)^3)) :=
  μ.paper_grid (Strong.finePlan (m:=distance H) big rfl) pos sm slack cost lo g

theorem correlated (u : 0 < M.U.card) (f : Fin n → ℝ) :
    (extremes M u).avg (fun D ↦ ∑ k ∈ D, f k) = 1/2 * ∑ k ∈ M.U, f k :=
  (extremes M u).retain f
end Grid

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

theorem masks [Fintype I] (owner : I → Fin n) (value : I → ZMod q → Bool)
    (G : Graph I V) (T : ℕ) (hn : 2 ≤ n) (odd : 2 < q) :
    let f := fun x : Vec n q ↦ fun j ↦ value j (x (owner j))
    win G T f ≤ q * (∑ k ∈ range (min T (Fintype.card I)+1), (Fintype.card I).choose k) +
      (n + n.choose 2) * err G T f := by
  let : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have h := (le_min_iff.mp (Reconstruction.sharp (sylvester q n) owner value G T
    (by simp [sylvester]) (sylvester_mix odd))).2
  rw [Fintype.card_fin,ZMod.card,eWin,eErr] at h
  exact h

theorem digits (G : Graph (Fin n × Fin w) V) (T : ℕ) (hn : 2 ≤ n) (odd : 2 < q) :
    win G T (std (q:=q)) ≤ n*q*(w+1)^(n-1)*2^T +
      (n + n.choose 2) * err G T (std (q:=q)) := by
  let : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have a := binary_finite (sylvester q n) G T (by simp [sylvester]) (sylvester_mix odd)
  rw [eWin,eErr] at a
  exact a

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

theorem binaryRate (η δ : ℝ) (G : Graph (Fin n × Fin w) V) (T : ℕ)
    (width : w = Nat.clog 2 q) (big : 2 ≤ n) (nq : n ≤ q) (odd : 2 < q)
    (low : (T:ℝ) ≤ δ*(n*w:ℕ))
    (h : (err G T (std (q:=q)) : ℝ) ≤ (2:ℝ)^((1-η)*(n*w:ℕ))) :
    0 < den n q ∧ (win G T (std (q:=q)) : ℝ)/(den n q : ℝ) ≤
      (2:ℝ)^(-min (1-δ) η*(n*w:ℕ) + 3*w+n+2 + n*logb 2 (w+1)) := by
  have a := binary_bound η δ G T width big nq odd low
  simp only [eDen,eWin,eErr] at a
  exact a h

def witness (q n : ℕ) [Fact q.Prime] (δ η γ : ℝ) (must : Prop) : Prop :=
  let M := n*Nat.clog 2 q
  ∃ (L V : Type) (_inst : Fintype L) (c : ZMod q → L → Bool) (G : Graph (Fin n × L) V) (T : ℕ),
    @Fintype.card L _inst = Nat.clog 2 q ∧ Function.Injective c ∧ Finite V ∧
    (∃ r : V → ℕ, ∀ a l b, G.edge a l b → r b < r a) ∧
    (T:ℝ) ≤ δ*M ∧
    (must → err G T (fun x : Vec n q ↦ fun j ↦ c (x j.1) j.2) = 0) ∧
    (err G T (fun x : Vec n q ↦ fun j ↦ c (x j.1) j.2) : ℝ) ≤ (2:ℝ)^((1-η)*M) ∧
    0 < den n q ∧ (2:ℝ)^(-γ*M) ≤
    (win G T (fun x : Vec n q ↦ fun j ↦ c (x j.1) j.2) : ℝ)/(den n q : ℝ)

theorem optimal (δ η ε : ℝ) (dl : 0 < δ) (du : δ ≤ 1/2) (pos : 0 < η)
    (ep : 0 < ε) (N : ℕ) :
    ∃ (n q : ℕ) (_prime : Fact q.Prime), N ≤ n ∧ 3 ≤ n ∧
    (∃ d : ℕ, n = 2^d) ∧ n < q ∧ q < 2*n ∧
    witness q n δ η (1-Hbits δ+ε) True ∧
    witness q n δ η (min (1-Hbits δ) η + ε) (1-Hbits δ ≤ η) := by
  simpa only [Achieved,witness,eDen,eWin,eErr,DAG,coded] using tight δ η ε dl du pos ep N

theorem boundary (η ε : ℝ) (hp : 0 < η) (ep : 0 < ε) (N : ℕ) :
    ∃ (n q : ℕ) (_prime : Fact q.Prime), N ≤ n ∧ 3 ≤ n ∧
      (∃ d : ℕ, n = 2^d) ∧ n < q ∧ q < 2*n ∧ witness q n (1/2) η ε True := by
  obtain ⟨a,b,h,u,v,l,r,s,m,_⟩ := optimal (1/2) η ε (by norm_num) le_rfl hp ep N
  rw [half, sub_self,zero_add] at m
  exact ⟨a,b,h,u,v,l,r,s,m⟩
end Counts
#print axioms atCutoff
#print axioms bothTails
#print axioms state
#print axioms extremes
#print axioms averaged
#print axioms mesh
#print axioms correlated
#print axioms eDen
#print axioms eWin
#print axioms eErr
#print axioms masks
#print axioms digits
#print axioms rate
#print axioms binaryRate
#print axioms optimal
#print axioms boundary
end Branching.Program.Paper.Independent39
end
