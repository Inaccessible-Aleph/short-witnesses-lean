import Canonical
import RateTargets

/-! Read this file first for the two goals. The input is Fin N → Bool.
No finite-field hypotheses or layout choices occur in these statements. -/
namespace Branching.Program.Family.Canonical

open TraceBias Witness Information Branching.Program.Dyadic

variable {N C D T M t d : ℕ} {Q I : Type} {b : Bool}

/-- For each C and D the coefficient is (3 - 1/D)/50. -/
theorem query_bound (hN : 5 ≤ N) (c : 1 ≤ C) (hd : 1 ≤ D)
    (h : afterTime C D 0 ≤ N)
    (A : Machine (Fin N) Q) (qs : List Q) (all : ∀ q, q ∈ qs) (size : qs.length ≤ N^C)
    (sol : Computes A (quartic N) T) : (3*D-1)*N*N.log2 < 50*D*T :=
  (bounds N hN).rational c hd h A qs all size sol

/-- Random mixtures of time-capped machines under the uniform input distribution. -/
theorem mixture_bound (hN : 5 ≤ N) (c : 1 ≤ C) (hd : 1 ≤ D)
    (h : afterTime C D d ≤ N)
    (A : I → Machine (Fin N) Q) (μ : Mass I) (av : IsAverage μ)
    (qs : List Q) (all : ∀ q, q ∈ qs) (size : qs.length ≤ N^C)
    (adv : tiny (2^d) < 2*(μ fun i ↦ successRate (A i) (quartic N) T)-1) :
    (3*D-1)*N*N.log2 < 50*D*T :=
  (bounds N hN).randomized c hd h A μ av qs all size adv

/-- The ratio to N sqrt(floor(log₂ N)) exceeds every prescribed natural M. -/
theorem target_A (C M : ℕ) (c : 1 ≤ C) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ {Q : Type} {T : ℕ} (A : Machine (Fin N) Q) (qs : List Q),
      (∀ q, q ∈ qs) → qs.length ≤ N^C → Computes A (quartic N) T →
      (M*N)^2*N.log2 < T^2 := by
  refine ⟨max 5 (afterRoot C M),?_⟩
  intro N h Q T A qs all size sol
  obtain ⟨base,threshold⟩ := Nat.max_le.mp h
  exact (bounds N base).square_root c threshold A qs all size sol

/-- Only one short witness per positive input. Other accepting walks are unrestricted. -/
theorem edge_bound (hN : 5 ≤ N) (G : Graph (Fin N) Q)
    (ex : Correct G (quartic N) b) (br : Witnesses G (quartic N) b t)
    (es : List (Edge (Fin N) Q)) (cov : Covers G es) :
    2^(N/shortConstant t) ≤ es.length+1 :=
  (bounds N hN).edge_bound G ex br es cov

theorem existential_read (hN : 5 ≤ N) (G : Graph (Fin N) Q)
    (ex : Correct G (quartic N) b) (br : HasReadWitness G (quartic N) b t)
    (es : List (Edge (Fin N) Q)) (cov : Covers G es) :
    2^(N/shortConstant t) ≤ es.length+1 :=
  (bounds N hN).read_edges ex br es cov

/-- Uniform in the graph and in the choice of the accepted output value. -/
theorem target_B_short (C t : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ {Q : Type} {b : Bool} (G : Graph (Fin N) Q),
      Correct G (quartic N) b → Witnesses G (quartic N) b t →
      ∀ es, Covers G es → N^C < es.length := by
  refine ⟨max 5 (afterEdges C t),?_⟩
  intro N h Q b G ex br es cov
  obtain ⟨base,threshold⟩ := Nat.max_le.mp h
  exact (bounds N base).short_after threshold G ex br es cov

/-- The semantic read-twice model from the handoff. -/
theorem target_B (C : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ {Q : Type} {b : Bool} (G : Graph (Fin N) Q),
      Correct G (quartic N) b → SemanticTwo G →
      ∀ es, Covers G es → N^C < es.length := by
  refine ⟨max 5 (afterEdges C 2),?_⟩
  intro N h Q b G ex sem es cov
  obtain ⟨base,threshold⟩ := Nat.max_le.mp h
  exact (bounds N base).twice_after threshold G ex sem es cov

end Branching.Program.Family.Canonical
