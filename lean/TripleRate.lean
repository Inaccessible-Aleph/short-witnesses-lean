import TripleLengths

/-!
# The explicit coefficient at polynomially many states

Even a mixture of deterministic machines cannot achieve advantage
greater than 4 · 2^(-2^(floor(log2 N / 16))) below the time threshold.
No assumption is made on the query order.
-/
open Lean.Grind
namespace Branching.Program.Three

open TraceBias TraceBias.Cube Family Branching.Program.Dyadic

variable {C N T S : Nat} {Q I F : Type} {f : Boolean N}

theorem sign_agree (b c : Bool) :
    Polar.sign b * Polar.sign c = 2 * (if b = c then 1 else 0) - 1 := by
  cases b <;> cases c <;> decide +kernel

theorem at_time (A : Machine (Fin N) Q) (sol : Computes A f T) :
    successRate A f T = 1 := by
  unfold successRate Rename.accuracy
  have e (x : Bits (Fin N)) : A.report (A.run x T A.entry) = f x := by
    obtain ⟨r, u, v, w⟩ := sol x
    rw [← Nat.add_sub_of_le u, A.run_add, A.halted _ _ _ v]
    exact w
  simp only [e, ↓reduceIte, (law_avg _).one]

/-- The threshold as a condition on the output probability. -/
structure Hard (f : Boolean N) : Prop where
  short : ∀ {R : Type} {s t : Nat}, 1024 ≤ N.log2 → s+1 ≤ scale N →
    ∀ (A : Machine (Fin N) R) (qs : List R), (∀ q, q ∈ qs) → qs.length ≤ 2^s →
    t ≤ passes N * (side N * side N) →
    -(4*tiny (scale N)) ≤ 2*successRate A f t-1 ∧
    2*successRate A f t-1 ≤ 4*tiny (scale N)

theorem Hard.mixture (hf : Hard f) (h : 1024 ≤ N.log2) (u : S+1 ≤ scale N)
    (A : I → Machine (Fin N) Q) (μ : Mass I) (av : IsAverage μ)
    (qs : List Q) (all : ∀ q, q ∈ qs) (size : qs.length ≤ 2^S)
    (adv : 4*tiny (scale N) < 2*(μ fun i ↦ successRate (A i) f T)-1) :
    N*N.log2 < 65536*T := by
  apply strict_time h
  apply Nat.lt_of_not_le
  intro t
  have a := av.bound (f:=fun i ↦ 2*successRate (A i) f T-1)
    fun i ↦ (hf.short h u (A i) qs all size t).2
  rw [μ.sub, μ.scale, av.one] at a
  grind

theorem Hard.direct (hf : Hard f) (h : 1024 ≤ N.log2) (u : S+1 ≤ scale N)
    (A : Machine (Fin N) Q) (qs : List Q) (all : ∀ q, q ∈ qs) (size : qs.length ≤ 2^S)
    (sol : Computes A f T) : N*N.log2 < 65536*T := by
  apply strict_time h
  apply Nat.lt_of_not_le
  intro t
  have a := (hf.short h u A qs all size t).2
  have b : 4 ≤ scale N := p2_le (show 2 ≤ N.log2/16 by omega)
  have c := tiny_anti b
  have e : 4*tiny 4 < 1 := by decide +kernel
  rw [at_time A sol] at a
  grind

theorem Hard.poly (hf : Hard f) (h : 2^(max C 1024) ≤ N)
    (A : Machine (Fin N) Q) (qs : List Q) (all : ∀ q, q ∈ qs)
    (size : qs.length ≤ N^C) (sol : Computes A f T) : N*N.log2 < 65536*T := by
  obtain ⟨a,b⟩ := Nat.max_le.mp (log_after h)
  exact hf.direct b (poly_space a b) A qs all (Nat.le_trans size (states _ _)) sol

theorem Hard.random (hf : Hard f) (h : 2^(max C 1024) ≤ N)
    (A : I → Machine (Fin N) Q) (μ : Mass I) (av : IsAverage μ)
    (qs : List Q) (all : ∀ q, q ∈ qs) (size : qs.length ≤ N^C)
    (adv : 4*tiny (scale N) < 2*(μ fun i ↦ successRate (A i) f T)-1) :
    N*N.log2 < 65536*T := by
  obtain ⟨a,b⟩ := Nat.max_le.mp (log_after h)
  exact hf.mixture b (poly_space a b) A μ av qs all (Nat.le_trans size (states _ _)) adv

variable [Field F] [IsCharP F 2] (D : Deck F) (L : Layout (Fin N) F)

omit [IsCharP F 2] in
theorem signed_eq (m T : Nat) (A : Machine (Fin N) Q) :
    law (List.finRange N) (signed D L A m T) = 2*successRate A (D.out L m) T-1 := by
  unfold signed Deck.chi successRate Rename.accuracy
  simp only [sign_agree, Mass.sub, Mass.scale, (law_avg _).one]

theorem hard (length : D.items.length = side N)
    (period : ∀ x : F, x^(2^width N) = x) : Hard (D.out L (width N)) where
  short h u A qs all size time := by
    have r := correlation D L (List.finRange N) A List.mem_finRange qs all size
      period (odd_width N) (show 0 < scale N from p2 _)
      (by rw [length]; exact pay h u)
      (by rw [D.grid_size, length]; exact time)
    rw [signed_eq] at r
    exact r

end Branching.Program.Three
