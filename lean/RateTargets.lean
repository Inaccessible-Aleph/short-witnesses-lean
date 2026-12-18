import SizeRates

/-! Quantified forms of the two goals, with an explicit starting length. -/
namespace Branching.Program.Family

open TraceBias Witness Information Branching.Program.Dyadic

variable {C D M N S T d n t : Nat} {F : Boolean N} {Q : Type}

theorem log_after {a : Nat} (h : 2^a ≤ N) : a ≤ N.log2 := by
  have p : 0 < 2^a := Nat.pow_pos (by decide)
  exact (Nat.le_log2 (Nat.ne_of_gt (Nat.lt_of_lt_of_le p h))).mpr h

theorem beats_sqrt (cost : N*n < 20*T) (h : 400*M^2 ≤ n) :
    (M*N)^2*n < T^2 := by
  have a : (N*n)^2 < (20*T)^2 := Nat.pow_lt_pow_left cost (by decide)
  have b := Nat.mul_le_mul_right (N^2*n) h
  have c : 400*((M*N)^2*n) < 400*T^2 := by
    rw [Nat.mul_pow,Nat.mul_pow] at a
    rw [Nat.mul_pow]
    grind
  exact Nat.lt_of_mul_lt_mul_left c

def afterTime (C D d : Nat) := 2^(max C (floorThreshold D d))
def afterRoot (C M : Nat) := 2^(max (400*M^2) (max C (floorThreshold 2 0)))
def afterEdges (C t : Nat) := 2^(max 12 ((C+1)*shortConstant t))

theorem Bounds.rational (hb : Bounds F) (c : 1 ≤ C) (hd : 1 ≤ D)
    (h : afterTime C D 0 ≤ N)
    (A : Machine (Fin N) Q) (qs : List Q) (all : ∀ q, q ∈ qs) (size : qs.length ≤ N^C)
    (sol : Computes A F T) : (3*D-1)*N*N.log2 < 50*D*T := by
  have u := Nat.max_le.mp (log_after h)
  exact hb.poly_exact hd u.2 c u.1 A qs all size sol

theorem Bounds.randomized {I : Type} (hb : Bounds F) (c : 1 ≤ C) (hd : 1 ≤ D)
    (h : afterTime C D d ≤ N)
    (A : I → Machine (Fin N) Q) (μ : Mass I) (av : IsAverage μ)
    (qs : List Q) (all : ∀ q, q ∈ qs) (size : qs.length ≤ N^C)
    (adv : tiny (2^d) < 2*(μ fun i ↦ successRate (A i) F T)-1) :
    (3*D-1)*N*N.log2 < 50*D*T := by
  have u := Nat.max_le.mp (log_after h)
  exact hb.poly_mixture hd u.2 c u.1 A μ av qs all size adv

theorem Bounds.square_root (hb : Bounds F) (c : 1 ≤ C) (h : afterRoot C M ≤ N)
    (A : Machine (Fin N) Q) (qs : List Q) (all : ∀ q, q ∈ qs) (size : qs.length ≤ N^C)
    (sol : Computes A F T) : (M*N)^2*N.log2 < T^2 := by
  have u := Nat.max_le.mp (log_after h)
  have v := Nat.max_le.mp u.2
  apply beats_sqrt _ u.1
  exact (hb.poly_exact (by decide : 1 ≤ 2) v.2 c v.1 A qs all size sol).twentieth

theorem Bounds.short_after (hb : Bounds F) (h : afterEdges C t ≤ N)
    (G : Graph (Fin N) Q) {b : Bool} (ex : Correct G F b) (br : Witnesses G F b t)
    (es : List (Edge (Fin N) Q)) (cov : Covers G es) : N^C < es.length := by
  have u := Nat.max_le.mp (log_after h)
  exact hb.poly_edges u.1 u.2 G ex br es cov

theorem Bounds.twice_after (hb : Bounds F) (h : afterEdges C 2 ≤ N)
    (G : Graph (Fin N) Q) {b : Bool} (ex : Correct G F b) (sem : SemanticTwo G)
    (es : List (Edge (Fin N) Q)) (cov : Covers G es) : N^C < es.length := by
  have u := Nat.max_le.mp (log_after h)
  exact hb.poly_twice u.1 u.2 G ex sem es cov

end Branching.Program.Family
