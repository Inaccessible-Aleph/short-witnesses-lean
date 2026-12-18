import DyadicFeasible

/-!
# Direct finite bounds for a Boolean output

The readable statements are 'uniform_bias', 'accuracy_lower' and
'exact_time'. The integer log is evaluated on the size of a column block
divided by the number of space bits. Floor divisions are intentional.
A program is an arbitrary finite list of states with one Boolean query
per transition, with idle terminal states.
-/

namespace Branching.Program.Quartic

open Finite _root_.Branching.Program.Dyadic TraceBias TraceBias.Cube
open scoped Classical
open Lean.Grind

variable {K Q : Type} {S n T m d : Nat}

def level (n S : Nat) := (n/S).log2 / 10
def slack (n S d : Nat) := 64 + (level n S).log2 + d

theorem space_ok (hn : S ≤ n) (hs : 1 ≤ S) :
    2^(10*level n S)*S ≤ n := by
  have h := Nat.div_pos hn hs
  apply (Nat.le_div_iff_mul_le hs).mp
  exact Nat.le_trans (p2_le (Nat.mul_div_le _ 10)) (Nat.log2_self_le (Nat.ne_of_gt h))

theorem target_ok (l d : Nat) :
    2^26*l*(2^d+2) ≤ 2^(64+l.log2+d) := by
  have a := Nat.lt_log2_self (n:=l)
  have b : 2^d+2 ≤ 2^(d+2) := by
    rw [Nat.pow_add]
    have := p2 d
    omega
  have h := Nat.mul_le_mul (Nat.mul_le_mul_left (2^26) (Nat.le_of_lt a)) b
  rw [← Nat.pow_add,← Nat.pow_add] at h
  exact Nat.le_trans h (p2_le (by omega))

theorem has_room (hn : S ≤ n) (hs : 1 ≤ S)
    (ht : 2*T + 3*slack n S d*n ≤ 6*level n S*n) : slack n S d ≤ 2*level n S := by
  have q : 3*slack n S d*n ≤ 6*level n S*n := by omega
  have := Nat.le_of_mul_le_mul_right q (show 0 < n by omega)
  omega

theorem simplify_price (d : Nat) : 4*tiny (2^d+2) = tiny (2^d) := by
  rw [Nat.add_comm,← tiny_prod]
  exact cancel 2 _

theorem stopped (A : Machine K Q) (x : Bits K) (q : Q) {t : Nat} (h : t ≤ T)
    (hit : A.ask (A.run x t q) = none) :
    A.run x T q = A.run x t q := by
  have k := A.run_add x t (T-t) q
  rw [Nat.add_sub_of_le h, A.halted x (T-t) _ hit] at k
  exact k

/-- The time-space parameters for the field and the chosen blocks.
The point labels are already elements of K, and are all distinct within
each block and disjoint between blocks, by the definition of Parts. -/
structure Data (P : Parts K) (m n S : Nat) [Field K] : Prop where
  sp : 1 ≤ S
  size : S ≤ n
  rows : 3*n ≤ P.u.length
  left : P.y.length = n
  right : P.z.length = n
  lo : n ≤ 2^m
  hi : 2^m ≤ 16*n
  period : ∀ x : K, x^(2^m) = x

variable [Field K] [IsCharP K 2] {P : Parts K}

/-- Explicit bias bound with no auxiliary choices or probability estimates.
The input bits on the specified list are independently fair. -/
theorem uniform_bias (data : Data P m n S) (A : Machine K Q)
    (qs : List Q) (hq : ∀ q, q ∈ qs) (states : qs.length ≤ 2^S)
    (ht : 2*T + 3*slack n S d*n ≤ 6*level n S*n) :
    -tiny (2^d) ≤ 2 * success A P m T - 1 ∧
      2 * success A P m T - 1 ≤ tiny (2^d) := by
  have q := correlation A qs hq states P data.left data.right data.rows data.period
    data.lo data.hi (space_ok data.size data.sp) data.sp
    (show 64 ≤ slack n S d by unfold slack; omega)
    (has_room data.size data.sp ht) (target_ok _ _) ht
  rw [simplify_price,bias_success] at q
  exact q

/-- An accuracy above the indicated threshold forces a longer computation. -/
theorem accuracy_lower (data : Data P m n S) (A : Machine K Q)
    (qs : List Q) (hq : ∀ q, q ∈ qs) (states : qs.length ≤ 2^S)
    (advantage : tiny (2^d) < 2 * success A P m T - 1) :
    6*level n S*n < 2*T + 3*slack n S d*n := by
  apply Nat.lt_of_not_ge
  intro h
  have := (uniform_bias data A qs hq states h).2
  have ne (a c : Rat) (k : a < c) (v : c ≤ a) : False := by grind
  exact ne _ _ advantage this

/-- Exact computation on the actual input bits, with an input-dependent
halting time. The universal time bound T is on real runs only. -/
theorem exact_time (data : Data P m n S) (A : Machine K Q)
    (qs : List Q) (hq : ∀ q, q ∈ qs) (states : qs.length ≤ 2^S)
    (solves : ∀ x : Bits K, (∀ i, i ∉ P.all → x i = false) →
      ∃ t ≤ T, A.ask (A.run x t A.entry) = none ∧
        A.report (A.run x t A.entry) = P.output m x) :
    6*level n S*n < 2*T + 3*slack n S 0*n := by
  apply Nat.lt_of_not_ge
  intro h
  obtain ⟨x,support,wrong⟩ :=
    impossible A qs hq states P data.left data.right data.rows data.period
      data.lo data.hi (space_ok data.size data.sp) data.sp
      (show 64 ≤ slack n S 0 by unfold slack; omega)
      (has_room data.size data.sp h) (target_ok (level n S) 0) h
  obtain ⟨t,tt,halt,ok⟩ := solves x support
  apply wrong
  unfold answer
  rw [stopped A x A.entry tt halt, ok]

end Branching.Program.Quartic

namespace Branching.Program.Quartic

open Finite _root_.Branching.Program.Dyadic TraceBias TraceBias.Cube
open scoped Classical
open Lean.Grind

variable {K Q : Type} {N S n T m d : Nat}

def logRatio (N S : Nat) := (N/S).log2

theorem log_mono {a b : Nat} (h : a ≤ b) : a.log2 ≤ b.log2 := by
  by_cases p : a = 0
  · rw [p,Nat.log2_zero]
    omega
  · have k := Nat.le_trans (Nat.log2_self_le p) h
    have l := Nat.lt_log2_self (n:=b)
    apply Nat.le_of_not_gt
    intro j
    have := p2_le (show b.log2+1 ≤ a.log2 by omega)
    omega

theorem scale (hn : S ≤ n) (hs : 1 ≤ S) (lo : 5*n ≤ N) (hi : N ≤ 5*n+4) :
    level n S ≤ logRatio N S ∧ logRatio N S ≤ 10*level n S + 13 := by
  have s : 0 < N/S := Nat.div_pos (by omega) hs
  have h := Nat.mul_div_le ((n/S).log2) 10
  have z := Nat.lt_mul_div_succ ((n/S).log2) (show 0 < 10 by decide)
  have low := log_mono (show n/S ≤ N/S from Nat.div_le_div_right (show n ≤ N by omega))
  have u := Nat.lt_of_lt_of_le (Nat.lt_log2_self (n:=n/S))
    (p2_le (show (n/S).log2+1 ≤ 10*level n S + 10 by unfold level; omega))
  have v := (Nat.div_lt_iff_lt_mul hs).mp u
  have y : N < 2^(10*level n S+14)*S := by
    rw [show 10*level n S+14 = 10*level n S+10+4 by omega,
      Nat.pow_add 2 (10*level n S+10) 4]
    grind
  have w := (Nat.log2_lt (Nat.ne_of_gt s)).mpr ((Nat.div_lt_iff_lt_mul hs).mpr y)
  unfold logRatio
  unfold level at *
  omega

theorem convert (hn : S ≤ n) (hs : 1 ≤ S) (lo : 5*n ≤ N) (hi : N ≤ 5*n+4)
    (b : 6*level n S*n < 2*T + 3*slack n S d*n) :
    3*N*logRatio N S <
      50*T + 15*N*(69+(logRatio N S).log2+d) := by
  obtain ⟨h,u⟩ := scale hn hs lo hi
  have a := Nat.mul_le_mul_right n u
  have v := Nat.mul_le_mul_right n (log_mono h)
  have t := Nat.mul_le_mul_right (logRatio N S) hi
  have q := Nat.mul_le_mul_right (69+(logRatio N S).log2+d) lo
  have f : logRatio N S ≤ 9*n :=
    Nat.le_trans (Nat.log2_le_self _) (Nat.le_trans (Nat.div_le_self N S) (by omega))
  unfold slack at b
  grind

variable [Field K] [IsCharP K 2] {P : Parts K}

/-- Finite version of the constant 3/50, with the log-log error written out.
Here N can be any integer between 5n and 5n+4, in particular the length
of the original three-block input with n = floor(N / 5). -/
theorem total_length (data : Data P m n S) (A : Machine K Q)
    (qs : List Q) (hq : ∀ q, q ∈ qs) (states : qs.length ≤ 2^S)
    (lo : 5*n ≤ N) (hi : N ≤ 5*n+4)
    (solves : ∀ x : Bits K, (∀ i, i ∉ P.all → x i = false) →
      ∃ t ≤ T, A.ask (A.run x t A.entry) = none ∧
        A.report (A.run x t A.entry) = P.output m x) :
    3*N*logRatio N S <
      50*T + 15*N*(69+(logRatio N S).log2) :=
  convert data.size data.sp lo hi (exact_time data A qs hq states solves)

theorem average_length (data : Data P m n S) (A : Machine K Q)
    (qs : List Q) (hq : ∀ q, q ∈ qs) (states : qs.length ≤ 2^S)
    (lo : 5*n ≤ N) (hi : N ≤ 5*n+4)
    (advantage : tiny (2^d) < 2*success A P m T-1) :
    3*N*logRatio N S <
      50*T + 15*N*(69+(logRatio N S).log2+d) :=
  convert data.size data.sp lo hi (accuracy_lower data A qs hq states advantage)

end Branching.Program.Quartic

namespace Branching.Program.Quartic

open Finite _root_.Branching.Program.Dyadic
open Lean.Grind

variable {K Q I : Type} [Field K] [IsCharP K 2]
variable {P : Parts K} {N S n T m d : Nat}

/-- The mixture uses the same state and time bounds for every seed.
The average may be any normalized rational mass on the seed space. -/
theorem mixture_length (data : Data P m n S)
    (A : I → Machine K Q) (μ : Mass I) (av : IsAverage μ)
    (qs : List Q) (hq : ∀ q, q ∈ qs) (states : qs.length ≤ 2^S)
    (lo : 5*n ≤ N) (hi : N ≤ 5*n+4)
    (advantage : tiny (2^d) < 2*(μ fun i ↦ success (A i) P m T)-1) :
    3*N*logRatio N S <
      50*T + 15*N*(69+(logRatio N S).log2+d) := by
  refine convert data.size data.sp lo hi ?_
  apply Nat.lt_of_not_ge
  intro h
  have k := av.bound (b := tiny (2^d)) (fun i ↦
    (uniform_bias data (A i) qs hq states h).2)
  rw [μ.sub,μ.scale,av.one] at k
  have ne (a c : Rat) (k : a < c) (v : c ≤ a) : False := by grind
  exact ne _ _ advantage k

end Branching.Program.Quartic
