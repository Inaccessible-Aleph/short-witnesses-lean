import FamilyBounds

/-! Explicit thresholds for rational time coefficients and arbitrary
polynomial state and edge bounds. All arithmetic here is over the naturals. -/
namespace Branching.Program.Family

open TraceBias Witness Information Branching.Program.Dyadic

variable {C D N S T d n t : Nat} {F : Boolean N} {Q : Type}

/-- The loss in the final coefficient is 1/(50D). -/
def floorThreshold (D d : Nat) := max 16 (max (30*D*(70+d)) ((60*D)*(60*D)))

def stateBits (C N : Nat) := C*(N.log2+1)

def Rate (N T D n : Nat) := (3*D-1)*N*n < 50*D*T

theorem square_le_power (n : Nat) (h : 4 ≤ n) : n*n ≤ 2^n := by
  induction h with
  | refl => decide
  | @step k hk ih =>
    have a : 4 ≤ k := hk
    have b : 4*k ≤ k*k := Nat.mul_le_mul_right k hk
    rw [Nat.pow_succ]
    grind

theorem large_square (n : Nat) (h : 12 ≤ n) : 5*n*(n+1) ≤ 2^n := by
  induction h with
  | refl => decide
  | @step k hk ih =>
    have a : 12 ≤ k := hk
    have b : 12*(k+1) ≤ k*(k+1) := Nat.mul_le_mul_right _ hk
    rw [Nat.pow_succ]
    grind

theorem log_cost (h : floorThreshold D d ≤ n) :
    15*D*(70+2*n.log2+d) ≤ n := by
  unfold floorThreshold at h
  have ha : 30*D*(70+d) ≤ n := by omega
  have hb : (60*D)*(60*D) ≤ n := by omega
  have hl : 60*D*n.log2 ≤ n := by
    by_cases b : n.log2 ≤ 60*D
    · exact Nat.le_trans (Nat.mul_le_mul_left _ b) hb
    have c : 4 ≤ n.log2 := (Nat.le_log2 (by omega)).mpr (by omega)
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_not_ge b))
      (Nat.le_trans (square_le_power _ c) (Nat.log2_self_le (by omega)))
  grind

theorem time_general {l : Nat} (hd : 1 ≤ D) (hn : floorThreshold D d ≤ n)
    (low : l ≤ n) (gap : n ≤ l+2*(n.log2+1))
    (cost : 3*N*l < 50*T + 15*N*(69+l.log2+d)) : Rate N T D n := by
  have lm := Quartic.log_mono low
  have a := Nat.mul_le_mul_left (3*N) gap
  have b := Nat.mul_le_mul_left N
    (show 15*(69+l.log2+d)+3*(2*(n.log2+1)) ≤ 15*(70+2*n.log2+d) by omega)
  have x : 3*N*n < 50*T + 15*N*(70+2*n.log2+d) := by
    grind
  have z := Nat.mul_lt_mul_of_pos_left x hd
  have y := Nat.mul_le_mul_left N (log_cost hn)
  have w : (3*D-1)*N*n + N*n = 3*D*N*n := by
    rw [←Nat.add_mul,←Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  unfold Rate
  grind

theorem Time.ratio (a : Time N S T d) (hd : 1 ≤ D)
    (hn : floorThreshold D d ≤ Quartic.logRatio N S) :
    Rate N T D (Quartic.logRatio N S) :=
  time_general hd hn (Nat.le_refl _) (by omega) a

theorem states (C N : Nat) : N^C ≤ 2^stateBits C N := by
  unfold stateBits
  rw [Nat.mul_comm,Nat.pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_log2_self) _

theorem state_range (c : 1 ≤ C) (cc : C ≤ N.log2) (h : 12 ≤ N.log2) :
    1 ≤ stateBits C N ∧ stateBits C N ≤ N/5 := by
  unfold stateBits
  have a := Nat.mul_le_mul_right (N.log2+1) cc
  have hn : N ≠ 0 := by
    intro z
    subst N
    contradiction
  have b := Nat.le_trans (large_square _ h) (Nat.log2_self_le hn)
  have d := Nat.mul_pos c (Nat.succ_pos N.log2)
  constructor
  · exact d
  · apply (Nat.le_div_iff_mul_le (by decide : 0 < 5)).mpr
    grind

theorem state_gap (S N : Nat) (hs : 1 ≤ S) (size : S ≤ (N.log2+1)*(N.log2+1)) :
    N.log2 ≤ Quartic.logRatio N S+2*(N.log2.log2+1) := by
  by_cases z : N = 0
  · subst N
    exact Nat.zero_le _
  let b := N.log2.log2+1
  have a : N.log2 + 1 ≤ 2^b := Nat.lt_log2_self
  have c : S ≤ 2^(2*b) := by
    rw [Nat.two_mul,Nat.pow_add]
    exact Nat.le_trans size (Nat.mul_le_mul a a)
  have e := (Nat.div_lt_iff_lt_mul hs).mp (Nat.lt_log2_self (n:=N/S))
  have g := Nat.lt_of_lt_of_le e (Nat.mul_le_mul_left _ c)
  rw [← Nat.pow_add] at g
  have u := (Nat.log2_lt z).mpr g
  unfold Quartic.logRatio
  omega

theorem Time.polynomial (a : Time N (stateBits C N) T d)
    (hd : 1 ≤ D) (hn : floorThreshold D d ≤ N.log2)
    (c : 1 ≤ C) (cc : C ≤ N.log2) : Rate N T D N.log2 := by
  have h : 12 ≤ N.log2 := by unfold floorThreshold at hn; omega
  have hs := (state_range c cc h).1
  have l := Quartic.log_mono (Nat.div_le_self N (stateBits C N))
  have g := state_gap _ _ hs (Nat.mul_le_mul_right (N.log2+1) (by omega : C ≤ N.log2+1))
  exact time_general hd hn l g a

theorem Rate.twentieth (a : Rate N T 2 n) : N*n < 20*T := by
  unfold Rate at a
  grind

theorem Bounds.poly_exact (hb : Bounds F)
    (hd : 1 ≤ D) (hn : floorThreshold D 0 ≤ N.log2)
    (c : 1 ≤ C) (cc : C ≤ N.log2)
    (A : Machine (Fin N) Q) (qs : List Q) (all : ∀ q, q ∈ qs) (size : qs.length ≤ N^C)
    (sol : Computes A F T) : Rate N T D N.log2 := by
  obtain ⟨hs,sn⟩ := state_range c cc (by unfold floorThreshold at hn; omega)
  exact (hb.exact_time hs sn A qs all (Nat.le_trans size (states _ _)) sol).polynomial hd hn c cc

theorem Bounds.poly_average (hb : Bounds F)
    (hd : 1 ≤ D) (hn : floorThreshold D d ≤ N.log2)
    (c : 1 ≤ C) (cc : C ≤ N.log2)
    (A : Machine (Fin N) Q) (qs : List Q) (all : ∀ q, q ∈ qs) (size : qs.length ≤ N^C)
    (adv : tiny (2^d) < 2*successRate A F T-1) : Rate N T D N.log2 := by
  obtain ⟨hs,sn⟩ := state_range c cc (by unfold floorThreshold at hn; omega)
  exact (hb.average_time hs sn A qs all (Nat.le_trans size (states _ _)) adv).polynomial hd hn c cc

theorem Bounds.poly_mixture {I : Type} (hb : Bounds F)
    (hd : 1 ≤ D) (hn : floorThreshold D d ≤ N.log2)
    (c : 1 ≤ C) (cc : C ≤ N.log2)
    (A : I → Machine (Fin N) Q) (μ : Mass I) (av : IsAverage μ)
    (qs : List Q) (all : ∀ q, q ∈ qs) (size : qs.length ≤ N^C)
    (adv : tiny (2^d) < 2*(μ fun i ↦ successRate (A i) F T)-1) : Rate N T D N.log2 := by
  obtain ⟨hs,sn⟩ := state_range c cc (by unfold floorThreshold at hn; omega)
  exact (hb.mixture_time hs sn A μ av qs all (Nat.le_trans size (states _ _)) adv).polynomial hd hn c cc

theorem superpoly_factor {k : Nat} (positive : 0 < k) (h : 12 ≤ N.log2) (big : (C+1)*k ≤ N.log2) :
    N^C + 1 < 2^(N/k) := by
  have a : 2 ≤ N.log2+1 := by omega
  have b := Nat.mul_le_mul_right (N.log2+1) big
  have hn : N ≠ 0 := by
    intro z
    subst N
    contradiction
  have d := Nat.le_trans (large_square _ h) (Nat.log2_self_le hn)
  have x : stateBits C N + 2 ≤ N/k := by
    apply (Nat.le_div_iff_mul_le positive).mpr
    have g := Nat.mul_le_mul_right k a
    have m : N.log2*(N.log2+1) ≤ N := by grind
    unfold stateBits
    grind
  have y := Nat.pow_le_pow_right (n:=2) (by decide) x
  rw [Nat.pow_add] at y
  have e : 0 < 2^stateBits C N := Nat.pow_pos (by decide)
  have f := states C N
  omega

theorem superpoly (h : 12 ≤ N.log2) (big : (C+1)*shortConstant t ≤ N.log2) :
    N^C + 1 < 2^(N/shortConstant t) :=
  superpoly_factor (shortConstant_pos t) h big

theorem Bounds.poly_edges (hb : Bounds F)
    (h : 12 ≤ N.log2) (big : (C+1)*shortConstant t ≤ N.log2)
    (G : Graph (Fin N) Q) {b : Bool} (ex : Correct G F b) (br : Witnesses G F b t)
    (es : List (Edge (Fin N) Q)) (cov : Covers G es) : N^C < es.length := by
  have x := hb.edge_bound G ex br es cov
  exact Nat.lt_of_succ_lt_succ (Nat.lt_of_lt_of_le (superpoly h big) x)

theorem Bounds.poly_read (hb : Bounds F)
    (h : 12 ≤ N.log2) (big : (C+1)*shortConstant t ≤ N.log2)
    (G : Graph (Fin N) Q) {b : Bool} (ex : Correct G F b) (br : HasReadWitness G F b t)
    (es : List (Edge (Fin N) Q)) (cov : Covers G es) : N^C < es.length :=
  hb.poly_edges h big G ex (read_witnesses br) es cov

theorem Bounds.poly_twice (hb : Bounds F)
    (h : 12 ≤ N.log2) (big : (C+1)*shortConstant 2 ≤ N.log2)
    (G : Graph (Fin N) Q) {b : Bool} (ex : Correct G F b) (sem : SemanticTwo G)
    (es : List (Edge (Fin N) Q)) (cov : Covers G es) : N^C < es.length := by
  have x := hb.read_twice ex sem es cov
  exact Nat.lt_of_succ_lt_succ (Nat.lt_of_lt_of_le (superpoly h big) x)

end Branching.Program.Family
