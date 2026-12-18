import SemanticBounds
import Quartic

/-!
# Explicit choices for the entropy calculation

These parameters favor a short certificate over a large numerical
constant. No real logarithms or asymptotic assumptions are used.
-/
namespace Branching.Program.Information

open TraceBias TraceBias.Cube Certificate Sample Color Branching.Program.Dyadic
open Witness Witness.Graph Logarithm
open scoped Classical

variable {n m p l S : Nat}

theorem twice_index (h : 2 ≤ n) : 2*n ≤ 2^n := by
  induction h with
  | refl => decide
  | @step i h ih =>
    rw [Nat.pow_succ]
    have := p2 i
    omega

theorem dyadic_plus (n : Nat) : ((2^n:Nat):Rat)+1 ≤ big (n+1) := by
  rw [←big_cast,eq_exp (n+1),Rat.pow_succ,←eq_exp]
  have := big_one n
  grind

def degreeSize (p : Nat) := 2^(p+10)
def precision (p : Nat) := 2^(2*(p+10)+1)
def smoothRad (p : Nat) := tiny (2*(p+10))
def height (p : Nat) := 2^(2*p+16)

theorem precision_cost (p : Nat) :
    prec (precision p) = smoothRad p := by
  rw [prec,precision,←big_cast,←tiny, Rat.mul_comm,half_tiny]
  rfl

theorem scale_cost (p : Nat) :
    16*big p*slack (degreeSize p) (precision p) (smoothRad p) ≤ 1 := by
  rw [slack,precision_cost]
  have e := two_one (2*(p+10))
  have k : big (2*(p+10)) = 512*big p * big (p+10+1) := by
    rw [show (512:Rat) = big 9 by decide +kernel,big_prod,big_prod,
      show 9+p+(p+10+1)=2*(p+10) by omega]
  rw [k] at e
  have a := Rat.mul_le_mul_of_nonneg_left (dyadic_plus (p+10))
    (Rat.mul_nonneg (big_nn p) (tiny_nn (2*(p+10))))
  unfold degreeSize smoothRad
  grind

theorem scale_resolution (p : Nat) :
    Resolution (degreeSize p) (precision p) (smoothRad p) := by
  have e := p2_le (show 3 ≤ p+10 by omega)
  refine ⟨e,p2 _,tiny_pos _,?_,tiny_anti ?_⟩
  · have a := scale_cost p
    rw [slack,precision_cost] at a
    have c : 0 ≤ ((degreeSize p:Rat)+1)*smoothRad p :=
      Rat.mul_nonneg (Rat.le_of_lt (by have := s_pos (degreeSize p); rw [Rat.natCast_add] at this; exact this))
        (tiny_nn _)
    have h := Rat.mul_le_mul_of_nonneg_right (big_one p) c
    grind
  · have := twice_index (show 2 ≤ p+10 by omega)
    unfold degreeSize
    omega

theorem scale_height (p : Nat) :
    32*big p*((degreeSize p:Rat)+1) ≤ (height p:Rat) := by
  unfold height degreeSize
  rw [←big_cast (2*p+16),show (32:Rat)=big 5 by decide +kernel,big_prod]
  have v := Rat.mul_le_mul_of_nonneg_left (dyadic_plus (p+10)) (big_nn (5+p))
  rw [big_prod,show 5+p+(p+10+1)=2*p+16 by omega] at v
  exact v

theorem choose_interval (p : Nat) (h : 0 < l) :
    ∃ w, l+w=2^(height p)*l ∧ 16*big p*((degreeSize p:Rat)+1) ≤ harmonic l w := by
  obtain ⟨w,b,c⟩ := long_interval h (height p)
  exact ⟨w,b,by have := scale_height p; grind⟩

/-- One constant multiplies all resource and entropy deficits.
The parameter p remains free and can be fixed once and for all. -/
def reserve (p : Nat) := 2^(demand p+height p+700)

theorem reserve_pos (p : Nat) : 0 < reserve p := p2 _

set_option exponentiation.threshold 650 in
theorem reserve_high (p : Nat) : 2^640 ≤ reserve p := p2_le (by omega)

theorem reserve_space (p : Nat) : spacing (p+7) ≤ reserve p := by
  have u : demand p < 2^(demand p) := Nat.lt_two_pow_self
  have b := Nat.le_trans (Nat.le_of_lt u) (p2_le
    (show demand p ≤ demand p+height p+700 by omega))
  change demand p ≤ reserve p at b
  unfold demand at b
  omega

theorem reserve_L (h : reserve p*reserve p ≤ n) : reserve p ≤ n/reserve p := by
  exact (Nat.le_div_iff_mul_le (reserve_pos p)).mpr h

theorem reserve_size (h : reserve p*reserve p ≤ n) : 2^640 ≤ n :=
  Nat.le_trans (reserve_high _) (Nat.le_trans (reserve_L h) (Nat.div_le_self _ _))

theorem rank_budget (h : reserve p*reserve p ≤ n) (large : 2^m ≤ 16*n) :
    64*2^m ≤ (1024*(n/reserve p))*(1024*(n/reserve p)) := by
  let v := reserve p
  let l := n/v
  have le : v ≤ l := reserve_L h
  have pos : 0 < l := Nat.lt_of_lt_of_le (reserve_pos p) le
  have z : v*l+n%v=n := Nat.div_add_mod n v
  have a : n%v<v := Nat.mod_lt n (reserve_pos p)
  have b : v*l ≤ l*l := Nat.mul_le_mul_right _ le
  have c : l ≤ l*l := Nat.le_mul_of_pos_left _ pos
  have e : n ≤ 2*(l*l) := by omega
  change 64*2^m ≤ 1024*l*(1024*l)
  rw [show 1024*l*(1024*l)=1048576*(l*l) by grind]
  omega

theorem row_budget (p n : Nat) :
    2^demand p*(2^height p*(n/reserve p)) ≤ n := by
  rw [←Nat.mul_assoc,←Nat.pow_add]
  apply Nat.le_trans _ (Nat.mul_div_le n (reserve p))
  exact Nat.mul_le_mul_right _ (p2_le (by omega))

theorem col_budget (p n : Nat) :
    4096*(2^height p*(n/reserve p)) ≤ n := by
  rw [show 4096 = 2^12 by decide,←Nat.mul_assoc,←Nat.pow_add]
  apply Nat.le_trans _ (Nat.mul_div_le n (reserve p))
  exact Nat.mul_le_mul_right _ (p2_le (by omega))

theorem blue_budget {N : Nat} (huge : 2^640 ≤ n) (len : N ≤ 5*n+4)
    (hp : 30000000 ≤ p) :
    2*N ≤ (132+p)*(n/1200000) ∧ 8192*(132*(n/1200000)) ≤ n := by
  have e := Nat.mul_le_mul_right (n/1200000) hp
  rw [Nat.add_mul]
  omega

theorem constant_room (h : 2^640 ≤ n) :
    2*0 + 3*Quartic.slack n 1 0*n ≤ 6*Quartic.level n 1*n := by
  have a : 640 ≤ n.log2 := by
    apply Nat.le_of_not_gt
    intro e
    have z := p2_le (show n.log2+1 ≤ 640 by omega)
    have := Nat.lt_log2_self (n:=n)
    omega
  have l : 64 ≤ Quartic.level n 1 := by
    rw [Quartic.level,Nat.div_one]
    omega
  have e := Nat.log2_le_self (Quartic.level n 1)
  rw [Nat.mul_zero,Nat.zero_add]
  apply Nat.mul_le_mul_right
  unfold Quartic.slack
  omega

open Lean.Grind

variable {K : Type} [Field K] [IsCharP K 2] {P : Parts K}

/-- Either output occurs with probability at least one quarter for large
blocks. Apply the deterministic estimate to a constant machine. -/
theorem atom_lower (data : Quartic.Data P m n 1) (large : 2^640 ≤ n) (v : Bool) :
    tiny 2 ≤ mass P (fun x ↦ P.output m x = v) := by
  let A : Machine K Unit := ⟨(),fun _ ↦ none,fun _ ↦ v⟩
  have e := (Quartic.uniform_bias data A [()] (by intro q; simp) (by decide)
    (constant_room large)).1
  have h : success A P m 0 = mass P (fun x ↦ P.output m x = v) := by
    apply (law P.all).congr
    intro x
    change (if v = P.output m x then 1 else 0 : Rat) = ind (P.output m x = v)
    by_cases q : v = P.output m x
    · rw [ite_eq_left q,ind_on q.symm]
    rw [ite_eq_right q,ind_off (Ne.symm q)]
  rw [h] at e
  have z : tiny (2^0) + 2*tiny 2 = 1 := by decide +kernel
  grind

end Branching.Program.Information
