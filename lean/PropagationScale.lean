import VariableClockBounds
import SemanticBounds
import RelativeCost

/-!
Choose the smallest admissible dyadic scale. This lemma controls the
finite combinatorial cost only, independently of the entropy estimate.
-/
namespace Branching.Program.Information

private theorem adjacent (r : ℕ) :
    4 * spacing (r+1+7) ≤ 9 * spacing (r+7) := by
  simp only [spacing, show r+1+7+1 = (r+7+1)+1 by omega]
  rw [pow_succ 2 (r+7+1)]
  calc
    _ = 2^(r+7+1) * (8 * (r+7+1+1)) := by ring
    _ ≤ 2^(r+7+1) * (9 * (r+7+1)) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

/-- The first sufficient spacing has demand at most linear in the loss parameter. -/
theorem linearSpacing (D : ℕ) (large : 1024 ≤ D) :
    ∃ r, 2*D ≤ spacing (r+7) ∧ demand r ≤ 288*D := by
  have existsScale : ∃ r : ℕ, 2 * D ≤ spacing (r+7) := by
    refine ⟨2*D, ?_⟩
    unfold spacing
    have a : 0 < 2^(2*D+7+1) := by positivity
    exact le_trans (by omega : 2*D ≤ 2*D+7+1) (Nat.le_mul_of_pos_left _ a)
  let r := Nat.find existsScale
  refine ⟨r,Nat.find_spec existsScale,?_⟩
  have least (i : ℕ) (hi : i < r) : spacing (i+7) < 2*D :=
    Nat.lt_of_not_ge fun h ↦ (Nat.not_le_of_gt hi) (Nat.find_min' existsScale h)
  unfold demand
  generalize er : r = i at least ⊢
  cases i with
  | zero => norm_num [spacing]; omega
  | succ k =>
    have u := least k (Nat.lt_succ_self _)
    have step := adjacent k
    omega

/-- Choose a spacing simultaneously meeting the separation and size constraints. -/
theorem linearRoom {D j s n : ℕ} (large : 1024 ≤ D) (window : j ≤ 4*s)
    (room : 2^(288*D)*(D*j) ≤ n) :
    ∃ r, D*j ≤ 2 * spacing (r+7) * s ∧ 2^demand r * (D*j) ≤ n := by
  obtain ⟨r,h,k⟩ := linearSpacing D large
  refine ⟨r,?_,(Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) k)).trans room⟩
  calc
    D*j ≤ D*(4*s) := Nat.mul_le_mul_left _ window
    _ = 2 * (2*D) * s := by ring
    _ ≤ 2 * spacing (r+7) * s := Nat.mul_le_mul_right s (Nat.mul_le_mul_left _ h)

end Branching.Program.Information

set_option exponentiation.threshold 700
/-! Separating the segment count from the price per changed position. -/
noncomputable section
namespace Branching.Program.Strong
open Branching.Program ClockEntropy Real
variable {H m D p E N : ℕ}

/-- Finite scales for the entropy, number of labels and available space. -/
structure PropagationScales (H m D p E : ℕ) : Prop where
  hh : 2^360 ≤ H
  hm : m = 2^224*distance H
  hd : D = 128*m^2
  hp : p = 2^D
  he : E = 2^(2^48*D)

namespace PropagationScales
variable (c : PropagationScales H m D p E)
include c

/-- The intermediate scales are ordered and leave the required loss margin. -/
theorem scales : H ≤ m ∧ 3*m+1 ≤ D ∧ D ≤ p ∧ p ≤ E ∧ 8*(16*m^2) ≤ D := by
  have hh := c.hh
  have z : H ≤ m := by
    rw [c.hm]
    exact (distance_ge hh).trans (Nat.le_mul_of_pos_left _ (by decide))
  have g : m ≤ m^2 := Nat.le_self_pow (by decide) m
  have a := c.hd
  have d : D ≤ p := by rw [c.hp]; exact Nat.lt_two_pow_self.le
  have e : p ≤ E := by
    rw [c.he,c.hp]
    apply Nat.pow_le_pow_right (by decide)
    exact Nat.le_mul_of_pos_left _ (by decide)
  exact ⟨z,by omega,d,e,by omega⟩

/-- The number of labels dominates the initial and cubic scales. -/
theorem enough : 1024 ≤ H ∧ H ≤ p ∧ p ≤ E ∧ m^3+1 ≤ p := by
  have h := c.hh
  obtain ⟨a,b,d,e,_⟩ := c.scales
  refine ⟨by omega,by omega,e,?_⟩
  have w : m^3 ≤ (2^m)^3 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le 3
  rw [← pow_mul] at w
  rw [c.hp]
  exact Nat.succ_le_of_lt (lt_of_le_of_lt w (Nat.pow_lt_pow_right (by decide) (by omega)))

/-- Logarithm of the number of labels. -/
theorem logp : (D:ℝ)*log 2 = log p := by rw [c.hp,Nat.cast_pow,Nat.cast_ofNat,log_pow]

/-- Logarithm of the space scale. -/
theorem logE : 2^48*(D:ℝ)*log 2 = log E := by
  rw [c.he,Nat.cast_pow,Nat.cast_ofNat,log_pow]
  push_cast
  norm_num

/-- The surviving weight dominates the probability of the discarded blue sets. -/
theorem weight : 16*(H:ℝ)^2 ≤ p*exp (-(16*(m:ℝ)^2)) := by
  let r := exp (16*(m:ℝ)^2)
  have hh : (1024:ℝ) ≤ H := by exact_mod_cast c.enough.1
  have hm : (H:ℝ) ≤ m := by exact_mod_cast c.scales.1
  have h : (H:ℝ) ≤ r := by unfold r; nlinarith [add_one_le_exp (16*(m:ℝ)^2)]
  have z : (8:ℝ)*(16*(m:ℝ)^2) ≤ D := by exact_mod_cast c.scales.2.2.2.2
  have pp : 0 < (p:ℝ) := by
    have e := c.enough
    exact_mod_cast (show 0 < p by omega)
  have y : r^4 ≤ p := by
    apply (log_le_log_iff (by unfold r; positivity) pp).mp
    rw [log_pow,← c.logp]
    unfold r
    rw [log_exp]
    norm_num
    linarith [mul_le_mul_of_nonneg_left half_two (Nat.cast_nonneg (α:=ℝ) D)]
  rw [exp_neg,← div_eq_mul_inv]
  apply (le_div_iff₀ (exp_pos _)).mpr
  calc
    _ ≤ r*r^2*r := by change 16*(H:ℝ)^2*r ≤ _; gcongr; linarith
    _ = r^4 := by ring
    _ ≤ _ := y

end PropagationScales
end Branching.Program.Strong
end

noncomputable section
namespace Branching.Program.Strong
open Branching.TraceBias Branching.TraceBias.Cube Branching.Program.Dyadic
open Certificate Sample Information Witness Witness.Graph Branching.Program ClockEntropy
open scoped Classical

open Real
variable {H m D p E N u d S : ℕ}

namespace PropagationScales
variable (c : PropagationScales H m D p E)
include c

/-- The large-input hypothesis leaves room for the endpoint deficit. -/
theorem margin (large : E^32*(S+d+2) ≤ N) :
    p ≤ N ∧ 0 < N ∧ E^12 ≤ √(N:ℝ) ∧ (d+S*p+1)*E^12 ≤ N := by
  obtain ⟨h,hp,pe,_⟩ := c.enough
  have ep : 0 < E := by omega
  have small : E^32 ≤ N := (Nat.le_mul_of_pos_right _ (by omega : 0 < S+d+2)).trans large
  have x := (Nat.le_self_pow (by decide : 32 ≠ 0) E).trans small
  refine ⟨by omega,by omega,?_,?_⟩
  · apply (le_sqrt (by positivity) (by positivity)).mpr
    rw [← pow_mul]
    exact_mod_cast (Nat.pow_le_pow_right ep (show 12*2 ≤ 32 by decide)).trans small
  have a : d+S*p+1 ≤ E*(S+d+2) := by
    have y := Nat.mul_le_mul_left S pe
    have l := Nat.le_mul_of_pos_left d ep
    nlinarith only [y,l,ep]
  calc
    _ ≤ E*(S+d+2)*E^12 := Nat.mul_le_mul_right _ a
    _ = E^13*(S+d+2) := by ring
    _ ≤ E^32*(S+d+2) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right ep (by decide))
    _ ≤ N := large

/-- Bound the upper end of the log-density interval in terms of the space scale. -/
theorem sliver {Δ : ℝ} (large : E^32*(S+d+2) ≤ N)
    (rows : N ≤ 9*u) (dn : 0 ≤ Δ) (bound : Δ ≤ (d+S*p+1:ℕ)) :
    p ≤ √(N:ℝ) ∧ log ((Δ+√N)/u)/4 ≤ -2*log E := by
  obtain ⟨_,n,root,defi⟩ := c.margin large
  obtain ⟨hh,hp,pe,_⟩ := c.enough
  have pos : 0 < u := by omega
  have ep : 0 < E := by omega
  have pp : (p:ℝ) ≤ E := Nat.cast_le.mpr pe
  have eq : (1:ℝ) ≤ E := by exact_mod_cast ep
  have nn : (0:ℝ) < N := by exact_mod_cast n
  have eu : (0:ℝ) < u := by exact_mod_cast pos
  have ep' : (0:ℝ) < E := by linarith
  refine ⟨pp.trans ((le_self_pow₀ eq (by decide : 12 ≠ 0)).trans root),?_⟩
  have v : Δ*E^12 ≤ (N:ℝ) :=
    (mul_le_mul_of_nonneg_right bound (by positivity)).trans (by exact_mod_cast defi)
  have a := mul_le_mul_of_nonneg_left root (sqrt_nonneg (N:ℝ))
  rw [mul_self_sqrt nn.le] at a
  have b : (18:ℝ) ≤ (E:ℝ)^4 :=
    le_trans (by exact_mod_cast (show 18 ≤ E by omega)) (le_self_pow₀ eq (by decide))
  have r : (N:ℝ) ≤ 9*u := by exact_mod_cast rows
  have z : (Δ+√N)/u ≤ 1/(E:ℝ)^8 := by
    rw [div_le_div_iff₀ eu (by positivity),one_mul]
    apply le_of_mul_le_mul_right _ (show 0 < (E:ℝ)^4 by positivity)
    rw [mul_assoc,← pow_add]
    norm_num
    linarith only [v,a,r,mul_le_mul_of_nonneg_left b eu.le]
  have y := log_le_log (by positivity) z
  rw [log_div one_ne_zero (by positivity),log_one,log_pow] at y
  norm_num at y
  linarith

end PropagationScales
end Branching.Program.Strong
end

noncomputable section
namespace Branching.Program.Strong
open Branching.TraceBias Branching.TraceBias.Cube Branching.Program.Dyadic
open Certificate Sample Information Witness Witness.Graph Branching.Program ClockEntropy
open scoped Classical

open Logarithm
variable {H m D p E N n t j a S d : ℕ}

namespace PropagationScales
variable (c : PropagationScales H m D p E)
include c

/-- The space scale pays for the linear spacing demand. -/
theorem costs : 18*D ≤ E ∧ 2^(288*D) ≤ E := by
  obtain ⟨hh,hp,pe,_⟩ := c.enough
  obtain ⟨hm,md,dp,_,_⟩ := c.scales
  have h : 1024 ≤ D := by omega
  have pp : 0 < D := by omega
  have l : 18*D ≤ E := by
    rw [c.he]
    apply le_trans _ (Nat.lt_two_pow_self.le)
    have y := Nat.le_self_pow (by decide : 2 ≠ 0) D
    omega
  refine ⟨l,?_⟩
  rw [c.he]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by decide))

/-- An admissible distance satisfies the size, rank and error requirements. -/
theorem budgets (size : n ≤ N) (len : N ≤ 9*n) (small : j*E^2 ≤ 2*N)
    (low : N ≤ j^2) (nn : 5 ≤ N) :
    2 ≤ j ∧ N ≤ (D*j)^2 ∧ 2*j ≤ n ∧ 4096*(D*j) ≤ n ∧
    2^(288*D)*(D*j) ≤ n ∧ 7*(D*j)+2 ≤ N/H := by
  obtain ⟨hh,hp,pe,_⟩ := c.enough
  obtain ⟨hm,md,_,_,_⟩ := c.scales
  obtain ⟨l,d⟩ := c.costs
  have jp : 2 ≤ j := by
    by_contra! h
    have y := Nat.pow_le_pow_left (show j ≤ 1 by omega) 2
    omega
  have pj := Nat.le_mul_of_pos_left j (by omega : 0 < D)
  have b : E*(D*j) ≤ n := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < E)
    calc
      _ = D*(j*E^2) := by ring
      _ ≤ D*(18*n) := Nat.mul_le_mul_left _ (by omega)
      _ = 18*D*n := by ring
      _ ≤ E*n := Nat.mul_le_mul_right _ l
  have col := (Nat.mul_le_mul_right (D*j) (by omega : 4096 ≤ E)).trans b
  refine ⟨jp,low.trans (Nat.pow_le_pow_left pj _),by omega,col,
    (Nat.mul_le_mul_right _ d).trans b, (Nat.le_div_iff_mul_le (by omega)).mpr ?_⟩
  calc
    _ ≤ 9*(D*j)*H := Nat.mul_le_mul_right _ (by omega)
    _ = 9*H*(D*j) := by ring
    _ ≤ E*(D*j) := Nat.mul_le_mul_right _ (by omega)
    _ ≤ N := b.trans size

/-- One slot length covers the path and bounds the work of every small blue set. -/
theorem pack (ht : 2^20*(t+1) ≤ H) (pn : p ≤ N) (len : N ≤ 9*n) :
    ∃ a : ℕ, t*N ≤ p*a ∧ p*a ≤ H*n ∧
      ∀ b : ℕ, b*H ≤ p → 8192*(b*a) ≤ n := by
  obtain ⟨hh,hp,_,_⟩ := c.enough
  have h : 0 < p := by omega
  let a := t*N/p+1
  have u : t*N ≤ p*a ∧ p*a ≤ (t+1)*N := by
    unfold a
    rw [mul_add,mul_one,add_mul,one_mul]
    have d := Nat.div_add_mod (t*N) p
    have r := Nat.mod_lt (t*N) h
    omega
  have v : 8192*(p*a) ≤ H*n := by
    calc
      _ ≤ 8192*((t+1)*(9*n)) := Nat.mul_le_mul_left _ (u.2.trans (Nat.mul_le_mul_left _ len))
      _ = (73728*(t+1))*n := by ring
      _ ≤ H*n := Nat.mul_le_mul_right _ (by omega)
  refine ⟨a,u.1,by omega,?_⟩
  intro b hb
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < H)
  rw [show H*(8192*(b*a))=8192*((b*H)*a) by ring]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hb)).trans v

end PropagationScales
end Branching.Program.Strong
end
