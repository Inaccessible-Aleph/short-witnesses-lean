import ProbePrice

/-!
# Uniform lower thresholds for all quartic records

The original rank window can be used with a single predetermined
threshold exponent, with no dependence on the requested precision.
-/
namespace Branching.Program.Quartic.Probe
open Color Sample Three.Probe Branching.Program.Dyadic
open scoped Classical
variable {K : Type} {P : Parts K} {k l n S B : Nat}

def depth (k : Nat) := (21*k+193)/5

theorem large (k : Nat) : 32 ≤ depth k := by unfold depth; omega

theorem power (k : Nat) : 10 * depth k ≤ 42*k + 386 := by unfold depth; omega

theorem sample_price (k S B : Nat) : 3*slotBudget k S B ≤ 2^(2*depth k)*(S+B) := by
  have h : 3*(k+1) ≤ 2^(k+2) := by
    have a := Nat.lt_two_pow_self (n:=k)
    rw [Nat.pow_add 2 k 2]
    omega
  have b := p2_le (show (k+2)+(2*k+7)+(2*k+6)+2 ≤ 2*depth k by unfold depth; omega)
  rw [Nat.pow_add 2 (k+2+(2*k+7)+(2*k+6)) 2,
    Nat.pow_add 2 (k+2+(2*k+7)) (2*k+6),
    Nat.pow_add 2 (k+2) (2*k+7)] at b
  refine Nat.le_trans ?_ (Nat.mul_le_mul_right (S+B) b)
  have a := Nat.mul_le_mul_right (2^(2*k+7)*(2^(2*k+6)*4)*(S+B)) h
  rw [slotBudget,Three.segments]
  grind

theorem final_price (h : 2^(10*depth k)*(S+B) ≤ n) :
    (S+3*length (2*k+3) B)*(3*Three.segments k 4)+B ≤ 128 * unitSize n (depth k) := by
  have a := room_records k S B
  have b := sample_price k S B
  have f := p_state h
  rw [Nat.mul_comm (S+B)] at f
  have c : 3*slotBudget k S B ≤ unitSize n (depth k) := Nat.le_trans b f
  grind

theorem local_sizes (k : Nat) (base : 2^(10*depth k) ≤ n)
    (hu : n ≤ P.u.length) (hy : n ≤ P.y.length) (hz : n ≤ P.z.length) :
    ∃ L : Sizes P, L.u = threshold P.u.length (2*k+7) ∧
      L.y = threshold P.y.length (2*k+7) ∧ L.z = threshold P.z.length (2*k+7) ∧
      L.loss (width n (depth k)) ≤ sq (sq (tiny (128*unitSize n (depth k)))) := by
  let l := depth k
  have hl := large k
  have H : Window n l 64 0 0 := ⟨hl,by decide,by omega,base,by simp,by simp⟩
  have price : 2*k+7+64 ≤ 2*l+18 := by unfold l depth; omega
  have x := shift_small_n _ hu price H.slack
  have y := shift_small_n _ hy price H.slack
  have z := shift_small_n _ hz price H.slack
  let L : Sizes P := {
    s := 5*unitSize n l
    r := 8*unitSize n l
    u := threshold P.u.length (2*k+7)
    y := threshold P.y.length (2*k+7)
    z := threshold P.z.length (2*k+7)
    su := by omega
    ry := by omega
    rz := by omega
    hu := thresh_n _ _
    hy := thresh_n _ _
    hz := thresh_n _ _ }
  have t := tight_size hl n
  have cov : Bounds L (width n l) (128*unitSize n l) := {
    U := 2*k+7+4
    Y := 2*k+7+4
    Z := 2*k+7+4
    A := 8*l-3
    B := 5*l-7
    us := by unfold L; dsimp only; omega
    ys := by unfold L; dsimp only; omega
    zs := by unfold L; dsimp only; omega
    ur := pay price H _ hu
    yr := pay price H _ hy
    zr := pay price H _ hz
    ra := Nat.le_trans (rare_size hl n) hu
    ty := Nat.le_trans t hy
    tz := Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) (Nat.le_trans t hz)
    cover := margin (2*k+7) (2*k+7) (2*k+7) hl H.slack
      (Nat.lt_of_lt_of_le (p2 _) (unit_lower base)) (by unfold l depth; omega) }
  exact ⟨L,rfl,rfl,rfl,loss_bound cov⟩

end Branching.Program.Quartic.Probe
