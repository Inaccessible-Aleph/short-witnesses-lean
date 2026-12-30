import TableCosts
import LogarithmicPrecision

/-!
# Tightening the rational coloring tail to the exponential in Proposition 2

Reserving the minimum charge from each of the two other blocks improves
the slack from 18 to at most 5. This permits the literal exponential in
the paper even with the rational moment proof of concentration.
-/

namespace Branching.Program.Dyadic
open Sample Color Branching.Program.Finite
open scoped Classical

variable {K : Type} {n l k M T D u : Nat}

private theorem sharper (H : Window n l k 0 M) (hd : 2^19*l*D ≤ 2^k)
    (hu : u+k ≤ 2*l+5) : 2^(u+6)*D*M ≤ n := by
  refine Nat.le_of_mul_le_mul_left ?_ (p2 (2*l))
  have a := Nat.mul_le_mul_left (2^(u+6)*D) H.segments
  have c := p2_le (show u+6+k+2 ≤ 2*l+19 by omega)
  rw [Nat.pow_add 2 (u+6+k) 2,Nat.pow_add 2 (u+6) k,Nat.pow_add 2 (2*l) 19] at c
  have j := Nat.mul_le_mul_right (2^(u+6)*4) hd
  have h : 2^(u+6)*D*(4*l) ≤ 2^(2*l) := by
    refine Nat.le_of_mul_le_mul_left ?_ (p2 19)
    grind
  have f := Nat.mul_le_mul_right n h
  grind

theorem sharper_feasible (P : Parts K) (hy : P.y.length = n) (hz : P.z.length = n)
    (hr : 3*n ≤ P.u.length) (H : Window n l k 0 M) (hd : 2^19*l*D ≤ 2^k)
    (time : 2*T + 3*k*n ≤ 6*l*n) :
    Feasible P T M (width n l) (tiny (128*unitSize n l)) (tiny D) := by
  rintro ⟨a,b,c⟩ h
  change a+b+c ≤ T at h
  have d := aggregate (a:=a) (b:=b) (z:=c) (l:=l) (k:=k) H.pos (by omega)
  have au : redExp n a + k ≤ 2*l+18 := by omega
  have bu : blueExp n b + k ≤ 2*l+18 := by omega
  have cu : blueExp n c + k ≤ 2*l+18 := by omega
  have u := shift_small_n P.u.length (show n ≤ P.u.length by omega) au H.slack
  have v := shift_small_n n (Nat.le_refl _) bu H.slack
  have z := shift_small_n n (Nat.le_refl _) cu H.slack
  let L : Sizes P := {
    s := 5 * unitSize n l
    r := 8 * unitSize n l
    u := threshold P.u.length (redExp n a)
    y := threshold n (blueExp n b)
    z := threshold n (blueExp n c)
    su := by omega
    ry := by omega
    rz := by omega
    hu := thresh_n _ _
    hy := hy.symm ▸ thresh_n _ _
    hz := hz.symm ▸ thresh_n _ _ }
  have x := tight_size H.large n
  have cov : Bounds L (width n l) (128*unitSize n l) := {
    U := redExp n a + 4
    Y := blueExp n b + 4
    Z := blueExp n c + 4
    A := 8*l-3
    B := 5*l-7
    us := by unfold L; dsimp only; omega
    ys := by unfold L; dsimp only; omega
    zs := by unfold L; dsimp only; omega
    ur := pay au H _ (by omega)
    yr := by rw [hy]; exact pay bu H _ (Nat.le_refl _)
    zr := by rw [hz]; exact pay cu H _ (Nat.le_refl _)
    ra := Nat.le_trans (rare_size H.large _) (by omega)
    ty := by rw [hy]; exact x
    tz := by
      rw [hz]
      exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) x
    cover := margin _ _ _ H.large H.slack (Nat.lt_of_lt_of_le (p2 _) (unit_lower H.base)) d }
  have ma : 2 ≤ redExp n a := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have mb : 5 ≤ blueExp n b := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have mc : 5 ≤ blueExp n c := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have rk := H.room
  have ua := sharper H hd (show redExp n a + k ≤ 2*l+5 by omega)
  have ub := sharper H hd (show blueExp n b + k ≤ 2*l+5 by omega)
  have uc := sharper H hd (show blueExp n c + k ≤ 2*l+5 by omega)
  refine ⟨⟨L,?_,?_,?_,loss_bound cov⟩⟩
  · exact tail false P.u.length a M (redRuns n a) (redExp n a) D
      (by have := H.pos; omega) (red_cover H.pos a hr) (red_ge _) (Nat.le_trans ua (by omega))
  · rw [hy]
    exact tail true n b M (12*blueRuns n b) (blueExp n b) D H.pos (blue_cover H.pos b)
      (blue_ge _) ub
  · rw [hz]
    exact tail true n c M (12*blueRuns n c) (blueExp n c) D H.pos (blue_cover H.pos c)
      (blue_ge _) uc

end Branching.Program.Dyadic

open Lean.Grind
namespace Branching.Program.Quartic.SparseTable.Menu
open TraceBias TraceBias.Cube Branching.Program.Finite Color Sample Three.Probe Branching.Program.Dyadic
open Branching.Program.Quartic.Probe
open scoped Classical

variable {K Q : Type} {P : Parts K} {n l k S B T d m : Nat}
variable [Lean.Grind.Field K] [IsCharP K 2]

theorem sharpened (hu : 3*n ≤ P.u.length) (hy : P.y.length = n) (hz : P.z.length = n)
    (period : ∀ x : K, x^(2^m) = x) (lo : n ≤ 2^m) (hi : 2^m ≤ 16*n)
    (hk : 96 ≤ k) (hr : k ≤ 2*l) (hd : 2^19*l*d ≤ 2^k)
    (hb : 0 < B) (cost : 2^(10*l)*(S+B) ≤ n)
    (D : Machine K Q) (qs : List Q) (hq : ∀ q, q ∈ qs) (size : qs.length ≤ 2^S)
    (ht : 2*T+3*k*n ≤ 6*l*n) :
    bias D P m T ≤ tiny (67*unitSize n l+B) + 3*tiny d := by
  have hn := Nat.le_trans (Nat.le_mul_of_pos_right _ (by omega : 0 < S+B)) cost
  have tm : T ≤ 3*l*n := by grind
  have H := make_window (by omega : 32 ≤ l) (by omega : 64 ≤ k) hr tm hn (show 2^26*l*0 ≤ 2^k by simp)
  obtain ⟨ns,np,nt,nc⟩ := schedule T _ (p2 (2*l))
  have F := sharper_feasible P hy hz hu H hd (show 2*ns.sum+3*k*n ≤ 6*l*n by rw [nt]; exact ht)
  have wd := field_width H.large hn lo hi
  have u := time_space D qs hq ns nc (tiny_nn _) F period wd.1 wd.2
  rw [np,nt] at u
  exact Rat.le_trans u.2 (Rat.add_le_add_right.mpr (record_cost hn tm cost size))

end Branching.Program.Quartic.SparseTable.Menu

namespace Branching.Program
open TraceBias TraceBias.Cube Family Branching.Program.Dyadic Readout Rename
open Quartic Quartic.SparseTable.Menu
open scoped Classical

variable {N S T k l B d : Nat} {Q : Type} [Fintype Q]
attribute [local instance] Canonical.irr Canonical.charTwo

theorem sharper_bias (hk : 96 ≤ k) (hr : k ≤ 2*l) (hd : 2^19*l*d ≤ 2^k)
    (hb : 0 < B) (cost : 2^(10*l)*(S+B) ≤ N/5)
    (D : Machine (Fin N) Q) (size : Fintype.card Q ≤ 2^S)
    (ht : 2*T+3*k*(N/5) ≤ 6*l*(N/5)) :
    stateBias D (Canonical.quartic N) T Finset.univ.toList ≤
      tiny (67*unitSize (N/5) l+B) + 3*tiny d := by
  have hn : 5 ≤ N := by
    have := Nat.lt_of_lt_of_le (Nat.mul_pos (p2 _) (by omega)) cost
    omega
  let : Finite (Canonical.K N) :=
    Finite.of_injective (Canonical.ordered N).equivFun (Canonical.ordered N).equivFun.injective
  let := Fintype.ofFinite (Canonical.K N)
  let C := Canonical.table N
  have per (x : Canonical.K N) : x^(2^degree N) = x := by
    rw [←Canonical.order_field N,Nat.card_eq_fintype_card]
    exact FiniteField.pow_card x
  have u : 3*(N/5) ≤ C.parts.u.length := by rw [C.row_count]; omega
  let qs := (Finset.univ : Finset Q).toList
  rw [Canonical.formula hn,optimal D _ T _ (by simp)]
  let A := setReport D (best D C.bit T)
  have a := sharpened u C.left_count C.right_count per
    (Nat.le_trans (Nat.div_le_self N 5) (needed N)) (room hn) hk hr hd hb cost
    (machine C.point A) qs (by simp [qs]) (by simpa [qs] using size) ht
  rw [bias_success,machine_success (f:=C.point) (fun h ↦ C.inj h) C.parts (List.finRange N) rfl] at a
  exact a

end Branching.Program

namespace Branching.Program
open Real TraceBias Family Readout Branching.Program.Dyadic
open scoped Classical

private theorem exp_dyadic {x : ℝ} {d : ℕ} (hx : 0 ≤ x) (hd : x ≤ d) :
    (tiny d : ℝ) ≤ exp (-(1/2-exp (-1))*x) := by
  have h := log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
  rw [log_inv] at h
  have ge : (1:ℝ)/2 ≤ log 2 := by linarith
  unfold tiny big
  push_cast
  rw [← exp_log (show (0:ℝ)<2 by norm_num),← exp_nat_mul,← exp_neg,exp_le_exp,exp_log (show (0:ℝ)<2 by norm_num)]
  linarith [mul_le_mul_of_nonneg_left ge (Nat.cast_nonneg d),mul_nonneg (exp_pos (-1)).le hx]

/-- Proposition 2, including the stated exponential constant and floor in b. -/
theorem no_table {N S T k l B : ℕ} {Q : Type} [Fintype Q]
    (hk : 96 ≤ k) (hr : k ≤ 2*l) (hd : 2^28*l ≤ 2^k) (hb : 0 < B)
    (cost : 2^(2*l)*(S+B) ≤ unitSize (N/5) l)
    (D : Machine (Fin N) Q) (size : Fintype.card Q ≤ 2^S)
    (ht : 2*T+3*k*(N/5) ≤ 6*l*(N/5)) :
    (stateBias D (Canonical.quartic N) T Finset.univ.toList : ℝ) ≤
      3*exp (-(1/2-exp (-1))*((2:ℝ)^(k-20)/l)) + ((2:ℝ)^(67*unitSize (N/5) l+B))⁻¹ := by
  have budget : 2^(10*l)*(S+B) ≤ N/5 := by
    have q := (Nat.le_div_iff_mul_le (p2 _)).mp cost
    rw [Nat.mul_comm _ (2^(8*l)),← Nat.mul_assoc,← Nat.pow_add,
        show 8*l+2*l=10*l by omega] at q
    exact q
  have hl : (0:ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  let x := (2:ℝ)^(k-20)/l
  let d := ⌈x⌉₊
  have xp : 0 ≤ x := by unfold x; positivity
  have m : (2:ℝ)^19 * l * d ≤ (2:ℝ)^k := by
    have p : (2:ℝ)^20*l ≤ (2:ℝ)^k := by
      exact_mod_cast (show 2^20*l ≤ 2^k by omega)
    have z : (2:ℝ)^20*l*x = (2:ℝ)^k := by
      unfold x
      rw [mul_assoc,mul_div_cancel₀ _ hl.ne',← pow_add,show 20+(k-20)=k by omega]
    have r := mul_le_mul_of_nonneg_left (show (d:ℝ) ≤ x+1 from (Nat.ceil_lt_add_one xp).le)
      (show 0 ≤ (2:ℝ)^19*l by positivity)
    linarith only [r,p,z]
  have v := sharper_bias hk hr (show 2^19*l*d ≤ 2^k by exact_mod_cast m) hb budget D size ht
  have w := (Rat.cast_le (K:=ℝ)).mpr v
  have r := exp_dyadic xp (show x ≤ d from Nat.le_ceil _)
  unfold tiny big at w r
  push_cast at w r
  unfold x at r
  linarith only [r,w]

end Branching.Program
