import SparseTableScreen

/-!
# Reserve seven extra powers of two for the sample tests
-/
open Lean.Grind
namespace Branching.Program.Quartic.SparseTable
open TraceBias TraceBias.Cube Finite Color Sample Three.Probe Branching.Program.Dyadic
open Branching.Program.Quartic.Probe
open scoped Classical

variable {K : Type} {P : Parts K} {l k n T M : Nat}

def indices (l k : Nat) (r : Counts) :=
  5*r.1 + 8*r.2.1 + 8*r.2.2 + 5*k ≤ 10*l+90

theorem legal {d : Counts} (hn : 0 < n)
    (ha : allowed T d) (time : 2*T + 3*k*n ≤ 6*l*n) :
    indices l k (rates n d) := by
  exact aggregate (a:=d.1) (b:=d.2.1) (z:=d.2.2) hn
    (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 ha) _) time)

def fits (L : Sizes P) (r : Counts) : Prop :=
  L.u = threshold P.u.length (r.1+7) ∧
  L.y = threshold P.y.length (r.2.1+7) ∧
  L.z = threshold P.z.length (r.2.2+7)

theorem discounted (P : Parts K) (hy : P.y.length = n) (hz : P.z.length = n)
    (hr : 3*n ≤ P.u.length) (H : Window n l k 4 M) (hk : 96 ≤ k)
    (time : 2*T + 3*k*n ≤ 6*l*n) (d : Counts) (ha : allowed T d) :
    ∃ L : Sizes P, fits L (rates n d) ∧
      L.loss (width n l) ≤ sq (sq (tiny (128*unitSize n l))) := by
  obtain ⟨a,b,c⟩ := d
  have d := legal H.pos ha time
  change 5*redExp n a + 8*blueExp n b + 8*blueExp n c + 5*k ≤ 10*l+90 at d
  have hs : 64 ≤ k-32 := by omega
  have H' : Window n l (k-32) 0 M :=
    ⟨H.large,hs,Nat.le_trans (Nat.sub_le ..) H.room,H.base,by simp,H.segments⟩
  have d' : 5*(redExp n a+7) + 8*(blueExp n b+7) + 8*(blueExp n c+7) +
      5*(k-32) ≤ 10*l+90 := by omega
  have au : redExp n a + 7 + (k-32) ≤ 2*l+18 := by omega
  have bu : blueExp n b + 7 + (k-32) ≤ 2*l+18 := by omega
  have cu : blueExp n c + 7 + (k-32) ≤ 2*l+18 := by omega
  have u := shift_small_n P.u.length (show n ≤ P.u.length by omega) au hs
  have v := shift_small_n n (Nat.le_refl _) bu hs
  have z := shift_small_n n (Nat.le_refl _) cu hs
  let L : Sizes P := {
    s := 5 * unitSize n l
    r := 8 * unitSize n l
    u := threshold P.u.length (redExp n a+7)
    y := threshold n (blueExp n b+7)
    z := threshold n (blueExp n c+7)
    su := by omega
    ry := by omega
    rz := by omega
    hu := thresh_n _ _
    hy := hy.symm ▸ thresh_n _ _
    hz := hz.symm ▸ thresh_n _ _ }
  have x := tight_size H.large n
  have cov : Bounds L (width n l) (128*unitSize n l) := {
    U := redExp n a+7 + 4
    Y := blueExp n b+7 + 4
    Z := blueExp n c+7 + 4
    A := 8*l-3
    B := 5*l-7
    us := by unfold L; dsimp only; omega
    ys := by unfold L; dsimp only; omega
    zs := by unfold L; dsimp only; omega
    ur := pay au H' _ (by omega)
    yr := by rw [hy]; exact pay bu H' _ (Nat.le_refl _)
    zr := by rw [hz]; exact pay cu H' _ (Nat.le_refl _)
    ra := Nat.le_trans (rare_size H.large _) (by omega)
    ty := by rw [hy]; exact x
    tz := by
      rw [hz]
      exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) x
    cover := margin _ _ _ H.large hs (Nat.lt_of_lt_of_le (p2 _) (unit_lower H.base)) d' }
  refine ⟨L,⟨rfl,?_,?_⟩,loss_bound cov⟩
  · rw [hy]; rfl
  · rw [hz]; rfl

end Branching.Program.Quartic.SparseTable
