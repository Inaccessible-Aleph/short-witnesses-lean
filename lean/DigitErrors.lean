import DigitGraphs

noncomputable section
namespace Branching.Program.Paper.Encoded.HarmonicBound
open Finset Witness TraceBias Real Filter Coding
open scoped Classical Topology

variable {n q w r : ℕ} {a η : ℝ}

theorem leak_rate [Fact q.Prime] (big : 3 ≤ n) (p : n=2^(w-1)) (lo' : n < q) (hw : 1 ≤ w)
    (scale : 3 ≤ a*n) (s : (3:ℝ) ≤ a*(w:ℝ)) (er : r ≤ n-2) (u : (r:ℝ) < η*n+1) :
    (1-(η+5*a))*((n*w:ℕ):ℝ) ≤ logb 2 ((q^(n-r-2):ℕ):ℝ) := by
  have lo : (w:ℝ)-1 ≤ logb 2 q := by
    apply (le_logb_iff_rpow_le (by norm_num) (Nat.cast_pos.mpr (Fact.out : q.Prime).pos)).mpr
    have v := hw
    rw [← Nat.cast_one (R:=ℝ),← Nat.cast_sub v,rpow_natCast]
    exact_mod_cast p.symm.le.trans lo'.le
  have g := big
  rw [Nat.cast_pow,logb_pow,Nat.cast_sub (by omega : 2 ≤ n-r),Nat.cast_sub (by omega : r ≤ n)]
  push_cast
  have hr : (r:ℝ)+2 ≤ n := by exact_mod_cast (show r+2 ≤ n by omega)
  have sz : 0 ≤ (n:ℝ)-r-2 := by linarith
  linarith [mul_le_mul_of_nonneg_left lo sz, Nat.cast_nonneg (α:=ℝ) r,
    mul_le_mul_of_nonneg_right u.le (by positivity : 0 ≤ (w:ℝ)),
    mul_le_mul_of_nonneg_right scale (by positivity : 0 ≤ (w:ℝ)),
    mul_le_mul_of_nonneg_right s (Nat.cast_nonneg (α:=ℝ) n)]

theorem error_rate (room : q ≤ 2^w) (big : 3 ≤ n)
    (er : r ≤ n-2) (u : η*n ≤ r) :
    ((q^(n-r):ℕ):ℝ) ≤ (2:ℝ)^((1-η)*((n*w:ℕ):ℝ)) := by
  have e := Nat.pow_le_pow_left room (n-r)
  rw [← pow_mul] at e
  have up : ((q^(n-r):ℕ):ℝ) ≤ (2:ℝ)^(w*(n-r)) := by exact_mod_cast e
  apply up.trans
  rw [← rpow_natCast]
  apply rpow_le_rpow_of_exponent_le (by norm_num)
  have g := big
  rw [Nat.cast_mul,Nat.cast_sub (by omega : r ≤ n)]
  push_cast
  linarith [mul_le_mul_of_nonneg_right u (by positivity : 0 ≤ (w:ℝ))]

theorem error_digits (δ η ε : ℝ) (hp : 0 < η) (small : η < 1) (gap : η < δ) (ep : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ q : ℕ, ∀ [Fact q.Prime], 2^d < q → q ≤ 2*2^d →
      BinaryAchieved q (2^d) δ η (η+ε) False := by
  let a := ε/5
  have ap : 0 < a := by unfold a; positivity
  obtain ⟨u,scale⟩ := eventually_atTop.mp ((eventual_cost (c:=3) ap).and
    ((eventual_cost (c:=3) (sub_pos.mpr small)).and (eventual_cost (c:=1) (sub_pos.mpr gap))))
  filter_upwards [eventually_ge_atTop (u+3)] with d hd
  intro q inst lo hi
  let n := 2^d
  let w := d+1
  have dn : d < n := Nat.lt_two_pow_self
  have big : 3 ≤ n := by omega
  have width := word_width (show n = 2^d from rfl) lo hi
  have room : q ≤ 2^w := by unfold w; rw [← width]; exact Nat.le_pow_clog (by decide) q
  obtain ⟨s,c,budget⟩ := scale n (by omega)
  let r := ⌈η*n⌉₊
  have v : (r:ℝ) < η*n+1 := Nat.ceil_lt_add_one (by positivity)
  have er : r ≤ n-2 := by
    have l : (r:ℝ)+2 ≤ n := by linarith
    have j : r+2 ≤ n := by exact_mod_cast l
    omega
  have h := error_finite big lo room er
  refine realize_digits big lo width h (pow_pos (Fact.out : q.Prime).pos _) ?_
    (fun e ↦ e.elim) (error_rate room big er (Nat.le_ceil _)) ?_
  · change ((r*w:ℕ):ℝ) ≤ δ*((n*w:ℕ):ℝ)
    rw [Nat.cast_mul,Nat.cast_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (show (r:ℝ) ≤ δ*n by linarith) (Nat.cast_nonneg w)
  · rw [show ε=5*a by unfold a; ring]
    exact leak_rate (w:=w) big (by rfl : n = 2^(w-1)) lo (by unfold w; omega) s
      (scale w (by unfold w; omega)).1 er v

end Branching.Program.Paper.Encoded.HarmonicBound
end
