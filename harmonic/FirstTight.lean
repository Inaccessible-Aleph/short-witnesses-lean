import FirstRoom

noncomputable section
namespace Branching.Program.Paper.Encoded.HarmonicBound
open Finset Witness TraceBias Real Filter Coding
open scoped Classical Topology

variable {δ a : ℝ}

/-- A positive entropy margin allows the prefix length to be a small
fraction of the word length. This holds at every large dyadic order. -/
theorem first_windows (dl : 0 < δ) (du : δ ≤ 1/2) (ap : 0 < a) :
    ∀ᶠ d : ℕ in atTop, ∃ t m k : ℕ, Window δ a (2^d) (first (2^d)) t m k ∧ t+m=d+1 := by
  obtain ⟨b,bl,bd,loss⟩ := interior dl du ap
  have bu := lt_of_lt_of_le bd du
  obtain ⟨c,cp,c₁,c₂⟩ := ((eventually_ge_atTop 1).and
    ((eventual_cost (c:=1) ap).and (eventual_cost (c:=4) (sub_pos.mpr bd)))).exists
  obtain ⟨m₀,scale⟩ := eventually_atTop.mp
    ((Coding.overhead ap).and (eventual_cost (c:=-logb 2 (b/(1-b))) ap))
  filter_upwards [eventually_ge_atTop ((c+1)*(96*(c+1)+4+m₀))] with d hd
  let n := 2^d
  let q := first n
  let w := d+1
  let t := w/(c+1)
  let m := w-t
  have tb : 96*(c+1)+4+m₀ ≤ t :=
    (Nat.le_div_iff_mul_le (by omega : 0 < c+1)).mpr (by rw [mul_comm]; unfold w; omega)
  have ct : c*t ≤ m := by
    have h : t*(c+1) ≤ w := Nat.div_mul_le_self ..
    rw [mul_add,mul_one,mul_comm t] at h
    unfold m; omega
  have tm : t ≤ m := (Nat.le_mul_of_pos_left t cp).trans ct
  have we : t+m=w := by unfold m at *; omega
  have top : 2^w = 2*n := by unfold w n; rw [pow_succ,mul_comm]
  have wd : w ≤ n := Nat.lt_two_pow_self
  have big : 4 ≤ n := by omega
  have ec : 12*w ≤ 2^t := by
    apply le_trans _ (exp_cost c (by omega : 96*(c+1)+4 ≤ t))
    apply Nat.mul_le_mul_left
    rw [mul_add,mul_one,mul_comm (c+1)]
    exact (Nat.lt_div_mul_add (a:=w) (by omega : 0<c+1)).le
  have room : q+2^m ≤ 2*n := gap big top we tm ec
  have prime : q.Prime := (first_spec n).2
  have low : n < q := by
    apply lt_of_le_of_ne (first_spec n).1
    intro e
    have eq : d=1 := Nat.Prime.eq_one_of_pow (show n.Prime from e.symm ▸ prime)
    have : w=2 := by unfold w; omega
    omega
  have width' : Nat.clog 2 q = w := by
    apply le_antisymm (Nat.clog_le_of_le_pow (((Nat.le_add_right _ _).trans room).trans top.ge))
    by_contra! h
    have x : q ≤ 2^d := (Nat.le_pow_clog (by decide : 1<2) q).trans
      (Nat.pow_le_pow_right (by decide) (by unfold w at h; omega))
    exact low.not_ge x
  have one : (1:ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
  have cr : (c:ℝ)*t ≤ m := by exact_mod_cast ct
  have rc : (t:ℝ) ≤ a*m := by
    nlinarith [mul_le_mul_of_nonneg_right c₁ (Nat.cast_nonneg (α:=ℝ) t),
      mul_le_mul_of_nonneg_left cr ap.le]
  have em : 4*(t:ℝ) ≤ (δ-b)*m := by
    nlinarith [mul_le_mul_of_nonneg_right c₂ (Nat.cast_nonneg (α:=ℝ) t),
      mul_le_mul_of_nonneg_left cr (sub_nonneg.mpr bd.le)]
  obtain ⟨k,km,u,l⟩ := lower_mode bl bu m
  change ∃ t m k, Window δ a n q t m k ∧ t+m=w
  refine ⟨t,m,k,⟨prime,by omega,by rw [we]; rfl,?_,low,width'.trans we.symm,?_,?_,km,?_,?_⟩,we⟩
  · have h : 0 < 2^m := by positivity
    omega
  · exact (Nat.pow_le_pow_right (by decide : 0<2) (show m ≤ d by unfold w at we; omega)).trans low.le
  · rw [we,top]; exact room
  · have e : t+(k:ℝ)+2 ≤ δ*(t+m) := by
      linarith [mul_nonneg dl.le (Nat.cast_nonneg (α:=ℝ) t)]
    have f : (t:ℝ)+m ≤ n := by exact_mod_cast we.le.trans wd
    push_cast
    linarith [mul_le_mul_of_nonneg_right e (Nat.cast_nonneg (α:=ℝ) n)]
  · obtain ⟨h,g⟩ := scale m (by omega)
    have ht := mul_le_mul_of_nonneg_right (entropy_lt bl bu).le (Nat.cast_nonneg (α:=ℝ) t)
    have delta := mul_le_mul_of_nonneg_right loss.le (by positivity : 0 ≤ (t:ℝ)+m)
    linarith [mul_nonneg ap.le (Nat.cast_nonneg (α:=ℝ) t)]

theorem first_tight (δ η ε : ℝ) (dl : 0 < δ) (du : δ ≤ 1/2) (hp : 0 < η) (ep : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, let n := 2^d; let q := first n
      ∃ _prime : Fact q.Prime, 3 ≤ n ∧ n < q ∧ q < 2*n ∧
        (∀ p : ℕ, n ≤ p → p.Prime → q ≤ p) ∧
        Achieved q n δ η (1-Hbits δ+ε) True ∧
        Achieved q n δ η (min (1-Hbits δ) η + ε) (1-Hbits δ ≤ η) := by
  let a := ε/5
  have ap : 0 < a := by unfold a; positivity
  obtain ⟨u,scale⟩ := eventually_atTop.mp (eventual_cost (c:=3) ap)
  obtain ⟨v,limit⟩ : ∃ v : ℕ, ∀ j ≥ v, η < 1-Hbits δ → 3 ≤ (1-η)*(j:ℝ) := by
    by_cases hy : η < 1-Hbits δ
    · have e : 0 < 1-η := by linarith [Hnonneg dl du]
      obtain ⟨v,h⟩ := eventually_atTop.mp (eventual_cost (c:=3) e)
      exact ⟨v,fun j hj _ ↦ h j hj⟩
    · exact ⟨0,fun _ _ y ↦ (hy y).elim⟩
  filter_upwards [first_windows dl du ap,eventually_ge_atTop (u+v)] with d z hd
  obtain ⟨t,m,k,h,we⟩ := z
  let n := 2^d
  let q := first n
  have dn : d < n := Nat.lt_two_pow_self
  let : Fact q.Prime := ⟨h.prime⟩
  have un : u ≤ n := by omega
  have sw : u ≤ t+m := by omega
  have sn := scale n un
  have ex := exact_window (η:=η) h (by linarith)
  rw [show 5*a = ε by unfold a; ring] at ex
  refine ⟨inferInstanceAs (Fact q.Prime),h.big,h.nq,h.hi,fun _ e f ↦ first_le e f,ex,?_⟩
  by_cases z : 1-Hbits δ ≤ η
  · rw [min_eq_left z, show (1-Hbits δ ≤ η) = True from eq_true z]
    exact ex
  · have w := scale _ sw
    push_cast at w
    have ex' := error_window h sn w hp (limit n (by omega) (lt_of_not_ge z))
    rw [min_eq_right (lt_of_not_ge z).le,show (1-Hbits δ ≤ η) = False from eq_false z]
    rw [show 5*a = ε by unfold a; ring] at ex'
    exact ex'

end Branching.Program.Paper.Encoded.HarmonicBound
end
