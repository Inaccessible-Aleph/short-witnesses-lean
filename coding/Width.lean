import PrimeRoom
import ModeCount

/-! Arbitrarily large Sylvester orders with enough unused codewords.
    The parameter a bounds each of the three entropy losses. -/
noncomputable section
namespace Branching.Program.Paper.Encoded.Coding
open Finset Witness TraceBias Real Filter
open scoped Classical Topology

structure Window (δ a : ℝ) (n q t m k : ℕ) : Prop where
  prime : q.Prime
  big : 3 ≤ n
  pow : n = 2^((t+m)-1)
  hi : q < 2*n
  nq : n < q
  width : Nat.clog 2 q = t + m
  lo : 2^m ≤ q
  room : q + 2^m ≤ 2^(t+m)
  km : k ≤ m
  time : ((n*(t+k)+2*(t+m):ℕ):ℝ) ≤ δ*((n*(t+m):ℕ):ℝ)
  rate : Hbits δ * (t+m) ≤ logb 2 (m.choose k) + 4*a*(t+m)

theorem windows {δ a : ℝ} (dl : 0 < δ) (du : δ ≤ 1/2) (ap : 0 < a) (N : ℕ) :
    ∃ n q t m k : ℕ, N ≤ n ∧ Window δ a n q t m k := by
  obtain ⟨b,bl,bd,loss⟩ := interior dl du ap
  have bu := lt_of_lt_of_le bd du
  obtain ⟨c,cp,c₁,c₂⟩ := ((eventually_ge_atTop 1).and
    ((eventual_cost (c:=1) ap).and (eventual_cost (c:=4) (sub_pos.mpr bd)))).exists
  obtain ⟨m₀,scale⟩ := eventually_atTop.mp
    ((overhead ap).and (eventual_cost (c:=-logb 2 (b/(1-b))) ap))
  obtain ⟨r,rp,rs,rN,q,prime,hi,room⟩ :=
    ((eventually_ge_atTop 3).and ((eventually_ge_atTop m₀).and
      ((eventually_ge_atTop N).and (primes c)))).exists
  let m := c*r
  let w := Nat.clog 2 q
  let t := w-m
  let n := 2^(w-1)
  have mr : r ≤ m := Nat.le_mul_of_pos_left _ cp
  have mw : m < w := by
    by_contra! e
    have j := Nat.pow_le_pow_right (by decide : 0 < 2) e
    change q+2^m ≤ 2^w at room
    have := prime.pos
    omega
  have we : t+m = w := Nat.sub_add_cancel mw.le
  have tr : t ≤ r := by
    change w ≤ _ at hi
    rw [add_mul,one_mul] at hi
    unfold t m; omega
  have low : n < q := Nat.pow_pred_clog_lt_self (by decide) prime.one_lt
  have top : 2^w = 2*n := by
    unfold n
    rw [mul_comm,← pow_succ,Nat.sub_add_cancel (show 1 ≤ w by omega)]
  have wn : w ≤ n := by
    have z : w-1 < n := Nat.lt_two_pow_self
    omega
  have rn : r ≤ n := by omega
  have one : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have tm : (t:ℝ) ≤ r := by exact_mod_cast tr
  have rc : (r:ℝ) ≤ a*m := by
    have j := mul_le_mul_of_nonneg_right c₁ (Nat.cast_nonneg (α:=ℝ) r)
    unfold m
    push_cast
    linarith
  have em : 4*(r:ℝ) ≤ (δ-b)*m := by
    have j := mul_le_mul_of_nonneg_right c₂ (Nat.cast_nonneg (α:=ℝ) r)
    unfold m
    push_cast
    linarith
  obtain ⟨k,km,u,l⟩ := lower_mode bl bu m
  change q+2^m ≤ 2^w at room
  refine ⟨n,q,t,m,k,rN.trans rn,prime,rp.trans rn,by rw [we],?_,low,we.symm,?_,?_,km,?_,?_⟩
  · have h : 0 < 2^m := by positivity
    omega
  · have d : 2^m ≤ n := Nat.pow_le_pow_right (by decide) (by omega)
    exact d.trans low.le
  · rw [we]; exact room
  · have e : t+(k:ℝ)+2 ≤ δ*(t+m) := by
      linarith [mul_nonneg dl.le (Nat.cast_nonneg (α:=ℝ) t)]
    have f : (t:ℝ)+m ≤ n := by exact_mod_cast we.le.trans wn
    push_cast
    linarith [mul_le_mul_of_nonneg_right e (Nat.cast_nonneg (α:=ℝ) n)]
  · obtain ⟨h,g⟩ := scale m (rs.trans mr)
    have ht := mul_le_mul_of_nonneg_right (entropy_lt bl bu).le (Nat.cast_nonneg (α:=ℝ) t)
    have delta := mul_le_mul_of_nonneg_right loss.le (by positivity : 0 ≤ (t:ℝ)+m)
    linarith [mul_nonneg ap.le (Nat.cast_nonneg (α:=ℝ) t)]

end Branching.Program.Paper.Encoded.Coding
end
