import CombinedBounds

/-! Independent endpoint check for Proposition 9(i) at η = δ.
The last legal symbol needs at most d tests in d+1 bits at every odd prime. -/
noncomputable section
namespace Branching.Program.Paper.Encoded.HarmonicBound.Referee40
open Finset Witness TraceBias Real Filter Coding
open scoped Classical Topology
set_option maxHeartbeats 1000000

variable {n q d r : ℕ}

/-- Ignoring bit zero isolates q-1, as its only possible partner would be q. -/
theorem last_book [Fact q.Prime] (odd : 2 < q) (room : q ≤ 2^(d+1)) :
    ∃ b : Book (ZMod q) (Fin (d+1)) Unit d, b.enc = digits (d+1) := by
  let top : ZMod q := ↑(q-1)
  have th : top.val = q-1 := ZMod.val_natCast_of_lt (by omega)
  let idx (j : Fin d) : Fin (d+1) := ⟨j.val+1,by omega⟩
  let S := univ.image idx
  let g : Unit ↪ ZMod q := ⟨fun _ ↦ top, fun x y _ ↦ Subsingleton.elim x y⟩
  refine ⟨⟨digits _,binary_injective room,g,fun _ ↦ S,?_,?_⟩,rfl⟩
  · intro _
    exact card_image_le.trans (by simp)
  · intro u x fit
    change ∀ j ∈ S, x.val.testBit j.val = top.val.testBit j.val at fit
    have vl := ZMod.val_lt x
    have odd' := (Fact.out : q.Prime).eq_two_or_odd.resolve_left (by omega)
    have eq : x.val / 2 = top.val / 2 := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_div_two,Nat.testBit_div_two]
      by_cases small : i < d
      · exact fit (idx ⟨i,small⟩) (mem_image_of_mem _ (mem_univ _))
      · have up := room.trans (Nat.pow_le_pow_right (by decide) (show d+1 ≤ i+1 by omega))
        rw [Nat.testBit_lt_two_pow (vl.trans_le up),
          Nat.testBit_lt_two_pow (show top.val < 2^(i+1) by omega)]
    apply ZMod.val_injective
    change x.val = top.val
    omega

/-- Finite cutoff for the error cylinder. -/
theorem last_finite [Fact q.Prime] (big : 3 ≤ n) (lo : n < q)
    (room : q ≤ 2^(d+1)) (er : r ≤ n-2) :
    onCode (sylvester q n) (digits (d+1)) (r*d) (q^(n-r-2)) (q^(n-r)) := by
  obtain ⟨b,h⟩ := last_book (by omega) room
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have e : i ≠ j := by simp [i,j]
  have v := leak_on (sylvester q n) b () i j e (by simp [sylvester])
    (sylvester_mix (by omega) i j e) (r:=r) (by simpa using er)
  simpa only [h,Fintype.card_fin,ZMod.card] using v

theorem sq_le (hd : 4 ≤ d) : d*d ≤ 2^d := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ i hi ih =>
    rw [pow_succ]
    nlinarith

/-- The boundary in (i) is included for every admissible prime. The rounding
and normalization use the paper's leak_rate and error_rate. -/
theorem error_equal (δ ε : ℝ) (hp : 0 < δ) (small : δ < 1) (ep : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ q : ℕ, ∀ [Fact q.Prime], 2^d < q → q ≤ 2*2^d →
      BinaryAchieved q (2^d) δ δ (δ+ε) False := by
  let a := ε/5
  have ap : 0 < a := by unfold a; positivity
  obtain ⟨u,scale⟩ := eventually_atTop.mp ((eventual_cost (c:=3) ap).and
    ((eventual_cost (c:=3) (sub_pos.mpr small)).and (eventual_cost (c:=1) hp)))
  filter_upwards [eventually_ge_atTop (u+4)] with d hd
  intro q inst lo hi
  let n := 2^d
  let w := d+1
  have dn : d < n := Nat.lt_two_pow_self
  have big : 3 ≤ n := by omega
  have width := word_width (show n = 2^d from rfl) lo hi
  have room : q ≤ 2^(d+1) := by rw [← width]; exact Nat.le_pow_clog (by decide) q
  obtain ⟨s,c,_⟩ := scale n (by omega)
  let r := ⌈δ*n⌉₊
  have v : (r:ℝ) < δ*n+1 := Nat.ceil_lt_add_one (by positivity)
  have er : r ≤ n-2 := by
    have l : (r:ℝ)+2 ≤ n := by linarith
    have j : r+2 ≤ n := by exact_mod_cast l
    omega
  have h := last_finite big lo room er
  refine realize_digits big lo width h (pow_pos (Fact.out : q.Prime).pos _) ?_
    (fun e ↦ e.elim) (error_rate room big er (Nat.le_ceil _)) ?_
  · have hsq : (d:ℝ)*d ≤ n := by exact_mod_cast sq_le (by omega : 4 ≤ d)
    have budget : (d:ℝ) ≤ δ*n := by
      linarith [mul_le_mul_of_nonneg_left hsq hp.le,
        mul_le_mul_of_nonneg_right (scale d (by omega)).2.2 (Nat.cast_nonneg (α:=ℝ) d)]
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    change (r:ℝ) * d ≤ δ * ((n:ℝ) * (d+1))
    linarith [mul_le_mul_of_nonneg_right v.le (Nat.cast_nonneg (α:=ℝ) d)]
  · rw [show ε=5*a by unfold a; ring]
    exact leak_rate (w:=w) big (by rfl : n = 2^(w-1)) lo (by unfold w; omega) s
      (scale w (by unfold w; omega)).1 er v

#check error_equal
#print axioms last_book
#print axioms last_finite
#print axioms error_equal
end Branching.Program.Paper.Encoded.HarmonicBound.Referee40
end
