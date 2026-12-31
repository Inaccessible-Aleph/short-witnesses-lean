import WeightedPairs

/-! The two threshold bounds share a deadline. The weight of a pair
is computed at its source before transposing the incidence sum. -/
noncomputable section
namespace Branching.Program.Encoded.Sylvester
open Finset Coding TraceBias Witness Reconstruction HarmonicBound HarmonicBound.Separation Real
open scoped Classical
namespace Weighted
variable {n q : ℕ} [Fact q.Prime]
set_option maxHeartbeats 2000000

/-- The constant for the prescribed dyadic matrix. -/
def errorCoefficient (n : ℕ) : ℝ := 7/4 + 2 / (3 * √(n:ℝ))

variable {J V : Type} [Fintype J]

/-- The error budget is shared by all inputs, for the original graph
and its original test deadline. No assumption on code injectivity is needed. -/
theorem largeProducts (d : ℕ) (hn : n = 2^d) (start : 2 ≤ n) (prime : n < q)
    (owner : J → Fin n) (code : J → ZMod q → Bool) (G : Graph J V) (T : ℕ) :
    ((correct (sylvester q n) owner code G T).card:ℝ) ≤
      (small (sylvester q n) owner code G T (cutoff n q)).card +
      errorCoefficient n * (errors (sylvester q n) owner code G T).card := by
  have p : 2 < q := by omega
  have hn' : 0 < n := by rw [hn]; positivity
  let : Nonempty (Fin n) := ⟨⟨0,hn'⟩⟩
  let A := sylvester q n
  let E := errors A owner code G T
  let P := correct A owner code G T
  let L := small A owner code G T (cutoff n q)
  let : DecidableEq (ZMod q) := fun a b ↦ Classical.propDecidable (a = b)
  let H := P \ L
  have parts : H.card + L.card = P.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have s : ∑ x ∈ H, singles A E x ≤ (n:ℝ) * E.card := by
    unfold singles
    rw [sum_comm]
    simpa using sum_le_sum (s:=univ) (fun i _ ↦ mass_sum A E H {i})
  let D := H.filter (manyFlat A)
  have pair :
      5/8*(∑ x ∈ H, pairs A E x) + 3/8*(∑ x ∈ D, pairs A E x) ≤
        (5/16*(n:ℝ)^2+n*√(n:ℝ)/2)*E.card := by
    have g : ∀ x ∈ H, quad A x = 0 := fun _ hx ↦ (right.mp (mem_sdiff.mp hx).1).1
    have h := sum_le_sum (s:=E) fun y hy ↦ weightedAt d hn start prime H g y (wrong.mp hy).1
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_const,nsmul_eq_mul,mul_comm (E.card:ℝ)] at h
    rw [pairSum,pairSum]
    exact h
  have pay (x) (hx : x ∈ H) :
      3/4 * (n:ℝ)^2 ≤ (n:ℝ) * singles A E x +
        (5/8*pairs A E x + (if manyFlat A x then 3/8*pairs A E x else 0)) := by
    split
    · have joint := joint_charge A owner code G T (by simp [A,sylvester]) (sylvester_mix p)
        (u:=1/2) (by norm_num) (x:=x)
      rw [ZMod.card, Fintype.card_fin] at joint
      have bound := joint hx
      change (2*(1/2)-(1/2)^2)*(n:ℝ)^2 ≤ 2*(1/2)*(n:ℝ)*singles A E x + pairs A E x at bound
      linarith only [bound]
    · rename_i few
      rw [add_zero]
      have f := flatCharge A owner code G T (by simp [A,sylvester]) (sylvester_mix p) few
      rw [Fintype.card_fin,ZMod.card] at f
      exact f hx
  have fees := sum_le_sum pay
  rw [sum_const, nsmul_eq_mul,sum_add_distrib,sum_add_distrib, ← sum_filter,
    ← mul_sum, ← mul_sum, ← mul_sum] at fees
  have total := fees.trans (add_le_add (mul_le_mul_of_nonneg_left s (Nat.cast_nonneg _)) pair)
  change (P.card:ℝ) ≤ L.card + errorCoefficient n * E.card
  rw [← parts, Nat.cast_add, add_comm]
  apply add_le_add_right
  apply le_of_mul_le_mul_right _ (show 0 < 3/4 * (n:ℝ)^2 by positivity)
  apply total.trans
  apply le_of_eq
  have hp : 0 < (n:ℝ) := by positivity
  have hs := Real.sq_sqrt hp.le
  have pos := Real.sqrt_pos.mpr hp
  unfold errorCoefficient
  field_simp
  ring_nf
  simp only [hs]

open Coverage

set_option maxHeartbeats 1600000

theorem arbitraryCode (d : ℕ) (hn : n = 2^d) (owner : J → Fin n) (code : J → ZMod q → Bool)
    (G : Graph J V) (T : ℕ) (h : 2 ≤ n) (p : n < q) :
    let enc := fun x : Vec n q ↦ fun j ↦ code j (x (owner j))
    (win G T enc:ℝ) ≤ min
      ((q:ℝ)*monomials (Fintype.card J) T + factor n q * (err G T enc:ℝ))
      ((q:ℝ)*2^n*monomials (Fintype.card J) T + errorCoefficient n*(err G T enc:ℝ)) := by
  apply le_min
  · exact (local_sharp owner code G T h p).trans (min_le_left ..)
  · have r := largeProducts d hn h p owner code G T
    rw [eWin,eErr] at r
    apply r.trans
    apply add_le_add_left
    have a := small_count (sylvester q n) owner code G T (cutoff n q)
    unfold cutoff at a
    exact_mod_cast a

/-- The two threshold charges for the actual quadratic, with arbitrary bit owners. -/
theorem subcubeBound (d : ℕ) (hn : n = 2^d)
    (owner : J → Fin n) (code : J → ZMod q → Bool)
    (G : Graph J V) (T : ℕ) (h : 2 ≤ n) (p : n < q) :
    let enc := fun x : Vec n q ↦ fun j ↦ code j (x (owner j))
    let R := Subcubes.bound (Fintype.card J) T
    (win G T enc:ℝ) ≤ min ((q:ℝ)*R + factor n q * (err G T enc:ℝ))
      ((q:ℝ)*2^n*R + errorCoefficient n*(err G T enc:ℝ)) := by
  let : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have c := Subcubes.meshulam (sylvester q n) owner code G T
    (by simp [sylvester]) (sylvester_mix (by omega))
  rw [ZMod.card,Fintype.card_fin,eWin,eErr] at c
  apply le_min (c.trans (min_le_left ..))
  have r := largeProducts d hn h p owner code G T
  rw [eWin,eErr] at r
  apply r.trans
  apply add_le_add_left
  have b := Subcubes.product_bound (sylvester q n) owner code G T (cutoff n q)
  unfold cutoff at b
  push_cast at b
  exact b

variable {w : ℕ}

theorem ordinaryDigits (d : ℕ) (hn : n = 2^d) (G : Graph (Fin n × Fin w) V) (T : ℕ) (h : 2 ≤ n) (p : n < q)
    (width : w = Nat.clog 2 q) :
    (win G T (std (q:=q)):ℝ) ≤ min
      ((q:ℝ)*2^T * min ((harmonicSum q)^(n-1)) (2^n) + factor n q*(err G T (std (q:=q)):ℝ))
      ((q:ℝ)*2^(T+2*n) + errorCoefficient n*(err G T (std (q:=q)):ℝ)) := by
  apply le_min
  · exact (standard_sharp G T h p width).trans (min_le_left ..)
  · have qpos := (Fact.out : q.Prime).pos
    have room : q ≤ 2^w := by rw [width]; exact Nat.le_pow_clog (by decide) _
    have r := largeProducts d hn h p Prod.fst binary G T
    rw [eWin,eErr] at r
    apply r.trans
    apply add_le_add_left
    apply (small_binary (sylvester q n) G T room (cutoff n q) (by unfold cutoff; positivity)).trans
    unfold cutoff
    push_cast
    rw [mul_assoc,← pow_add,show n+(T+n)=T+2*n by omega]

theorem digitMoment (d : ℕ) (hn : n = 2^d) (start : 2 ≤ n) (prime : n < q)
    (G : Graph (Fin n × Fin w) V) (T : ℕ) (room : q ≤ 2^w)
    {b : ℕ → ℕ} {s : ℝ} {c : ℕ} (hs : 0 ≤ s) (fit : FitsBits q b)
    (cap : moment w q b s ≤ (2:ℝ)^(w+c)) :
    ((correct (sylvester q n) Prod.fst binary G T).card:ℝ) ≤
      (2:ℝ)^(((n*w:ℕ):ℝ) - s*(((n*w:ℕ):ℝ)-T) + (s*(w+n:ℝ)+c*n)) +
      errorCoefficient n*(errors (sylvester q n) Prod.fst binary G T).card := by
  have r := largeProducts d hn start prime Prod.fst binary G T
  apply r.trans
  apply add_le_add_left
  apply moment_count _ hs cap
  apply budget fit
  rw [rpow_add (by norm_num : (0:ℝ)<2),rpow_natCast,rpow_natCast]
  unfold cutoff
  exact_mod_cast Nat.mul_le_mul_right (2^n) room

end Weighted
end Branching.Program.Encoded.Sylvester
end
