import QuadraticBounds
import Meshulam
import SylvesterOrthogonality

/-! An error and two coordinates determine the original zero. The two
single restorations and the joint restoration impose a signed equation. -/
noncomputable section
namespace Branching.Program.Encoded.Sylvester
open Finset Coding TraceBias Witness Reconstruction HarmonicBound HarmonicBound.Separation Real
open scoped Classical

variable {n q : ℕ} [Fact q.Prime]

/-- Both single restorations are taken from the same error vector. -/
theorem restoration {y : Fin n → ZMod q} (bad : quad (sylvester q n) y ≠ 0)
    (i j : Fin n) (ne : i ≠ j) (s : Finset (Fin n))
    (hs : ∀ k, k ∈ s ↔ k = i ∨ k = j)
    (good : quad (sylvester q n) (HarmonicBound.restore (sylvester q n) y s) = 0) :
    let g := HarmonicBound.slope (sylvester q n) y
    g i ≠ 0 ∧ g i = (-1 : ZMod q) ^ (Nat.digits 2 (i.val &&& j.val)).sum *
      (2 * quad (sylvester q n) y / g j) := by
  let A := sylvester q n
  let g := HarmonicBound.slope A y
  let w := quad A y
  let r := (-1 : ZMod q) ^ (Nat.digits 2 (i.val &&& j.val)).sum
  change quad A (HarmonicBound.restore A y s) = 0 at good
  unfold HarmonicBound.restore at good
  split at good
  case isFalse => exact (bad good).elim
  rename_i axes
  have gi : g i ≠ 0 := axes i (by simp [hs])
  have gj : g j ≠ 0 := axes j (by simp [hs])
  let u := -w / g i
  let v := -w / g j
  have recovered : recover A y s = y + spike i u + spike j v := by
    funext k
    by_cases a : k = i
    · subst k
      simp [recover, hs, spike, ne, u, g, HarmonicBound.slope, w]
    by_cases b : k = j
    · subst k
      simp [recover, hs, spike, ne.symm, v, g, HarmonicBound.slope, w]
    simp [recover, hs, spike, a, b]
  have ui : u * g i = -w := div_mul_cancel₀ _ gi
  have vj : v * g j = -w := div_mul_cancel₀ _ gj
  have first : quad A (y + spike i u) = 0 := by
    rw [affine A y i (by simp [A,sylvester])]
    change w + u * g i = 0
    rw [ui, add_neg_cancel]
  have second : quad A (y + spike j v) = 0 := by
    rw [affine A y j (by simp [A,sylvester])]
    change w + v * g j = 0
    rw [vj, add_neg_cancel]
  have wij : w = u * v * (r + r) := by
    have h := difference A y i j u v
    rw [← recovered, good, first, second, sub_zero, sub_zero, zero_add] at h
    simpa [A, sylvester, ne, ne.symm, Nat.and_comm j.val i.val, w, r] using h
  refine ⟨gi, ?_⟩
  change g i = r * (2 * w / g j)
  rw [← mul_div_assoc, eq_div_iff gj]
  apply mul_left_cancel₀ (show w ≠ 0 from bad)
  calc
    w * (g i * g j) = (u * g i) * (v * g j) * (r + r) := by rw [wij]; ring
    _ = w * (r * (2 * w)) := by rw [ui, vj]; ring

section
variable {I K : Type} [Fintype I] [Field K] (A : I → I → K)

def chargesAt (P : Finset (I → K)) (y : I → K) : ℝ :=
  ∑ i, ∑ j ∈ univ.erase i, if HarmonicBound.restore A y {i,j} ∈ P then 1 else 0

theorem pairSum (E P : Finset (I → K)) :
    ∑ x ∈ P, pairs A E x = ∑ y ∈ E, chargesAt A P y := by
  let cost (i j : I) (y : I → K) : ℝ :=
    if HarmonicBound.restore A y {i,j} ∈ P then 1 else 0
  have atPair (i j : I) :
      (∑ x ∈ P, mass A E {i,j} x) = ∑ y ∈ E, cost i j y := by
    unfold mass cost
    rw [← Nat.cast_sum, sum_card_fiberwise_eq_card_filter, sum_boole]
  have rows (i : I) :
      (∑ x ∈ P, ∑ j ∈ univ.erase i, mass A E {i,j} x) =
        ∑ y ∈ E, ∑ j ∈ univ.erase i, cost i j y := by
    rw [sum_comm]
    simp_rw [atPair]
    rw [sum_comm]
  unfold pairs
  rw [sum_comm]
  simp_rw [rows]
  rw [sum_comm]
  rfl

end

/-- Sum only over zeros. Restoring a pair outside the zero set pays
nothing, even if the decoder is called on all ordered pairs. -/
theorem pairBound (d : ℕ) (hn : n = 2^d) (p : 2 < q)
    (E P : Finset (Fin n → ZMod q))
    (bad : ∀ y ∈ E, quad (sylvester q n) y ≠ 0)
    (good : ∀ x ∈ P, quad (sylvester q n) x = 0) :
    ∑ x ∈ P, pairs (sylvester q n) E x ≤
      (((n:ℝ)^2 + n * √(n:ℝ)) / 2) * E.card := by
  let A := sylvester q n
  have two : (2:ZMod q) ≠ 0 := by
    intro h
    have m := (CharP.cast_eq_zero_iff (ZMod q) q 2).mp (by simpa using h)
    exact (not_le_of_gt p) (Nat.le_of_dvd (by decide) m)
  have per (y) (hy : y ∈ E) :
      chargesAt A P y ≤ ((n:ℝ)^2 + n * √(n:ℝ)) / 2 := by
    unfold chargesAt
    apply le_trans _ (matchingBound d hn two (HarmonicBound.slope A y)
      (fun j ↦ 2 * quad A y / HarmonicBound.slope A y j))
    refine sum_le_sum fun i _ ↦ ?_
    let : DecidableEq (Fin n) := fun a b ↦ Classical.propDecidable (a = b)
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (erase_subset i univ)
      (fun _ _ _ ↦ by split <;> norm_num))
    apply sum_le_sum
    intro j hj
    split
    · rename_i h
      have hit := restoration (bad y hy) i j (mem_erase.mp hj).1.symm {i,j}
        (by intro k; simp) (good _ h)
      dsimp only at hit
      split
      · exact le_rfl
      · contradiction
    · split <;> norm_num
  rw [pairSum]
  simpa [mul_comm] using sum_le_sum per

/-- The constant for the prescribed dyadic matrix. -/
def errorCoefficient (n : ℕ) : ℝ := 2 + 2 / (3 * √(n:ℝ))

variable {J V : Type} [Fintype J]

/-- The error budget is shared by all inputs, for the original graph
and its original test deadline. No assumption on code injectivity is needed. -/
theorem largeProducts (d : ℕ) (hn : n = 2^d) (p : 2 < q)
    (owner : J → Fin n) (code : J → ZMod q → Bool) (G : Graph J V) (T : ℕ) :
    ((correct (sylvester q n) owner code G T).card:ℝ) ≤
      (small (sylvester q n) owner code G T (cutoff n q)).card +
      errorCoefficient n * (errors (sylvester q n) owner code G T).card := by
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
  have pair := pairBound d hn p E H (fun _ hy ↦ (wrong.mp hy).1)
    (fun _ hx ↦ (right.mp (mem_sdiff.mp hx).1).1)
  have pay (x) (hx : x ∈ H) :
      3/4 * (n:ℝ)^2 ≤ (n:ℝ) * singles A E x + pairs A E x := by
    have joint := joint_charge A owner code G T (by simp [A,sylvester]) (sylvester_mix p)
      (u:=1/2) (by norm_num) (x:=x)
    rw [ZMod.card, Fintype.card_fin] at joint
    have bound := joint hx
    change (2*(1/2)-(1/2)^2)*(n:ℝ)^2 ≤ 2*(1/2)*(n:ℝ)*singles A E x + pairs A E x at bound
    norm_num at bound
    linarith only [bound]
  have fees := sum_le_sum pay
  rw [sum_const, nsmul_eq_mul, sum_add_distrib, ← mul_sum] at fees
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
  · have r := largeProducts d hn (by omega : 2 < q) owner code G T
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
  have r := largeProducts d hn (by omega : 2 < q) owner code G T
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
    have r := largeProducts d hn (by omega : 2 < q) Prod.fst binary G T
    rw [eWin,eErr] at r
    apply r.trans
    apply add_le_add_left
    apply (small_binary (sylvester q n) G T room (cutoff n q) (by unfold cutoff; positivity)).trans
    unfold cutoff
    push_cast
    rw [mul_assoc,← pow_add,show n+(T+n)=T+2*n by omega]

theorem digitMoment (d : ℕ) (hn : n = 2^d) (p : 2 < q)
    (G : Graph (Fin n × Fin w) V) (T : ℕ) (room : q ≤ 2^w)
    {b : ℕ → ℕ} {s : ℝ} {c : ℕ} (hs : 0 ≤ s) (fit : FitsBits q b)
    (cap : moment w q b s ≤ (2:ℝ)^(w+c)) :
    ((correct (sylvester q n) Prod.fst binary G T).card:ℝ) ≤
      (2:ℝ)^(((n*w:ℕ):ℝ) - s*(((n*w:ℕ):ℝ)-T) + (s*(w+n:ℝ)+c*n)) +
      errorCoefficient n*(errors (sylvester q n) Prod.fst binary G T).card := by
  have r := largeProducts d hn p Prod.fst binary G T
  apply r.trans
  apply add_le_add_left
  apply moment_count _ hs cap
  apply budget fit
  rw [rpow_add (by norm_num : (0:ℝ)<2),rpow_natCast,rpow_natCast]
  unfold cutoff
  exact_mod_cast Nat.mul_le_mul_right (2^n) room

end Branching.Program.Encoded.Sylvester
end
