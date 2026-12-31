import FlatDirections
import SlopeDistribution

/-! In a large self-paired class the third slope cannot vanish after
restoration. The two restored coordinates are explicitly excluded. -/
noncomputable section
namespace Branching.Program.Encoded.Sylvester
open Finset Coding TraceBias Witness Reconstruction HarmonicBound HarmonicBound.Separation Real
open scoped Classical
set_option maxHeartbeats 2000000
variable {n q : ℕ} [Fact q.Prime]

theorem compatibleSquare {a b w : ZMod q} (ha : a ≠ 0)
    (h : a^2 = (w / b)^2) : a^2*b^2 = w^2 := by
  have hb : b ≠ 0 := by
    intro e
    exact (pow_ne_zero 2 ha) (by simpa [e] using h)
  rw [h,div_pow,div_mul_cancel₀ _ (pow_ne_zero 2 hb)]

private theorem slopeShift (A : Fin n → Fin n → ZMod q) (y : Fin n → ZMod q)
    (i k : Fin n) (t : ZMod q) :
    HarmonicBound.slope A (y + spike i t) k =
      HarmonicBound.slope A y k + t * (A i k + A k i) := by
  unfold HarmonicBound.slope
  linear_combination difference A y i k t 1

private theorem shiftSquare {g w z : ZMod q} (gi : g ≠ 0)
    (hz : z^2 = (2*w)^2) (e : g^2 = z) {i k : Fin n} (h : i ≠ k) :
    (-w / g * (sylvester q n i k + sylvester q n k i))^2 = z := by
  let r := (-1:ZMod q)^(Nat.digits 2 (i.val &&& k.val)).sum
  have hr : r^2 = 1 := by
    unfold r
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    simp
  have t : -w / g * (sylvester q n i k + sylvester q n k i) = -(r*(2*w)/g) := by
    simp [sylvester,h,h.symm,Nat.and_comm k.val i.val,r]
    ring
  rw [t,neg_sq,div_pow,mul_pow,hr,one_mul,← hz,div_eq_iff (pow_ne_zero 2 gi),e,pow_two]

private theorem threeTerms (p : 3 < q) {a b c : ZMod q} (ha : a ≠ 0)
    (hb : b^2 = a^2) (hc : c^2 = a^2) : a + b + c ≠ 0 := by
  have h3 : (3:ZMod q) ≠ 0 := by
    intro h
    have m := (CharP.cast_eq_zero_iff (ZMod q) q 3).mp (by simpa using h)
    exact (not_le_of_gt p) (Nat.le_of_dvd (by decide) m)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hb with hb|hb <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hc with hc|hc <;> rw [hb,hc]
  · rw [show a+a+a=3*a by ring]
    exact mul_ne_zero h3 ha
  all_goals simp [ha]

theorem outsideClass (p : 3 < q) (four : 4 ∣ n) {y : Fin n → ZMod q}
    (bad : quad (sylvester q n) y ≠ 0) (i j : Fin n) (ne : i ≠ j)
    (good : quad (sylvester q n) (HarmonicBound.restore (sylvester q n) y {i,j}) = 0)
    (many : manyFlat (sylvester q n) (HarmonicBound.restore (sylvester q n) y {i,j}))
    (z : ZMod q) (hz : z^2 = (2*quad (sylvester q n) y)^2)
    (nz : z ≠ 0) :
    letI : DecidableEq (ZMod q) := fun a b ↦ Classical.propDecidable (a = b)
    let C := univ.filter fun k ↦ (HarmonicBound.slope (sylvester q n) y k)^2 = z
    3*n < 4*C.card → i ∈ Cᶜ ∧ j ∈ Cᶜ := by
  let A := sylvester q n
  let g := HarmonicBound.slope A y
  let w := quad A y
  intro C big
  let : DecidableEq (ZMod q) := fun a b ↦ Classical.propDecidable (a = b)
  have hit := restoration bad i j ne {i,j} (by intro k; simp) good
  dsimp only at hit
  have comp : (g i)^2 * (g j)^2 = z^2 := by
    rw [hz]
    apply compatibleSquare hit.1
    unfold g A
    rw [hit.2,mul_pow,← pow_mul,Nat.mul_comm,pow_mul]
    simp
  by_contra e
  have same : (g i)^2 = z ∧ (g j)^2 = z := by
    simp only [C,mem_compl,mem_filter,mem_univ,true_and,not_and_or,not_not] at e
    rw [pow_two z] at comp
    cases e with
    | inl hi =>
      refine ⟨hi,mul_left_cancel₀ nz ?_⟩
      exact (congrArg (· * (g j)^2) hi.symm).trans comp
    | inr hj =>
      refine ⟨mul_right_cancel₀ nz ?_,hj⟩
      exact (congrArg ((g i)^2 * ·) hj.symm).trans comp
  let u := -w / g i
  let v := -w / g j
  let x := HarmonicBound.restore A y {i,j}
  have recovered : x = y + spike i u + spike j v := by
    unfold x HarmonicBound.restore
    split
    · funext k
      by_cases a : k = i
      · subst k
        simp [recover,spike,ne,u,g,HarmonicBound.slope,w]
      by_cases b : k = j
      · subst k
        simp [recover,spike,ne.symm,v,g,HarmonicBound.slope,w]
      simp [recover,spike,a,b]
    · change quad A x = 0 at good
      unfold x HarmonicBound.restore at good
      split at good
      · contradiction
      exact (bad good).elim
  have sub : flatSet A x ⊆ Cᶜ ∪ {i,j} := by
    intro k hk
    by_contra h
    simp only [mem_union,mem_compl,mem_insert,mem_singleton,not_or,not_not] at h
    have ek : (g k)^2 = z := (mem_filter.mp h.1).2
    have nonz (l : Fin n) (hl : (g l)^2 = z) : g l ≠ 0 := by
      intro e
      exact nz (by rw [← hl,e]; simp)
    simp only [flatSet,mem_filter] at hk
    have flat := hk.2
    rw [recovered,slopeShift,slopeShift] at flat
    apply threeTerms p (nonz k ek)
      ((shiftSquare (nonz i same.1) hz same.1 (Ne.symm h.2.1)).trans ek.symm)
      ((shiftSquare (nonz j same.2) hz same.2 (Ne.symm h.2.2)).trans ek.symm) flat
  have b := (card_le_card sub).trans (card_union_le _ _)
  have t : ({i,j}:Finset (Fin n)).card = 2 := by simp [ne]
  rw [t,card_compl,Fintype.card_fin] at b
  change Fintype.card (Fin n)+4 < 4*(flatSet A x).card at many
  rw [Fintype.card_fin] at many
  omega

end Branching.Program.Encoded.Sylvester
end
