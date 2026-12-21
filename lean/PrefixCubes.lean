import ZeroBits

noncomputable section
namespace Branching.Program.Paper.Encoded.HarmonicBound.Separation
open Finset Witness TraceBias Real Filter Coding Reconstruction
open scoped Classical Topology

set_option maxHeartbeats 1300000

/-- Legal words in the initial interval agreeing on the indicated positions. -/
def cylinder (q x : ℕ) (S : Finset ℕ) :=
  (range q).filter fun y ↦ ∀ j ∈ S, y.testBit j = x.testBit j

def FitsBits (q : ℕ) (b : ℕ → ℕ) : Prop :=
  ∀ x < q, ∀ S : Finset ℕ, 2 ^ b x ≤ 2 ^ S.card * (cylinder q x S).card

variable {w q g x : ℕ}

theorem low_half (xq : x < 2^w) (room : 2^w ≤ q) (S : Finset ℕ) :
    2^w ≤ 2^S.card * (cylinder q x S).card := by
  refine (many_silent _ S).trans (Nat.mul_le_mul_left _ ?_)
  apply card_le_card_of_injOn (fun y ↦ x ^^^ y)
  · intro y hy
    obtain ⟨m,h⟩ := mem_filter.mp hy
    refine mem_filter.mpr ⟨mem_range.mpr ((Nat.xor_lt_two_pow xq (mem_range.mp m)).trans_le room),?_⟩
    intro i hi
    rw [Nat.testBit_xor,h i hi,Bool.xor_false]
  · intro u _ v _ e
    simpa [← Nat.xor_assoc] using congrArg (fun y ↦ x ^^^ y) e

/-- Prefix a new top one. A test of that position consumes one unit of
the budget. When the bit is free both copies of the suffix survive. -/
theorem high_half (hg : g ≤ 2^w) (xg : x < g) (S : Finset ℕ) :
    2 * (2^(S.erase w).card * (cylinder g x (S.erase w)).card) ≤
      2^S.card * (cylinder (2^w+g) (2^w+x) S).card := by
  let D := cylinder g x (S.erase w)
  let C := cylinder (2^w+g) (2^w+x) S
  let P := D.image (fun y ↦ 2^w+y)
  have lo := xg.trans_le hg
  have n (y : ℕ) (hy : y ∈ D) : y < g := mem_range.mp (mem_filter.mp hy).1
  have up : P ⊆ C := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    have yl := (n y hy).trans_le hg
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.add_lt_add_left (n y hy) _),?_⟩
    intro j hj
    rcases lt_trichotomy j w with lt | rfl | gt
    · rw [Nat.testBit_two_pow_add_gt lt, Nat.testBit_two_pow_add_gt lt]
      exact (mem_filter.mp hy).2 j (mem_erase.mpr ⟨lt.ne,hj⟩)
    · rw [Nat.testBit_two_pow_add_eq, Nat.testBit_two_pow_add_eq,
        Nat.testBit_lt_two_pow yl, Nat.testBit_lt_two_pow lo]
    · have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show w+1 ≤ j by omega)
      rw [pow_succ] at h
      rw [Nat.testBit_lt_two_pow (show 2^w+y < 2^j by omega),
          Nat.testBit_lt_two_pow (show 2^w+x < 2^j by omega)]
  have eq : P.card = D.card := card_image_of_injective _ (fun _ _ h ↦ Nat.add_left_cancel h)
  change 2 * (2^(S.erase w).card * D.card) ≤ 2^S.card * C.card
  by_cases hw : w ∈ S
  · rw [← mul_assoc, mul_comm 2, ← pow_succ, card_erase_add_one hw, ← eq]
    exact Nat.mul_le_mul_left _ (card_le_card up)
  have down : D ⊆ C := by
    intro y hy
    have yl := (n y hy).trans_le hg
    refine mem_filter.mpr ⟨mem_range.mpr (by have := n y hy; omega),?_⟩
    intro j hj
    have ne : j ≠ w := by rintro rfl; contradiction
    rw [(mem_filter.mp hy).2 j (mem_erase.mpr ⟨ne,hj⟩)]
    rcases lt_or_gt_of_ne ne with lt|gt
    · rw [Nat.testBit_two_pow_add_gt lt]
    · have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show w+1 ≤ j by omega)
      rw [pow_succ] at h
      rw [Nat.testBit_lt_two_pow (lo.trans_le (by omega : 2^w ≤ 2^j)),
          Nat.testBit_lt_two_pow (show 2^w+x < 2^j by omega)]
  have sep : Disjoint D P := by
    apply disjoint_left.mpr
    intro y hy hp
    obtain ⟨z,_,rfl⟩ := mem_image.mp hp
    have := n _ hy
    omega
  have c := card_le_card (union_subset down up)
  rw [card_union_of_disjoint sep,eq,← two_mul] at c
  rw [erase_eq_of_notMem hw, mul_left_comm]
  exact Nat.mul_le_mul_left _ c

def join (w : ℕ) (b : ℕ → ℕ) (x : ℕ) := if x < 2^w then w else b (x-2^w)+1

theorem join_fits (hg : g ≤ 2^w) {b : ℕ → ℕ} (fit : FitsBits g b) :
    FitsBits (2^w+g) (join w b) := by
  intro x hx S
  by_cases h : x < 2^w
  · rw [join, ite_eq_left h]
    exact low_half h (by omega) S
  let u := x-2^w
  have hu : u < g := by unfold u; omega
  rw [join,ite_eq_right h,pow_succ,mul_comm]
  refine (Nat.mul_le_mul_left 2 (fit u hu (S.erase w))).trans ?_
  have f := high_half hg hu S
  rwa [show 2^w + u = x by unfold u; omega] at f

end Branching.Program.Paper.Encoded.HarmonicBound.Separation
end
