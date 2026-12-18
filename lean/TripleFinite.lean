import TripleCosts

/-!
# The finite deterministic inequality for one trilinear form

For q the side of a grid, T ≤ kq² and 2^(66k+106)(k+1)(S+1)B ≤ q
imply correlation at most 4 · 2^(-B) in absolute value, for any
machine of at most 2^S states. All input reads are individual bit tests.
-/
open Lean.Grind
namespace Branching.Program.Three
open TraceBias TraceBias.Cube Branching.Program.Dyadic Color

variable {F K Q : Type} {n S p k B T : Nat}

/-- Segment count. -/
def segments (k B : Nat) := (k+1) * (2^(2*k+6) * B)

/-- Draws per direction. -/
def slots (k S B : Nat) := (S+1) * segments k B

theorem segment_lower (k B : Nat) : B ≤ segments k B :=
  Nat.le_trans (Nat.le_mul_of_pos_left B (p2 _)) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

theorem slot_lower (k S B : Nat) : segments k B ≤ slots k S B :=
  Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

theorem slot_eq (k S B : Nat) :
    2^(64*k+100) * slots k S B = 2^(66*k+106)*(k+1)*(S+1)*B := by
  rw [slots, segments, show 66*k+106 = 64*k+100+(2*k+6) by omega,
    Nat.pow_add 2 (64*k+100)]
  grind

theorem fits (h : segments k B ≤ n) (ht : T ≤ k*n) :
    2^(2*k+6)*B * (T / segments k B + 1) ≤ n := by
  let p := segments k B
  have e := Nat.div_mul_le_self T p
  have d : p*(T/p+1) ≤ (k+1)*n := by
    rw [Nat.mul_add, Nat.mul_one, Nat.succ_mul, Nat.mul_comm p]
    exact Nat.add_le_add (Nat.le_trans e ht) h
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos k)
  rw [← Nat.mul_assoc]
  exact d

theorem price {q : Nat} (states : q ≤ 2^S) (k B : Nat) :
    (↑(q ^ segments k B) : Rat) * tiny (slots k S B) + 3*tiny B ≤ 4*tiny B := by
  have a := Nat.pow_le_pow_left states (segments k B)
  rw [← Nat.pow_mul] at a
  have r : (↑(q ^ segments k B) : Rat) ≤ big (S * segments k B) := by
    rw [big_cast]
    exact Rat.natCast_le_natCast.mpr a
  have e : S * segments k B + B ≤ slots k S B := by
    rw [slots, Nat.succ_mul]
    exact Nat.add_le_add_left (segment_lower k B) _
  have t := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right r (tiny_nn _)) (shift_small e)
  grind

theorem room {D : Deck F} (hb : 0 < B)
    (h : 2^(64*k+100) * slots k S B ≤ D.items.length) :
    segments k B ≤ D.grid.length ∧ 2^(2*k+2) ≤ D.grid.length := by
  have v := slot_lower k S B
  have w := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hb (segment_lower _ _)) v
  have j := Nat.lt_of_lt_of_le (Nat.mul_pos (p2 _) w) h
  have r : 2^(64*k+100) * slots k S B ≤ D.grid.length := by
    rw [D.grid_size]
    exact Nat.le_trans h (Nat.le_mul_of_pos_right _ j)
  exact ⟨Nat.le_trans v (Nat.le_trans (Nat.le_mul_of_pos_left _ (p2 _)) r),
    Nat.le_trans (p2_le (by omega)) (Nat.le_trans (Nat.le_mul_of_pos_right _ w) r)⟩

variable [Field F] [IsCharP F 2] (D : Deck F) (L : Layout K F)
  (all : List K) (A : Machine K Q) {m : Nat}

noncomputable def signed (m T : Nat) (x : Bits K) : Rat :=
  Polar.sign (A.report (A.run x T A.entry)) * D.chi L m x

theorem correlation (ha : ∀ i, i ∈ all) (qs : List Q) (hq : ∀ q, q ∈ qs)
    (states : qs.length ≤ 2^S) (period : ∀ x : F, x^(2^m) = x)
    (odd : ∃ i, m = 2*i+1) (hb : 0 < B)
    (size : 2^(66*k+106)*(k+1)*(S+1)*B ≤ D.items.length) (time : T ≤ k * D.grid.length) :
    -(4*tiny B) ≤ law all (signed D L A m T) ∧ law all (signed D L A m T) ≤ 4*tiny B := by
  rw [← slot_eq] at size
  have hp := Nat.lt_of_lt_of_le hb (segment_lower k B)
  have ht := Nat.lt_of_lt_of_le hp (slot_lower k S B)
  have funds := budget D ht size
  have w := room hb size
  have nn := Nat.lt_of_lt_of_le hp w.1
  obtain ⟨ns,np,nt,nc⟩ := schedule T _ hp
  have u := D.bias L period odd all ha (rho_range k).1 (rho_range k).2 _
    funds.1 (tiny_pos _) (tiny_nn _) funds.2
  have h := tail false D.grid.length ns.sum (T / segments k B + 1) k (2*k) B nn
    (by rw [nt, Nat.mul_comm]; exact time) (red_ge k) (fits w.1 time)
  have v := global_bound A _ _ _ _ _ ns u qs hq
    (grid_safe D L.u L.iu _ k w.2) (grid_safe D L.v L.iv _ k w.2)
    (grid_safe D L.w L.iw _ k w.2) nc (List.length_map ..) (List.length_map ..)
      (List.length_map ..) h
  unfold target at v
  rw [np, nt] at v
  have e := price states k B
  unfold signed
  grind

end Branching.Program.Three
