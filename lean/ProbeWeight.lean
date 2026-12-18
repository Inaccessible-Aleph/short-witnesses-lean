import ProbeSplit

/-!
# Charging public profile bits

The coefficient for one coloring can depend on the entire sample profile.
Its description length and the number of possible colorings need not be paid.
-/
namespace Branching.Program.Three.Probe
open TraceBias TraceBias.Cube Finite Color Branching.Program.Dyadic
open scoped Classical

variable {K Q A : Type} {S : Nat} {e d : Rat} {U : Mass (Bits K)}
  {P Q' R : Move K A} {χ : Bits K → Rat}

noncomputable def menu (qs : List Q) (n p : Nat) :=
  uniqueList (cross (words qs p) (cards n p))

theorem menu_bounds (qs : List Q) (n p : Nat) (size : qs.length ≤ 2^S) :
    (menu qs n p).Nodup ∧ Mass.size (menu qs n p) ≤ big ((S+n)*p) := by
  rw [size_cast,big_cast]
  have l := unique_data (cross (words qs p) (cards n p))
  rw [cross_length, words_length, cards_length] at l
  refine ⟨l.1,Rat.natCast_le_natCast.mpr (Nat.le_trans l.2 ?_)⟩
  rw [Nat.add_mul, Nat.pow_add,Nat.pow_mul 2 S p]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left size _)

variable (D : Machine K Q) (s : List K) (ns : List Nat) (cs : List Tint)

noncomputable abbrev tag (x : Bits K) :=
  (record D x ns cs D.entry,sheet D s ns D.entry x)

theorem tag_mem (x : Bits K) (qs : List Q) (hq : ∀ q, q ∈ qs) :
    tag D s ns cs x ∈ menu qs s.length ns.length := by
  apply (unique_mem ..).mpr
  apply (mem_cross ..).mpr
  have t := words_mem qs hq (record D x ns cs D.entry)
  rw [record, D.stops_length, route_length] at t
  exact ⟨t, sheet_mem ..⟩

noncomputable def representative {X Y : Type} (f : X → Rat) (g : X → Y) (t : Y) :=
  if h : ∃ x, g x = t then f h.choose else 0

theorem rep_bounds {X Y : Type} (f : X → Rat) (g : X → Y)
    (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 2) (t : Y) :
    0 ≤ representative f g t ∧ representative f g t ≤ 2 := by
  unfold representative
  split
  · exact hb _
  · decide

theorem rep_eq {X Y : Type} (f : X → Rat) (g : X → Y)
    (locality : ∀ x y, g x = g y → f x = f y) (x : X) :
    representative f g (g x) = f x := by
  have h : ∃ y, g y = g x := ⟨x,rfl⟩
  rw [representative,dite_eq_left h]
  exact locality _ _ h.choose_spec

theorem charge {a z : Rat} (hb : 0 ≤ a ∧ a ≤ 2) (he : 0 ≤ e)
    (hz : -e ≤ z ∧ z ≤ e) : -(2*e) ≤ a*z ∧ a*z ≤ 2*e := by
  have l := Rat.mul_le_mul_of_nonneg_left hz.1 hb.1
  have u := Rat.mul_le_mul_of_nonneg_left hz.2 hb.1
  have t := Rat.mul_le_mul_of_nonneg_right hb.2 he
  grind

theorem weighted (bias : Bias U P Q' R d e χ)
    (qs : List Q) (hq : ∀ q, q ∈ qs) (size : qs.length ≤ 2^S)
    (f : Bits K → Rat) (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 2)
    (hf : ∀ x y, sheet D s ns D.entry x = sheet D s ns D.entry y → f x = f y) :
    let z := U fun x ↦ f x * subtotal D P Q' R d χ ns cs x
    let r := big ((S+s.length)*ns.length)*(2*e);
    -r ≤ z ∧ z ≤ r := by
  let g := sheet D s ns D.entry
  let ys := menu qs s.length ns.length
  let val := fun (x : Bits K) (y : List Q × Card) ↦
    representative f g y.2 * channel D s ns cs y.1 y.2 P Q' R d χ x
  have v := menu_bounds qs s.length ns.length size
  have m : ∀ y ∈ ys, -(2*e) ≤ (U fun x ↦ val x y) ∧ (U fun x ↦ val x y) ≤ 2*e := by
    intro y _
    unfold val
    rw [U.scale]
    exact charge (rep_bounds f g hb _) bias.nonneg (ch_bound D s ns cs _ _ _ _ _ _ _ bias)
  have h := Control.total ys _ (2*e) m
  rw [← Mass.commute_count] at h
  have a (x : Bits K) : Mass.count ys (val x) =
      f x * subtotal D P Q' R d χ ns cs x := by
    rw [← Control.count_one ys (tag D s ns cs x)
      (f x * subtotal D P Q' R d χ ns cs x) (tag_mem D s ns cs x qs hq) v.1]
    apply Mass.congr
    rintro ⟨w,t⟩
    dsimp only [val,tag]
    rw [ch_eq]
    split
    · rename_i hh
      have hh' := (Prod.mk.injEq ..).mp hh
      rw [hh'.2,rep_eq f g hf]
    · rw [Rat.mul_zero]
  have t := Rat.mul_le_mul_of_nonneg_right v.2
    (Rat.mul_nonneg (by decide : (0:Rat) ≤ 2) bias.nonneg)
  simp only [a] at h
  change Mass.size ys * (2*e) ≤ _ at t
  dsimp only
  grind

end Branching.Program.Three.Probe
