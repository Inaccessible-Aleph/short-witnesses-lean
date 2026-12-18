import TripleRecords

/-!
# Correlation of a finite machine with a phase controlled by three displacements

Count one common list of endpoints. Take its sign outside the input average,
then average the failure probability over the independent segment colors.
No assumption of obliviousness or a bound on repeat queries is imposed.
-/
namespace Branching.Program.Three

open TraceBias TraceBias.Cube Finite Triple Tint
open scoped Classical

variable {K A Q : Type} {P Q' R : Move K A}
variable {d e bnd : Rat} {M n h : Nat} {U : Mass (Bits K)} {χ : Bits K → Rat}

structure Bias (U : Mass (Bits K)) (P Q' R : Move K A) (d e : Rat)
    (χ : Bits K → Rat) : Prop where
  avg : IsAverage U
  p : ∀ a, Preserves U (P.act a)
  q : ∀ b, Preserves U (Q'.act b)
  r : ∀ c, Preserves U (R.act c)
  pos : 0 < d
  nonneg : 0 ≤ e
  sign : ∀ x, -1 ≤ χ x ∧ χ x ≤ 1
  corners : (U fun x ↦ cube P.law Q'.law R.law (phase P Q' R χ x)) ≤
    eighth (d * d * d * e)

theorem Bias.local_bound (B : Bias U P Q' R d e χ) (F G J : Reader K) :
    let u := U (score P Q' R F G J d χ);
    -e ≤ u ∧ u ≤ e := by
  have t := Rat.le_trans (estimate P Q' R F G J B.avg B.p B.q B.r B.pos χ) B.corners
  have v := Rat.mul_pos (Rat.mul_pos B.pos B.pos) B.pos
  have k := Rat.mul_nonneg (Rat.le_of_lt v) B.nonneg
  have res := Control.interval k (Control.sq_reflect (sq_nonneg _) t)
  dsimp only
  constructor
  · apply Classical.byContradiction
    intro h
    have hp := Rat.mul_lt_mul_of_pos_left (show U (score P Q' R F G J d χ) < -e by grind) v
    grind
  · apply Classical.byContradiction
    intro h
    have hp := Rat.mul_lt_mul_of_pos_left (show e < U (score P Q' R F G J d χ) by grind) v
    grind

variable (D : Machine K Q) (P Q' R : Move K A) (d : Rat)
  (χ : Bits K → Rat) (ns : List Nat)

def target (x : Bits K) : Rat := Polar.sign (D.report (D.run x ns.sum D.entry)) * χ x

noncomputable def summand (cs : List Tint) (x : Bits K) (w : List Q) :=
  Polar.sign (D.report (w.getLastD D.entry)) *
    score P Q' R (reader D a ns cs D.entry w) (reader D b ns cs D.entry w)
      (reader D c ns cs D.entry w) d χ x

theorem unique (cs : List Tint) (x : Bits K) (w : List Q) :
    summand D P Q' R d χ ns cs x w =
      if w = record D x ns cs D.entry then
        if valid D P Q' R d x ns D.entry cs then target D χ ns x else 0
      else 0 := by
  by_cases h : w = record D x ns cs D.entry
  · subst w
    rw [ite_eq_left rfl]
    have g : (record D x ns cs D.entry).getLastD D.entry = D.run x ns.sum D.entry := by
      rw [record, D.stops_last, route_time]
    unfold summand score
    rw [g]
    change _ * (Leaf.bit (valid D P Q' R d x ns D.entry cs) * χ x) = _
    cases valid D P Q' R d x ns D.entry cs <;>
      simp [Leaf.bit, target] <;> grind
  · rw [ite_eq_right h]
    have u := mt (joint D x ns cs D.entry w).mp h
    have v : tests P Q' R d ((reader D a ns cs D.entry w).run x)
        ((reader D b ns cs D.entry w).run x) ((reader D c ns cs D.entry w).run x) = false := by
      unfold tests
      simp only [Bool.eq_false_iff]
      grind
    simp [summand, score, v, Leaf.bit] <;> grind

noncomputable def subtotal (cs : List Tint) (x : Bits K) :=
  if valid D P Q' R d x ns D.entry cs then target D χ ns x else 0

theorem expand (cs : List Tint) (x : Bits K) (qs : List Q) (hq : ∀ q, q ∈ qs) :
    subtotal D P Q' R d χ ns cs x =
      Mass.count (uniqueList (words qs ns.length)) (summand D P Q' R d χ ns cs x) := by
  have mem := words_mem qs hq (record D x ns cs D.entry)
  have len : (record D x ns cs D.entry).length = ns.length := by
    rw [record, D.stops_length, route_length]
  rw [len] at mem
  have ok := (unique_mem (words qs ns.length) _).mpr mem
  rw [show summand D P Q' R d χ ns cs x = _ from funext (unique D P Q' R d χ ns cs x)]
  exact (Control.count_one _ _ _ ok (unique_data _).1).symm

theorem subtotal_bound (B : Bias U P Q' R d e χ) (cs : List Tint)
    (qs : List Q) (hq : ∀ q, q ∈ qs) :
    let u := U (subtotal D P Q' R d χ ns cs)
    let cost := (↑(qs.length ^ ns.length) : Rat) * e;
    -cost ≤ u ∧ u ≤ cost := by
  let xs := uniqueList (words qs ns.length)
  have m : xs.length ≤ qs.length ^ ns.length :=
    (words_length qs ns.length) ▸ (unique_data (words qs ns.length)).2
  have k := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr m) B.nonneg
  have t : ∀ w ∈ xs, -e ≤ (U fun x ↦ summand D P Q' R d χ ns cs x w) ∧
      (U fun x ↦ summand D P Q' R d χ ns cs x w) ≤ e := by
    intro w _
    simp only [summand, Mass.scale]
    exact Control.sign_interval _ (B.local_bound _ _ _)
  have bound := Control.total xs _ e t
  rw [Color.size_cast, ← Mass.commute_count] at bound
  have eq := funext fun x ↦ expand D P Q' R d χ ns cs x qs hq
  dsimp only
  rw [eq]
  unfold xs at bound k
  grind

theorem discrepancy (B : Bias U P Q' R d e χ) (cs : List Tint) (x : Bits K) :
    let u := target D χ ns x - subtotal D P Q' R d χ ns cs x
    let v := invalid D P Q' R d x ns D.entry cs
    u ≤ v ∧ -u ≤ v := by
  have g := Control.sign_interval (D.report (D.run x ns.sum D.entry)) (B.sign x)
  unfold subtotal invalid target
  cases valid D P Q' R d x ns D.entry cs <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> grind

theorem global_bound (B : Bias U P Q' R d e χ) (qs : List Q) (hq : ∀ q, q ∈ qs)
    {xs ys zs : List K} (sp : Safe P xs d h) (sq' : Safe Q' ys d h) (sr : Safe R zs d h)
    (cap : ∀ u ∈ ns, u ≤ M)
    (lp : xs.length = n) (lq : ys.length = n) (lr : zs.length = n)
    (tail : Color.Tail false n M ns.sum h bnd) :
    let cost := (↑(qs.length ^ ns.length) : Rat) * e + 3 * bnd;
    -cost ≤ U (target D χ ns) ∧ U (target D χ ns) ≤ cost := by
  let V := colorings ns.length
  let S := subtotal D P Q' R d χ ns
  let Z (x : Bits K) := invalid D P Q' R d x ns D.entry
  let r := (↑(qs.length ^ ns.length) : Rat) * e
  have av := colorings_avg ns.length
  have k : (U fun x ↦ V (Z x)) ≤ 3*bnd :=
    B.avg.bound fun x ↦ invalid_bound D sp sq' sr x ns D.entry cap lp lq lr tail
  rw [B.avg.swap V] at k
  have up : (V fun _ ↦ U (target D χ ns) - r) ≤
      V fun cs ↦ U fun x ↦ Z x cs := by
    apply V.mono
    intro cs
    have q : (U fun x ↦ target D χ ns x - S cs x) ≤ U fun x ↦ Z x cs :=
      U.mono _ _ fun x ↦ (discrepancy D P Q' R d χ ns B cs x).1
    rw [U.sub] at q
    have s : U (S cs) ≤ r := (subtotal_bound D P Q' R d χ ns B cs qs hq).2
    grind
  have lo : (V fun _ ↦ -U (target D χ ns) - r) ≤
      V fun cs ↦ U fun x ↦ Z x cs := by
    apply V.mono
    intro cs
    have q : (U fun x ↦ S cs x - target D χ ns x) ≤ U fun x ↦ Z x cs := by
      apply U.mono
      intro x
      have z : -(target D χ ns x - S cs x) ≤ Z x cs :=
        (discrepancy D P Q' R d χ ns B cs x).2
      grind
    rw [U.sub] at q
    have s : -r ≤ U (S cs) := (subtotal_bound D P Q' R d χ ns B cs qs hq).1
    grind
  have max := Rat.le_trans up k
  have min := Rat.le_trans lo k
  rw [av.const] at max min
  change -(r + 3*bnd) ≤ _ ∧ _ ≤ r + 3*bnd
  grind

end Branching.Program.Three
