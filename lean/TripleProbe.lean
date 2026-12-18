import TripleMirror

/-!
# Distinct evaluation points in the character test

The probe length is independent of the number of input draws.
Only the first coordinates of the probe have to be distinct.
-/
open Lean.Grind
namespace Branching.Program.Three.Deck
open TraceBias TraceBias.Cube
open scoped Classical

variable {F : Type} [Field F] (D : Deck F) {m : Nat}

def separate (l : Slots F) : Prop := (l.map Prod.fst).Nodup

noncomputable def checkAt (a l : Slots F) : Rat :=
  if separate l ∧ ∀ z ∈ l, reply a z.1 = 0 then 1 else 0

noncomputable def request (m : Nat) (a l : Slots F) :=
  if separate l then psi m (pairSum a l) else 0

noncomputable def chance (s : Nat) (a : Slots F) :=
  draws D.cell s (checkAt a)

omit [Field F] in
theorem separate_cons (i : F × F) (l : Slots F) :
    separate (i::l) ↔ i.1 ∉ l.map Prod.fst ∧ separate l := by
  rw [separate,List.map_cons,List.nodup_cons]
  rfl

theorem check_nn (a l : Slots F) : 0 ≤ checkAt a l := by
  unfold checkAt
  split <;> decide

theorem chance_nn (s : Nat) (a : Slots F) : 0 ≤ D.chance s a :=
  (draws _ _).nonneg (check_nn a)

theorem check_step (a l : Slots F) (z : F × F) :
    checkAt a (z::l) =
      (if z.1 ∉ l.map Prod.fst ∧ reply a z.1 = 0 then 1 else 0) * checkAt a l := by
  simp only [checkAt,separate_cons,List.forall_mem_cons]
  split <;> split <;> split <;> grind

theorem point_cost (a : Slots F) (r : List F) :
    D.zeroRate a ≤
      (D.point fun x ↦ if x ∉ r ∧ reply a x = 0 then 1 else 0) +
        (D.items.length : Rat)⁻¹ * (r.length:Rat) := by
  let u := Color.inside D.items r
  have z : D.zeroRate a ≤
      D.point fun x ↦ (if x ∉ r ∧ reply a x = 0 then 1 else 0) + (if x ∈ u then 1 else 0) := by
    apply D.point.mono
    intro x
    simp only [u,Color.inside,List.mem_filter,decide_eq_true_eq,D.complete,true_and]
    by_cases k : x ∈ r <;> simp [k] <;> split <;> decide +kernel
  rw [Mass.add, D.mass_subset u (D.nd.filter _)] at z
  have z₁ := Rat.mul_le_mul_of_nonneg_left
    (Rat.natCast_le_natCast.mpr (Color.inside_bound D.items r D.nd))
    (Rat.le_of_lt (Rat.inv_pos.mpr D.pos))
  unfold u at z
  grind

theorem chance_lower {r : Rat} (hr : 0 ≤ r) (s : Nat) (a : Slots F)
    (h : r + (D.items.length:Rat)⁻¹ * (s:Rat) ≤ D.zeroRate a) :
    r^s ≤ D.chance s a := by
  induction s with
  | zero =>
    rw [Rat.pow_zero]
    change 1 ≤ checkAt a []
    simp [checkAt,separate]
  | succ s ih =>
    have y := Rat.mul_le_mul_of_nonneg_left
      (Rat.natCast_le_natCast.mpr (Nat.le_succ s)) (Rat.le_of_lt (Rat.inv_pos.mpr D.pos))
    have a₁ := ih (by grind)
    rw [Rat.pow_succ,Rat.mul_comm]
    apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_left a₁ hr)
    rw [chance,chance,draws_step,D.cell_avg.swap (draws _ _),←Mass.scale]
    apply draws_only
    intro l hl
    have eq (x : F) :
        (D.point fun _ ↦ if x ∉ l.map Prod.fst ∧ reply a x = 0 then 1 else 0) =
          (if x ∉ l.map Prod.fst ∧ reply a x = 0 then 1 else 0) := D.point_avg.const _
    simp only [D.cell_eval,check_step,Mass.right,eq]
    apply Rat.mul_le_mul_of_nonneg_right _ (check_nn _ _)
    have v := D.point_cost a (l.map Prod.fst)
    rw [List.length_map,hl] at v
    grind

variable [IsCharP F 2]

theorem probe_average (period : ∀ x : F, x^(2^m) = x) (odd : ∃ i, m = 2*i+1)
    (s : Nat) (a : Slots F) :
    (draws D.cell s (request m a)) = D.chance s a := by
  have eq (f : List F → Rat) (s : Nat) :
      (draws D.cell s fun l ↦ f (l.map Prod.fst) * psi m (pairSum a l)) =
      (draws D.cell s fun l ↦ f (l.map Prod.fst) *
        (if ∀ z ∈ l, reply a z.1 = 0 then 1 else 0)) := by
    induction s generalizing f with
    | zero =>
      change f [] * psi m (pairSum a []) = f [] *
        (if ∀ z ∈ ([] : Slots F), reply a z.1 = 0 then 1 else 0)
      simp [pairSum,psi_zero period]
    | succ s ih =>
      rw [draws_step,draws_step,cell_eval,cell_eval]
      apply D.point.congr
      intro x
      rw [D.point_avg.swap (draws _ _), D.point_avg.swap (draws _ _)]
      simp only [List.map_cons,pairSum,psi_add period,Mass.scale,Mass.right,
        D.orthogonal period odd,List.forall_mem_cons]
      let g := fun l ↦ f (x::l)*(if reply a x = 0 then 1 else 0)
      apply Eq.trans _ ((ih g).trans _)
      · apply (draws _ _).congr
        intro l
        unfold g
        grind
      · apply (draws _ _).congr
        intro l
        unfold g
        rw [D.point_avg.const]
        split <;> split <;> split <;> grind
  let f := fun l : List F ↦ if l.Nodup then (1:Rat) else 0
  refine Eq.trans ?_ ((eq f s).trans ?_)
  · apply (draws _ _).congr
    intro l
    unfold request separate f
    split <;> grind
  · apply (draws _ _).congr
    intro l
    unfold f checkAt separate
    split <;> split <;> split <;> grind

end Branching.Program.Three.Deck
