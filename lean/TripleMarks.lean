import TripleProbe

/-!
# The small-probe estimate, with sharp cost at zero

If all residues of a distinct probe vanish, every coefficient was zero,
of probability q^(-s). The degree estimate applies to all other probes.
-/
open Lean.Grind
namespace Branching.Program.Three.Deck
open TraceBias TraceBias.Cube
open scoped Classical

variable {F : Type} [Field F] (D : Deck F) {m : Nat}

theorem away (l : Slots F) (i : F) (h : i ∉ l.map Prod.fst) : residue l i = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons,List.mem_cons,_root_.not_or] at h
    rw [residue,ite_eq_right (Ne.symm h.1),ih h.2,Semiring.add_zero]

theorem isolated (l : Slots F) (a : separate l) (z : F × F) (hz : z ∈ l) :
    residue l z.1 = z.2 := by
  induction l with
  | nil => contradiction
  | cons y l ih =>
    obtain ⟨n,m⟩ := (separate_cons _ _).mp a
    rw [residue]
    rcases List.mem_cons.mp hz with e|e
    · subst y
      rw [ite_eq_left rfl,away _ _ n,Semiring.add_zero]
    have x : y.1 ≠ z.1 := fun u ↦ n (by rw [u]; exact List.mem_map_of_mem e)
    rw [ite_eq_right x,ih m e]
    grind

noncomputable def allZero (l : Slots F) : Rat := if ∀ z ∈ l, z.2 = 0 then 1 else 0

theorem allZero_pos (l : Slots F) : 0 ≤ allZero l := by
  unfold allZero
  split <;> decide

theorem separate_null (l : Slots F) (a : separate l) (h : D.support l = []) :
    allZero l = 1 := by
  unfold allZero
  apply ite_eq_left
  intro z hz
  rw [←isolated l a z hz]
  apply Classical.byContradiction
  intro n
  have := (D.supported _ _).mpr n
  rw [h] at this
  contradiction

theorem allZero_avg (s : Nat) :
    draws D.cell s allZero = ((D.items.length:Rat)⁻¹)^s := by
  let f := fun z : F × F ↦ if z.2 = 0 then (1:Rat) else 0
  have h (z : F × F) (l : Slots F) : allZero (z::l) = f z * allZero l := by
    simp only [f,allZero,List.forall_mem_cons]
    split <;> split <;> split <;> grind
  have r : D.cell f = (D.items.length:Rat)⁻¹ := by
    rw [cell_eval]
    simp only [f,point_mass,D.point_avg.const]
  rw [draws_product _ _ _ f h,r,show allZero ([] : Slots F) = 1 by simp [allZero],
    Rat.mul_one]

variable [IsCharP F 2]

theorem request_bound (period : ∀ x : F, x^(2^m) = x) (odd : ∃ i, m = 2*i+1)
    (t : Nat) (l : Slots F) :
    (draws D.cell t fun a ↦ request m a l) ≤
      allZero l + ((D.items.length:Rat)⁻¹ * ↑(2*l.length))^t := by
  have u := allZero_pos l
  have z := Rat.pow_nonneg (n:=t)
    (Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr D.pos))
      (show (0:Rat) ≤ ↑(2*l.length) from Rat.natCast_nonneg))
  by_cases h : separate l
  · simp only [request,ite_eq_left h,pair_swap _ l,D.character_test period odd]
    by_cases a : D.support l = []
    · rw [D.separate_null l h a]
      have le : D.zeroRate l ≤ 1 := by
        apply D.point_avg.bound
        intro x
        split <;> decide
      have v := Color.pow_mon t (D.zero_nn l) le
      have one (t : Nat) : (1:Rat)^t = 1 := by
        induction t with
        | zero => rw [Rat.pow_zero]
        | succ i ih => rw [Rat.pow_succ,ih,Rat.mul_one]
      rw [one] at v
      grind
    have := Color.pow_mon t (D.zero_nn l) (D.few_zeros _ a)
    grind
  simp only [request,ite_eq_right h,(draws_avg D.cell_avg _).const]
  grind

theorem probe_bound (period : ∀ x : F, x^(2^m) = x) (odd : ∃ i, m = 2*i+1)
    (t s : Nat) :
    draws D.cell t (D.chance s) ≤ ((D.items.length:Rat)⁻¹)^s +
      ((D.items.length:Rat)⁻¹ * ↑(2*s))^t := by
  have a := D.probe_average period odd s
  calc
    _ = draws D.cell s fun l ↦ draws D.cell t fun x ↦ request m x l := by
      rw [(draws_avg D.cell_avg s).swap (draws _ _)]
      exact (draws _ _).congr fun x ↦ (a x).symm
    _ ≤ draws D.cell s fun l ↦ allZero l + ((D.items.length:Rat)⁻¹ * ↑(2*s))^t := by
      apply draws_only
      intro l hl
      have := D.request_bound period odd t l
      rw [hl] at this
      exact this
    _ = _ := by rw [Mass.add,allZero_avg,(draws_avg D.cell_avg _).const]

end Branching.Program.Three.Deck
