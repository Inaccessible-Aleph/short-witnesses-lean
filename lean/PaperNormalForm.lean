import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.MeanInequalities

/-! Algebraic normal form over the binary field. -/
noncomputable section
namespace Branching.Program.Paper.ANF
open Finset
open scoped Classical

variable {I : Type}

def z (b : Bool) : ZMod 2 := if b then 1 else 0

theorem xor_z (a b : Bool) : z (a ^^ b) = z a + z b := by
  cases a <;> cases b <;> decide

def Represents (f : (I → Bool) → Bool) (a : Finset I → ZMod 2) :=
  ∀ s : Finset I, z (f (fun i ↦ decide (i ∈ s))) = ∑ t ∈ s.powerset, a t

def AtMost (f : (I → Bool) → Bool) (d : ℕ) :=
  ∃ a, Represents f a ∧ ∀ t, d < t.card → a t = 0

theorem unique {f : (I → Bool) → Bool} {a b : Finset I → ZMod 2}
    (ha : Represents f a) (hb : Represents f b) : a = b := by
  funext s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have h := (ha s).symm.trans (hb s)
    have q : s ∈ s.powerset := mem_powerset.mpr (Subset.refl _)
    rw [← sum_erase_add _ _ q,← sum_erase_add _ b q] at h
    have e : ∑ t ∈ s.powerset.erase s, a t = ∑ t ∈ s.powerset.erase s, b t := by
      apply sum_congr rfl
      intro t ht
      obtain ⟨ne,u⟩ := mem_erase.mp ht
      exact ih t (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp u,ne⟩)
    rw [e] at h
    exact add_left_cancel h

variable [DecidableEq I]

def support (t : I × I × I × I) : Finset I :=
  {t.1,t.2.1,t.2.2.1,t.2.2.2}

theorem support_bound (t : I × I × I × I) : (support t).card ≤ 4 := by
  unfold support
  apply le_trans (card_insert_le ..)
  apply Nat.succ_le_succ
  apply le_trans (card_insert_le ..)
  apply Nat.succ_le_succ
  apply le_trans (card_insert_le ..)
  simp

def collect (L : Finset (I × I × I × I)) (c : I × I × I × I → Bool)
    (s : Finset I) : ZMod 2 := ∑ t ∈ L, if support t = s then z (c t) else 0

theorem collect_bound (L : Finset (I × I × I × I)) (c : I × I × I × I → Bool)
    (s : Finset I) (h : 4 < s.card) : collect L c s = 0 := by
  apply sum_eq_zero
  intro t _
  rw [ite_eq_right (show support t ≠ s from fun e ↦ h.not_ge (e ▸ support_bound t))]

theorem expand (L : Finset (I × I × I × I)) (c : I × I × I × I → Bool)
    (s : Finset I) :
    ∑ t ∈ s.powerset, collect L c t =
      ∑ t ∈ L, if support t ⊆ s then z (c t) else 0 := by
  unfold collect
  rw [sum_comm]
  simp [mem_powerset]

end Branching.Program.Paper.ANF
