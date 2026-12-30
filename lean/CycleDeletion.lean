import ShortFilter
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.List
import Mathlib.Data.Finset.Card

noncomputable section
namespace Branching.Program.Time
open Branching.Program.Witness
open scoped Classical

variable {N T : ℕ} {Q : Type} [Fintype Q]

/-- Even on a cyclic graph the cutoff can be capped at the number of vertices minus one.
We count literal occurrences. Silent edges are free. -/
theorem cap (G : Graph (Fin N) Q) (x : Fin N → Bool) :
    G.Short (min T (Fintype.card Q - 1)) x ↔ G.Short T x := by
  constructor
  · rintro ⟨w,p,f,h⟩
    exact ⟨w,p,f,h.trans (min_le_left _ _)⟩
  intro short
  let can (k : ℕ) (q : Q) :=
    ∃ w, G.Walk q w G.sink ∧ Fits x w ∧ w.length ≤ k
  let reach (k : ℕ) := (Finset.univ : Finset Q).filter (can k)
  have mem (q : Q) (k : ℕ) : q ∈ reach k ↔ can k q := by simp [reach]
  have sub (k : ℕ) : reach k ⊆ reach (k+1) := by
    intro q h
    obtain ⟨w,p,f,l⟩ := (mem q k).mp h
    exact (mem _ _).mpr ⟨w,p,f,Nat.le_succ_of_le l⟩
  have stop : ∃ k < Fintype.card Q, reach k = reach (k+1) := by
    by_contra! strict
    have grow (k : ℕ) (hk : k ≤ Fintype.card Q) : k < (reach k).card := by
      induction k with
      | zero =>
        exact Finset.card_pos.mpr ⟨G.sink,(mem _ _).mpr
          ⟨[],.empty _,by simp [Fits],le_rfl⟩⟩
      | succ k ih =>
        have lt : (reach k).card < (reach (k+1)).card :=
          Finset.card_lt_card ⟨sub k, fun rev ↦
            strict k (Nat.lt_of_succ_le hk) (Finset.Subset.antisymm (sub k) rev)⟩
        exact lt_of_le_of_lt (Nat.succ_le_of_lt (ih (by omega))) lt
    exact (grow _ le_rfl).not_ge (Finset.card_le_univ _)
  obtain ⟨k,hk,stable⟩ := stop
  have shrink {q r : Q} {w} (p : G.Walk q w r) (f : Fits x w)
      (sink : r = G.sink) : can k q := by
    induction p with
    | empty q => exact ⟨[],by rw [sink]; exact .empty _,by simp [Fits],Nat.zero_le _⟩
    | silent e _ ih =>
      obtain ⟨v,pv,fv,lv⟩ := ih f sink
      exact ⟨v,.silent e pv,fv,lv⟩
    | @query q t u w l e _ ih =>
      have ft : Fits x w := fun a ha ↦ f a (List.mem_cons_of_mem _ ha)
      obtain ⟨v,pv,fv,lv⟩ := ih ft sink
      apply (mem q k).mp
      rw [stable]
      refine (mem q _).mpr ⟨l :: v,.query e pv,?_,by simpa using Nat.succ_le_succ lv⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | hv
      · exact f a (by simp)
      · exact fv a hv
  obtain ⟨w,p,f,l⟩ := short
  by_cases h : T ≤ Fintype.card Q - 1
  · rw [min_eq_left h]
    exact ⟨w,p,f,l⟩
  · obtain ⟨v,pv,fv,lv⟩ := shrink p f rfl
    exact ⟨v,pv,fv,by omega⟩

end Branching.Program.Time
