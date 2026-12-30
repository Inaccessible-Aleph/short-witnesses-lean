import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# From a total pointwise budget to bounded blocks

Partition by index before inspecting the inputs. An input flags a block when
its cost exceeds the per-block cap. A common flag pattern loses at most q
bits of density. After the discrete disclosure theorem has chosen its blue
blocks, their union with the flagged blocks determines the omitted labels.
-/

namespace Branching.Program.Information.Invisible
open Finset
open scoped Classical

variable {p q b D u K : ℕ}

private theorem partition (pos : 0 < q) (large : q ≤ p) :
    ∃ g : Fin p → Fin q, ∀ a, q * #{i | g i = a} ≤ 2*p := by
  let g : Fin p → Fin q := fun i ↦ ⟨i.val % q,Nat.mod_lt _ pos⟩
  refine ⟨g,fun a ↦ ?_⟩
  have h : #{i | g i = a} ≤ #(range (p/q+1)) := by
    apply card_le_card_of_injOn (fun i : Fin p ↦ i.val/q)
    · intro i _
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right i.isLt.le))
    · intro i hi j hj e
      have z := congrArg Fin.val
        ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
      change i.val % q = j.val % q at z
      change i.val/q = j.val/q at e
      apply Fin.ext
      have v := Nat.div_add_mod i.val q
      rw [z,e,Nat.div_add_mod] at v
      exact v.symm
  rw [card_range] at h
  refine (Nat.mul_le_mul_left _ h).trans ?_
  rw [Nat.mul_add,Nat.mul_one]
  have := Nat.mul_div_le p q
  omega

private theorem frequent {α : Type} (X : Finset α) (hn : X.Nonempty)
    (f : α → Finset (Fin q)) :
    ∃ x ∈ X, X.card ≤ 2^q * #{y ∈ X | f y = f x} := by
  obtain ⟨x,hx,h⟩ := X.exists_max_image (fun x ↦ #{y ∈ X | f y = f x}) hn
  refine ⟨x,hx,?_⟩
  have a : ∀ w ∈ X.image f, #{y ∈ X | f y = w} ≤ #{y ∈ X | f y = f x} := by
    intro w hw
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
    exact h z hz
  have v := card_le_mul_card_image X _ a
  have z : (X.image f).card ≤ 2^q := by
    simpa [Fintype.card_finset] using (X.image f).card_le_univ
  exact v.trans ((Nat.mul_le_mul_left _ z).trans_eq (Nat.mul_comm _ _))

/-- There is no bound on the cost of any one label. The set B can be
chosen after the blue blocks are known, independently of the sampled input. -/
theorem trim {α : Type} (Ω : Finset α) (ne : Ω.Nonempty) (cost : α → Fin p → ℕ)
    (budget : ∀ x ∈ Ω, ∑ i, cost x i ≤ K*u)
    (pos : 0 < q) (large : q ≤ p) (bp : 0 < b)
    (room : 2*D*(8192*K+1)*b ≤ q) :
    ∃ (L : List α) (block : Fin q → Finset (Fin p)),
      L.Sublist Ω.toList ∧ Ω.card ≤ 2^q * L.length ∧
      (∀ a, ∀ x ∈ L, ∑ i ∈ block a, cost x i ≤ u/(8192*b)) ∧
      ∀ blue : Finset (Fin q), blue.card ≤ b →
        ∃ B : Finset (Fin p), D*B.card ≤ p ∧
          ∀ i ∉ B, ∃ a ∉ blue, i ∈ block a := by
  obtain ⟨g,cap⟩ := partition pos large
  let group := fun a ↦ univ.filter (fun i ↦ g i = a)
  let load := fun x a ↦ ∑ i ∈ group a, cost x i
  let m := u/(8192*b)
  let flags := fun x ↦ univ.filter (fun a ↦ m < load x a)
  obtain ⟨x,hx,frac⟩ := frequent Ω ne flags
  let H := flags x
  let L := Ω.toList.filter fun y ↦ decide (flags y = H)
  let block := fun a ↦ if a ∈ H then ∅ else group a
  have size : (Ω.filter fun y ↦ flags y = flags x).card = L.length := by
    rw [← List.toFinset_card_of_nodup (show L.Nodup from Ω.nodup_toList.filter _)]
    congr 1
    ext y
    simp [L,H]
  rw [size] at frac
  refine ⟨L,block,List.filter_sublist,frac,?_,?_⟩
  · intro a y hy
    have eq : flags y = H := of_decide_eq_true (List.mem_filter.mp hy).2
    by_cases h : a ∈ H
    · simp [block,h]
    · rw [show block a = group a by simp [block,h]]
      exact le_of_not_gt fun e ↦ h (eq ▸ (show a ∈ flags y from mem_filter.mpr ⟨mem_univ _,e⟩))
  have sum : ∑ a, load x a = ∑ i, cost x i :=
    sum_fiberwise_of_maps_to (fun i _ ↦ mem_univ (g i)) _
  have heavy : H.card*(m+1) ≤ K*u := by
    have low : ∑ _a ∈ H, (m+1) ≤ ∑ a ∈ H, load x a :=
      sum_le_sum fun a ha ↦ (mem_filter.mp ha).2
    rw [sum_const,nsmul_eq_mul,Nat.cast_id] at low
    apply low.trans
    exact (sum_le_sum_of_subset (subset_univ H)).trans (sum.le.trans (budget x hx))
  have nh : H.card ≤ 8192*K*b := by
    have v : u ≤ 8192*b*(m+1) := (Nat.lt_mul_div_succ u (by omega : 0 < 8192*b)).le
    apply Nat.le_of_mul_le_mul_right _ (show 0 < m+1 from Nat.succ_pos m)
    apply heavy.trans
    exact (Nat.mul_le_mul_left K v).trans_eq (by ring)
  intro blue nb
  let bad := H ∪ blue
  let B := univ.filter fun i ↦ g i ∈ bad
  refine ⟨B,?_,?_⟩
  · have card : ∑ a ∈ bad, (group a).card = B.card := by
      simpa [group,B] using sum_fiberwise_eq_sum_filter
        (univ : Finset (Fin p)) bad g (fun _ ↦ (1:ℕ))
    have pay := sum_le_sum (s:=bad) (fun a _ ↦ cap a)
    change (∑ a ∈ bad, q * (group a).card) ≤ _ at pay
    rw [← mul_sum,card,sum_const,nsmul_eq_mul,Nat.cast_id] at pay
    have add : bad.card ≤ (8192*K+1)*b := by
      have h := card_union_le H blue
      unfold bad
      rw [Nat.add_mul,Nat.one_mul]
      omega
    have gain : D*bad.card*2 ≤ q :=
      le_trans (by exact (Nat.mul_le_mul_right 2 (Nat.mul_le_mul_left D add))) (by
        exact le_trans (by apply le_of_eq; ring) room)
    apply Nat.le_of_mul_le_mul_left _ pos
    calc
      q * (D*B.card) = D*(q*B.card) := by ring
      _ ≤ D*(bad.card*(2*p)) := Nat.mul_le_mul_left _ pay
      _ = D*bad.card*2*p := by ring
      _ ≤ q*p := Nat.mul_le_mul_right _ gain
  · intro i hi
    have h : g i ∉ bad := fun h ↦ hi (mem_filter.mpr ⟨mem_univ _,h⟩)
    have a : g i ∉ H := fun h' ↦ h (mem_union.mpr (.inl h'))
    exact ⟨g i,fun h' ↦ h (mem_union.mpr (.inr h')),by simp [block,group,a]⟩

end Branching.Program.Information.Invisible
