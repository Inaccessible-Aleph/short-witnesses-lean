import PaperPrice

noncomputable section
namespace Branching.Program.Paper.ClockProof
open Finset Real Ordered History
open scoped Classical

variable {n p : ℕ} {X : Cell (Fin n)} {a : ℝ}
def freq (X : Cell (Fin n)) (k : Fin n) (e : Bool) :=
  ((X.filter fun x ↦ x k = e).card:ℝ) / X.card

theorem freq0 (X : Cell (Fin n)) (k : Fin n) (e : Bool) : 0 ≤ freq X k e := by
  unfold freq
  positivity

theorem freq1 (ne : X.Nonempty) (k : Fin n) (e : Bool) : freq X k e ≤ 1 := by
  rw [freq,div_le_iff₀ (by exact_mod_cast ne.card_pos : (0:ℝ)<X.card),one_mul]
  exact_mod_cast card_filter_le X _

theorem freq_pos {x : W n} (hx : x ∈ X) (k : Fin n) : 0 < freq X k (x k) := by
  have a : (X.filter fun y ↦ y k = x k).Nonempty := ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  have b : X.Nonempty := ⟨x,hx⟩
  exact div_pos (by exact_mod_cast a.card_pos) (by exact_mod_cast b.card_pos)

theorem bool_av (X : Cell (Fin n)) (k : Fin n) (f : Bool → ℝ) :
    av X (fun x ↦ f (x k)) = freq X k false * f false + freq X k true * f true := by
  have e (x : W n) : f (x k) =
      (if x k = false then (1:ℝ) else 0)*f false +
      (if x k = true then (1:ℝ) else 0)*f true := by cases x k <;> simp
  simp_rw [e,av_add,av_scale,av_filter]
  rfl

theorem freq_sum (ne : X.Nonempty) (k : Fin n) : freq X k false + freq X k true = 1 := by
  have h := bool_av X k (fun _ ↦ 1)
  rwa [av_const ne,mul_one,mul_one,eq_comm] at h

def Hbit (X : Cell (Fin n)) (k : Fin n) := av X fun x ↦ -logb 2 (freq X k (x k))

theorem hbit_eq (ne : X.Nonempty) (k : Fin n) (b : Bool) :
    Hbit X k = binary (freq X k b) := by
  have h := freq_sum ne k
  unfold Hbit binary
  rw [bool_av X k (fun b ↦ -logb 2 (freq X k b))]
  cases b
  · rw [show 1-freq X k false = freq X k true by linarith]; ring
  · rw [show 1-freq X k true = freq X k false by linarith]; ring

def live (X : Cell (Fin n)) := univ.filter fun k ↦ ∀ b, 0 < freq X k b

theorem frozen {k : Fin n} (h : k ∉ live X) {x y : W n} (hx : x ∈ X) (hy : y ∈ X) :
    x k = y k := by
  by_contra e
  apply h
  refine mem_filter.mpr ⟨mem_univ _,fun b ↦ ?_⟩
  have : b = x k ∨ b = y k := by revert e; cases b <;> cases x k <;> cases y k <;> simp
  rcases this with rfl|rfl
  · exact freq_pos hx k
  · exact freq_pos hy k

theorem frozen_freq {k : Fin n} {b : Bool} (h : 0 < freq X k b) : ∃ x ∈ X, x k = b := by
  by_contra! no
  have z : X.filter (fun x ↦ x k = b) = ∅ := filter_eq_empty_iff.mpr no
  simp [freq,z] at h

theorem silent (ne : X.Nonempty) {k : Fin n} (h : k ∉ live X) : Hbit X k = 0 := by
  simp only [live,mem_filter,mem_univ,true_and,not_forall] at h
  obtain ⟨b,h⟩ := h
  rw [hbit_eq ne k b,le_antisymm (le_of_not_gt h) (freq0 X k b)]
  simp [binary]

def refLaw (X : Cell (Fin n)) (ne : X.Nonempty) : Product (Fin n) where
  prob k b := if k ∈ live X then freq X k b else 1/2
  pos k b := by
    split
    · next h => exact (mem_filter.mp h).2 b
    · norm_num
  total k := by
    by_cases h : k ∈ live X
    · simp [h,freq_sum ne]
    norm_num [h]

def marg (X : Cell (Fin n)) (D : List (Fin n)) := ∑ k ∈ D.toFinset, Hbit X k

theorem price_marg (ne : X.Nonempty) {D : List (Fin n)} (sub : live X ⊆ D.toFinset) :
    ∑ k ∈ live X, expectLog X (refLaw X ne) k = marg X D := by
  rw [marg,← sum_subset sub (fun k _ h ↦ silent ne h)]
  exact sum_congr rfl fun k hk ↦ by simp [expectLog,refLaw,hk,Hbit]

theorem excess (ne : X.Nonempty) {D : List (Fin n)} (sub : live X ⊆ D.toFinset) :
    bits X ≤ marg X D := by
  have ord : OrderedOn (live X) (fun i ↦ X.filter fun _ ↦ (0:ℕ) = i)
      (fun _ _ ↦ none) := by
    constructor
    · intro i x hx y hy e
      funext k
      by_cases h : k ∈ live X
      · exact e k h
      exact frozen h (mem_filter.mp hx).1 (mem_filter.mp hy).1
    · simp
    intro i j h x hx y hy
    exact (h.ne ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)).elim
  have a := splitPrice X ne (refLaw X ne) (by norm_num : (0:ℝ)<1/2) (by norm_num)
    _ (fun _ ↦ 0) (fun _ _ ↦ none) ord
  rw [price_marg ne sub] at a
  simp [literal,av_const ne] at a
  linarith

namespace Model
variable (M : Model n p) {x : W n}
theorem live_spec (D : List (Fin n)) (B : List (Fin p)) (hx : x ∈ M.X)
    {k : Fin n} (hk : k ∈ live (M.Y D B x)) : k ∈ D ∧ ¬ M.Hit B x k := by
  have a := (mem_filter.mp hk).2 (!x k)
  obtain ⟨y,hy,diff⟩ := frozen_freq a
  have d : y k ≠ x k := by rw [diff]; simp
  obtain ⟨m,e,f⟩ := cell_iff.mp hy
  exact ⟨Classical.byContradiction fun h ↦ d (f _ h),
    fun h ↦ d (M.agreeHit hx m e h).2⟩

theorem live_sub (D : List (Fin n)) (B : List (Fin p)) (hx : x ∈ M.X) :
    live (M.Y D B x) ⊆ D.toFinset :=
  fun _ h ↦ List.mem_toFinset.mpr (M.live_spec D B hx h).1

theorem join_marg (D : List (Fin n)) (B : List (Fin p)) :
    av M.X (fun x ↦ marg (M.Y D B x) D) =
      ∑ k ∈ D.toFinset, marginal M.X (M.tag B) D k := by
  unfold marg
  rw [av_sum]
  exact sum_congr rfl fun k _ ↦ tower M.X (M.tag B) D fun V x ↦ -logb 2 (freq V k (x k))
end Model
end Branching.Program.Paper.ClockProof
