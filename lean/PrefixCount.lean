import PaperRounding

/-! Pick a prefix by averaging over the exact Boolean fiber, and bound the
whole cylinder by injection into the set of remaining strings. -/
noncomputable section
namespace Branching.Program.Paper.Example
open TraceBias Witness Real
open scoped Classical

variable {N r : ℕ}

def key (h : r ≤ N) (x : Bits (Fin N)) : Bits (Fin r) :=
  fun i ↦ x (i.castLE h)

def word (h : r ≤ N) (v : Bits (Fin r)) : Word (Fin N) :=
  (List.finRange r).map (fun i ↦ (i.castLE h,v i))

theorem word_length (h : r ≤ N) (v : Bits (Fin r)) : (word h v).length = r := by
  simp [word]

theorem fits_word (h : r ≤ N) (v : Bits (Fin r)) (x : Bits (Fin N)) :
    Fits x (word h v) ↔ key h x = v := by
  simp [word,Fits,key,funext_iff]

theorem cylinder {s : Finset (Bits (Fin N))} (h : r ≤ N) (v : Bits (Fin r))
    (ok : ∀ x ∈ s, key h x = v) : s.card ≤ 2^(N-r) := by
  let tag : Bits (Fin N) → Bits (Fin (N-r)) :=
    fun x j ↦ x ⟨r+j.val,by omega⟩
  have inj : Set.InjOn tag (s : Set (Bits (Fin N))) := by
    intro x hx y hy eq
    have u := (ok x hx).trans (ok y hy).symm
    funext i
    by_cases e : i.val < r
    · exact congrFun u ⟨i.val,e⟩
    · have a := congrFun eq ⟨i.val-r,by omega⟩
      change x ⟨r+(i.val-r),_⟩ = y ⟨r+(i.val-r),_⟩ at a
      have d : (⟨r+(i.val-r),by omega⟩ : Fin N) = i := Fin.ext (by simp [Nat.add_sub_of_le (le_of_not_gt e)])
      rwa [d] at a
  have z := Finset.card_le_card_of_injOn tag
    (show Set.MapsTo tag (s : Set _) (Finset.univ : Finset (Bits (Fin (N-r)))) from
      fun _ _ ↦ Finset.mem_univ _) inj
  simpa [Bits] using z

theorem heavy (h : r ≤ N) (s : Finset (Bits (Fin N)))
    (den : (2:ℝ)^N/16 ≤ s.card) :
    ∃ (v : Bits (Fin r)) (L : Finset (Bits (Fin N))), L ⊆ s ∧ L.Nonempty ∧
      (∀ x ∈ L, key h x = v) ∧ deficit N L.card ≤ (r:ℝ)+4 := by
  let t := (Finset.univ : Finset (Bits (Fin r)))
  let part (v : Bits (Fin r)) := s.filter (fun x ↦ key h x = v)
  have tot : (s.card:ℝ) = ∑ v ∈ t, ((part v).card:ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_fiberwise
      (show Set.MapsTo (key h) (s : Set _) (t : Set _) from fun _ _ ↦ Finset.mem_univ _)
  have ct : t.card = 2^r := by simp [t,Bits]
  obtain ⟨v,good⟩ : ∃ v, (2:ℝ)^N/16/2^r ≤ (part v).card := by
    by_contra! fail
    have bound := Finset.sum_lt_sum_of_nonempty (s:=t)
      (show t.Nonempty from ⟨fun _ ↦ false,Finset.mem_univ _⟩) (fun i _ ↦ fail i)
    rw [← tot,Finset.sum_const,nsmul_eq_mul,ct] at bound
    push_cast at bound
    rw [mul_div_cancel₀ _ (by positivity)] at bound
    exact (not_lt_of_ge den) bound
  have pos : 0 < ((part v).card : ℝ) := lt_of_lt_of_le (by positivity) good
  refine ⟨v,part v,Finset.filter_subset _ _,Finset.card_pos.mp (by exact_mod_cast pos),
    fun _ hx ↦ (Finset.mem_filter.mp hx).2,?_⟩
  have a := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) good
  rw [show (16:ℝ) = 2^4 by norm_num,logb_div (by positivity) (by positivity),
    logb_div (by positivity) (by positivity),logb_pow,logb_pow,logb_pow,
    logb_self_eq_one (by norm_num : (1:ℝ)<2)] at a
  unfold deficit
  push_cast at a
  linarith

end Branching.Program.Paper.Example
