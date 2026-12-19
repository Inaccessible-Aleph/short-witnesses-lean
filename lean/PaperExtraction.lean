import PaperDifferences

noncomputable section
namespace Branching.Program.Paper.ClockProof
open Finset Real Ordered History
open scoped Classical

namespace Model
variable {n p : ℕ} (M : Model n p) {t w δ s : ℝ}

theorem class_count (B : List (Fin p)) (ht : 0 ≤ t) (hu : t ≤ 1) :
    E t M.U.toList (fun D ↦ av M.X (M.massAt t B D)) ≤
    1 + ∑ j ∈ M.J t, (M.U.card.choose j:ℝ) * t^j * M.probability B j := by
  have a := monoE ht hu M.U.toList fun D hd ↦
    av_le (X:=M.X) fun x hx ↦ M.mass_cap hx B t D hd
  simp only [av_add,av_const M.ne,av_sum,plus,con,liftSum,eav,M.per_mean] at a
  rw [eav]
  apply a.trans_eq
  congr 1
  apply sum_congr rfl
  intro j hj
  have h := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hj).1)
  have z : (M.U.card.choose j:ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos h).ne'
  rw [probability,av_mul,av_mul]
  field_simp

def rate (w : ℝ) := Real.log 2*w/2
def lower (w : ℝ) := rate w/(4*(4/rate w))

theorem extraction (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : t ≤ 1) (hd : 0 < δ)
    (m : 0 < M.size t) (hw : 0 < w)
    (large : 8 ≤ M.size t*w) (big : 4 ≤ rate w*M.size t)
    (many : 16 ≤ δ^2*p*w)
    (endtime : 2*exp (-s) ≤ δ) (ent : w ≤ M.F s t) :
    ∃ (B : List (Fin p)) (j : ℕ), (B.toFinset.card:ℝ) ≤ δ*p ∧
      j ≤ M.U.card ∧ lower w*M.size t ≤ j ∧ (j:ℝ) ≤ 2*M.size t ∧
      exp (-(4/rate w)*j) ≤ M.probability B j := by
  obtain ⟨B,b,low⟩ := M.truncate hs ht hu hd m large many endtime ent
  have a := (M.cutoff_jensen ht hu B low).trans (M.class_count B ht hu)
  have l := Real.log_pos (show (1:ℝ)<2 by norm_num)
  have r : 0 < rate w := by unfold rate; positivity
  have le (j) (hj : j ∈ M.J t) : j ≤ M.U.card :=
    Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hj).1)
  have h := Disclosure.distance (u:=M.U.card) ht r big (M.J t) (M.probability B)
    (fun _ h ↦ (mem_filter.mp h).2) (fun j h ↦ M.prob_cap B (le j h))
    (by rw [sub_le_iff_le_add,add_comm]; exact a)
  obtain ⟨j,hj,c,d,e⟩ := h
  exact ⟨B,j,b,le j hj,c,d,e⟩

end Model
end Branching.Program.Paper.ClockProof
