import DAGChoice
import NineRows
import UnitTail

noncomputable section
namespace Branching.Program.Paper.Nine
open TraceBias Family Family.Formula Family.Canonical Witness Real Filter UnitRow
open scoped Classical
attribute [local instance] Canonical.irr Canonical.charTwo

variable {N : ℕ}

/-- One silent choice between nine exact programs suffices for both targets. -/
theorem finite (hn : 4096 ≤ N/5) (b : Bool) :
    ∃ (Q : Type) (_inst : Fintype Q) (G : Graph (Fin N) Q) (ρ : Q → ℕ),
      (∀ a l d, G.edge a l d → ρ d < ρ a) ∧ Fintype.card Q ≤ 73728*N^6 + 2 ∧
      (∀ x, G.Accepts x ↔ quartic N x = b) ∧
      2^N < (Time.quick G b N).card * 2^(N/5) := by
  let : _root_.Finite (Fast.R N) :=
    Finite.of_injective (Canonical.ordered N).equivFun (Canonical.ordered N).equivFun.injective
  let := Fintype.ofFinite (Fast.R N)
  obtain ⟨s,sz,ok⟩ := nine hn
  let Q := fun i : ↥s ↦ Fast.Node (Fast.program i.val b)
  let G : ∀ i, Graph (Fin N) (Q i) := fun i ↦ Fast.graph (Fast.program i.val b) b
  obtain ⟨r,dag⟩ := ChoiceDAG.acyclic G (fun _ ↦ Fast.rank) (fun _ _ _ _ e ↦ Fast.dag e)
  let H := ChoiceDAG.union G
  have iden (x : Bits (Fin N)) : H.Accepts x ↔ quartic N x = b := by
    unfold H
    rw [ChoiceDAG.correct]
    constructor
    · rintro ⟨i,h⟩
      exact (Fast.exact_iff hn (ok i i.property).1 b x).mp h
    · intro e
      obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
      exact ⟨⟨i,hi⟩,(Fast.exact_iff hn (ok i hi).1 b x).mpr e⟩
  refine ⟨ChoiceDAG.State Q,inferInstance,H,r,dag,?_,iden,?_⟩
  · have le := ChoiceDAG.capacity (Q:=Q) (s:=8192*N^6) (fun i ↦ Fast.size (by omega) i.val b)
    rw [Fintype.card_coe,sz] at le
    omega
  · apply many sz ok
    intro i hi x hx
    have sh : H.Short N x := ChoiceDAG.short G ⟨i,hi⟩ (Fast.short hn (ok i hi).1 b x hx)
    simpa only [Time.quick,events,Finset.mem_filter,Finset.mem_univ,true_and] using
      And.intro hx.2 sh

theorem endpoint {u c : ℝ} (hc : 1/5 ≤ c) (hn : 4096 ≤ N/5) (hu : (N:ℝ) < u) (b : Bool) :
    ∃ (Q : Type) (_inst : Fintype Q) (G : Graph (Fin N) Q) (ρ : Q → ℕ),
      (∀ a l d, G.edge a l d → ρ d < ρ a) ∧ Fintype.card Q ≤ 73728*N^6 + 2 ∧
      (∀ x, G.Accepts x ↔ quartic N x = b) ∧ (fiber N b).Nonempty ∧
      (2:ℝ)^(-(c*N)) < ((Time.exceptions G b u).card:ℝ) / (fiber N b).card := by
  obtain ⟨Q,fq,G,ρ,d,size,eq,l⟩ := finite hn b
  let E := Time.exceptions G b u
  have sub : Time.quick G b N ⊆ E := by
    intro x hx
    simp only [Time.quick,events,Finset.mem_filter,Finset.mem_univ,true_and] at hx
    obtain ⟨ok,w,path,f,le⟩ := hx
    have bad : ¬ (G.Accepts x ∧ ∀ v, G.Walk G.source v G.sink → Fits x v →
        u ≤ (v.length:ℝ)) := fun h ↦ (not_le_of_gt hu)
      ((h.2 w path f).trans (Nat.cast_le.mpr le))
    simpa only [E,Time.exceptions,events,Finset.mem_filter,Finset.mem_univ,true_and] using
      And.intro ok bad
  have low := l.trans_le (Nat.mul_le_mul_right _ (Finset.card_le_card sub))
  have ne : (fiber N b).Nonempty := by
    have e : E.Nonempty := Finset.card_pos.mp (Nat.pos_of_mul_pos_right (by
      exact lt_of_le_of_lt (Nat.zero_le _) low))
    obtain ⟨x,hx⟩ := e
    simp only [E,Time.exceptions,events,Finset.mem_filter,Finset.mem_univ,true_and] at hx
    exact ⟨x,in_fiber.mpr hx.1⟩
  have upper : (fiber N b).card ≤ 2^N := by
    simpa [Bits] using Finset.card_le_univ (fiber N b)
  refine ⟨Q,fq,G,ρ,d,size,eq,ne,?_⟩
  have fr : ((N/5:ℕ):ℝ) ≤ c*N := by
    have : ((N/5:ℕ):ℝ)*5 ≤ N := by exact_mod_cast Nat.div_mul_le_self N 5
    linarith [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) N)]
  apply lt_of_le_of_lt (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (neg_le_neg fr))
  apply (lt_div_iff₀ (by exact_mod_cast Finset.card_pos.mpr ne : (0:ℝ)<(fiber N b).card)).mpr
  rw [rpow_neg (by norm_num : (0:ℝ)≤2),rpow_natCast,inv_mul_eq_div]
  exact (div_lt_iff₀ (by positivity)).mpr (by exact_mod_cast upper.trans_lt low)

end Branching.Program.Paper.Nine
end
