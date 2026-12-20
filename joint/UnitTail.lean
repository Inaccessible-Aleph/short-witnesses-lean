import UnitVector
import JointTime

/-! The unit-row example rules out a linear exponent above one fifth. -/
noncomputable section
namespace Branching.Program.Paper.Fast
open Family Family.Formula Family.Canonical TraceBias Witness Real Filter Time Joint
open scoped Classical

variable {N : ℕ}

private theorem fiber_lower (b : Bool) (L : Finset (Bits (Fin N)))
    (many : 2^N ≤ L.card * 2^(N/5+3)) (good : ∀ x ∈ L, quartic N x = b)
    (E : Finset (Bits (Fin N))) (sub : L ⊆ E) :
    (fiber N b).Nonempty ∧
    (2:ℝ)^(-((N/5:ℕ):ℝ)-3) ≤ (E.card:ℝ) / (fiber N b).card := by
  have lp : L.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.card_empty,zero_mul] at many
    exact (not_le_of_gt (by positivity)) many
  obtain ⟨a,ha⟩ := lp
  have ne : (fiber N b).Nonempty := ⟨a,in_fiber.mpr (good a ha)⟩
  have size : (fiber N b).card ≤ 2^N := by
    simpa [Bits] using Finset.card_le_univ (fiber N b)
  have bound := size.trans (many.trans (Nat.mul_le_mul_right _ (Finset.card_le_card sub)))
  refine ⟨ne,(le_div_iff₀ (by exact_mod_cast Finset.card_pos.mpr ne :
    (0:ℝ) < (fiber N b).card)).mpr ?_⟩
  rw [show -((N/5:ℕ):ℝ)-3 = -((N/5+3:ℕ):ℝ) by push_cast; ring,
    rpow_neg (by norm_num : (0:ℝ) ≤ 2),rpow_natCast,inv_mul_eq_div]
  exact (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast bound)

theorem fraction {u : ℝ} (large : (N:ℝ) < u) {Q : Type} (G : Graph (Fin N) Q)
    (b : Bool) (L : Finset (Bits (Fin N))) (many : 2^N ≤ L.card * 2^(N/5+3))
    (fast : ∀ x ∈ L, quartic N x = b ∧ G.Short N x) :
    (fiber N b).Nonempty ∧
    (2:ℝ)^(-((N/5:ℕ):ℝ)-3) ≤
      ((exceptions G b u).card:ℝ) / (fiber N b).card := by
  apply fiber_lower b L many (fun x hx ↦ (fast x hx).1)
  intro x hx
  obtain ⟨ok,w,path,f,le⟩ := fast x hx
  have bad : ¬ (G.Accepts x ∧ ∀ v, G.Walk G.source v G.sink → Fits x v →
      u ≤ (v.length:ℝ)) := fun h ↦ (not_le_of_gt large)
    ((h.2 w path f).trans (Nat.cast_le.mpr le))
  simpa only [exceptions,events,Finset.mem_filter,Finset.mem_univ,true_and] using
    And.intro ok bad

/-- Proposition 6 at the finite threshold, measured on the positive fiber. -/
theorem finite_unit (hn : 4096 ≤ N/5) :
    ∃ i ∈ left N, ∀ b : Bool,
      ∃ (Q : Type) (_inst : Fintype Q) (G : Graph (Fin N) Q) (ρ : Q → ℕ),
        (∀ a l d, G.edge a l d → ρ d < ρ a) ∧ Fintype.card Q ≤ 8192*N^6 ∧
        (∀ x, G.Accepts x ↔ quartic N x = b) ∧
        (∀ x, UnitRow.target i b x → G.Short N x) ∧ (fiber N b).Nonempty ∧
        (2:ℝ)^(-((N/5:ℕ):ℝ)-3) ≤ ((quick G b N).card:ℝ) / (fiber N b).card := by
  obtain ⟨i,hi,all⟩ := exact_dag hn
  refine ⟨i,hi,fun b ↦ ?_⟩
  obtain ⟨Q,fq,G,ρ,d,size,eq,sh,many⟩ := all b
  refine ⟨Q,fq,G,ρ,d,size,eq,sh,?_⟩
  apply fiber_lower b _ many (fun _ hx ↦ (Finset.mem_filter.mp hx).2.2)
  intro x hx
  have y := (Finset.mem_filter.mp hx).2
  simpa only [quick,events,Finset.mem_filter,Finset.mem_univ,true_and] using
    And.intro y.2 (sh x y)

theorem unit_vector {rateFn : ℝ → ℝ} (g : Tendsto rateFn atTop atTop) :
    ∀ᶠ n : ℕ in atTop, ∀ b : Bool,
      ∃ (Q : Type) (_inst : Fintype Q) (G : Graph (Fin n) Q) (ρ : Q → ℕ),
        (∀ a l d, G.edge a l d → ρ d < ρ a) ∧ Fintype.card Q ≤ 8192*n^6 ∧
        (∀ x, G.Accepts x ↔ quartic n x = b) ∧ (fiber n b).Nonempty ∧
        (2:ℝ)^(-((n/5:ℕ):ℝ)-3) ≤
          ((exceptions G b (atRate rateFn n)).card:ℝ) / (fiber n b).card := by
  filter_upwards [eventually_ge_atTop 20480,
    (g.comp tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop 4194304)]
    with n hn high
  intro b
  obtain ⟨i,_,all⟩ := exact_dag (N:=n) (by omega)
  obtain ⟨Q,fq,G,ρ,d,size,eq,sh,many⟩ := all b
  have a : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have u : (n:ℝ) < atRate rateFn n := (lt_div_iff₀ (by norm_num : (0:ℝ)<4194304)).mpr
    (mul_lt_mul_of_pos_left high a)
  exact ⟨Q,fq,G,ρ,d,size,eq,fraction u G b _ many (fun x hx ↦
    let q := (Finset.mem_filter.mp hx).2
    ⟨q.2,sh x q⟩)⟩

theorem linear_obstruction {c : ℝ} (hc : 1/5 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ b : Bool,
      ∃ (Q : Type) (_inst : Fintype Q) (G : Graph (Fin n) Q) (ρ : Q → ℕ),
        (∀ a l d, G.edge a l d → ρ d < ρ a) ∧ Fintype.card Q ≤ 8192*n^6 ∧
        (∀ x, G.Accepts x ↔ quartic n x = b) ∧ (fiber n b).Nonempty ∧
        (2:ℝ)^(-(c*n)) <
          ((exceptions G b (atRate pace n)).card:ℝ) / (fiber n b).card := by
  filter_upwards [unit_vector Joint.limit,
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (3/(c-1/5)))]
    with n th hn
  intro b
  obtain ⟨Q,fq,G,ρ,d,size,eq,ne,lower⟩ := th b
  refine ⟨Q,fq,G,ρ,d,size,eq,ne,lt_of_lt_of_le ?_ lower⟩
  apply rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2)
  have p := (div_lt_iff₀ (sub_pos.mpr hc)).mp hn
  have q : ((n/5:ℕ):ℝ)*5 ≤ n := by exact_mod_cast Nat.div_mul_le_self n 5
  linarith

end Branching.Program.Paper.Fast
end
