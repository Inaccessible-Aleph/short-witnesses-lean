import LinearCount
import WitnessTimeBounds

noncomputable section
namespace Branching.Program.LinearSlice
open Family Family.Formula Family.Canonical TraceBias Witness Real Filter
open scoped Classical
variable {N : ℕ}

theorem simple (hn : 4096 ≤ N/5) (b : Bool) :
    ∃ (Q : Type) (_inst : Fintype Q) (G : Graph (Fin N) Q) (ρ : Q → ℕ),
      (∀ a l d, G.edge a l d → ρ d < ρ a) ∧ Fintype.card Q ≤ (N/5)*(8192*N^6)+2 ∧
      (∀ x, G.Accepts x ↔ quartic N x = b) ∧ (fiber N b).Nonempty ∧
      (2:ℝ)^(-((N:ℝ)/5)) < ((Time.quick G b N).card:ℝ)/(fiber N b).card := by
  cases b with
  | false =>
    obtain ⟨Q,fq,G,ρ,d,size,eq,ne,low⟩ := ZeroSlice.finite_zero hn
    have f : 32*N^4 ≤ (N/5)*(8192*N^6)+2 := by
      have k : N^4 ≤ N^6 := Nat.pow_le_pow_right (by omega) (by decide)
      have t := Nat.le_mul_of_pos_left (8192*N^6) (show 0 < N/5 by omega)
      omega
    refine ⟨Q,fq,G,ρ,d,size.trans f,eq,ne,low.trans_le ?_⟩
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro x hx
    simp only [Time.quick,events,Finset.mem_filter,Finset.mem_univ,true_and] at hx ⊢
    obtain ⟨ok,w,path,f,l⟩ := hx
    exact ⟨ok,w,path,f,l.trans (Nat.div_le_self _ _)⟩
  | true =>
    obtain ⟨Q,fq,G,ρ,d,size,eq,ne,h⟩ := one hn
    refine ⟨Q,fq,G,ρ,d,size,eq,ne,?_⟩
    have strict : (fiber N true).card < (Time.quick G true N).card * 2^(N/5) := by
      have t := Finset.card_pos.mpr ne
      omega
    have fr : ((N/5:ℕ):ℝ) ≤ (N:ℝ)/5 := by
      apply (le_div_iff₀ (by norm_num : (0:ℝ)<5)).mpr
      exact_mod_cast Nat.div_mul_le_self N 5
    apply lt_of_le_of_lt (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (neg_le_neg fr))
    apply (lt_div_iff₀ (by exact_mod_cast Finset.card_pos.mpr ne : (0:ℝ)<(fiber N true).card)).mpr
    rw [rpow_neg (by norm_num : (0:ℝ)≤2),rpow_natCast,inv_mul_eq_div]
    exact (div_lt_iff₀ (by positivity)).mpr (by exact_mod_cast strict)

theorem endpoint {u c : ℝ} (hc : 1/5 ≤ c) (hn : 4096 ≤ N/5) (hu : (N:ℝ) < u) (b : Bool) :
    ∃ (Q : Type) (_inst : Fintype Q) (G : Graph (Fin N) Q) (ρ : Q → ℕ),
      (∀ a l d, G.edge a l d → ρ d < ρ a) ∧ Fintype.card Q ≤ (N/5)*(8192*N^6) + 2 ∧
      (∀ x, G.Accepts x ↔ quartic N x = b) ∧ (fiber N b).Nonempty ∧
      (2:ℝ)^(-(c*N)) < ((Time.exceptions G b u).card:ℝ) / (fiber N b).card := by
  obtain ⟨Q,fq,G,ρ,d,size,eq,ne,l⟩ := simple hn b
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
  refine ⟨Q,fq,G,ρ,d,size,eq,ne,?_⟩
  have fr : (N:ℝ)/5 ≤ c*N := by
    linarith [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) N)]
  apply lt_of_le_of_lt (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (neg_le_neg fr))
  exact l.trans_le (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card sub))
    (by positivity))

theorem unit_vector_threshold {c : ℝ} (hc : 1/5 ≤ c) :
    ∀ᶠ n : ℕ in atTop, ∀ b : Bool,
      ∃ (Q : Type) (_fq : Fintype Q) (G : Graph (Fin n) Q) (ρ : Q → ℕ),
        (∀ a l d, G.edge a l d → ρ d < ρ a) ∧ Fintype.card Q ≤ (n/5)*(8192*n^6) + 2 ∧
        (∀ x, G.Accepts x ↔ quartic n x = b) ∧ (fiber n b).Nonempty ∧
        (2:ℝ)^(-(c*n)) <
          WitnessEvents.count (fun x ↦ quartic n x = b ∧
            ¬ (G.Accepts x ∧ ∀ w, G.Walk G.source w G.sink → Fits x w →
              (n:ℝ)*(√(log (log n)) / log (log (log n)))/2^47 ≤ (w.length:ℝ))) /
          WitnessEvents.count (fun x ↦ quartic n x = b) := by
  filter_upwards [eventually_ge_atTop 20480,
    (SuperlinearTime.limit.comp tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop 140737488355328)]
    with n hn high
  intro b
  have a : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have u : (n:ℝ) < SuperlinearTime.atRate SuperlinearTime.ll n := (lt_div_iff₀ (by norm_num : (0:ℝ)<140737488355328)).mpr
    (mul_lt_mul_of_pos_left high a)
  rw [show (2:ℝ)^47 = 140737488355328 by norm_num]
  exact endpoint hc (by omega) u b
end Branching.Program.LinearSlice
end
