import ZeroSlice
import UnitTail

/- Referee test of Proposition 6. The compiler steps below are adapted from
   ZeroSlice.boundary in the supplied anonymous artifact. Only the eventual
   density invocation is replaced, using both signs of Fast.finite_unit. -/
noncomputable section
namespace Branching.Program.Paper.ZeroSlice
open Family Family.Formula Family.Canonical Example Witness TraceBias Real Filter
open scoped Classical
attribute [local instance] Canonical.irr Canonical.charTwo
variable {N : ℕ}
theorem finite_zero (big : 4096 ≤ N/5) :
    ∃ (Q : Type) (_inst : Fintype Q) (G : Graph (Fin N) Q) (ρ : Q → ℕ),
      (∀ a l d, G.edge a l d → ρ d < ρ a) ∧ Fintype.card Q ≤ 32*N^4 ∧
      (∀ x, G.Accepts x ↔ quartic N x = false) ∧ (fiber N false).Nonempty ∧
      (2:ℝ)^(-((N:ℝ)/5)) <
        ((events (fun x ↦ quartic N x = false ∧ G.Short (N/5) x)).card:ℝ) /
          (fiber N false).card := by
  have hn : 20480 ≤ N := by omega
  obtain ⟨irow,_,hh⟩ := Fast.finite_unit big
  have inhabited (b : Bool) : (fiber N b).Nonempty := by
    obtain ⟨_,_,_,_,_,_,_,_,h,_⟩ := hh b
    exact h
  let l := gates (Canonical.table N)
  let i : Fin N := ⟨0,by omega⟩
  let c := compile (zeros N) i l
  let G := graph c false
  have iden (x : Bits (Fin N)) : G.Accepts x ↔ quartic N x = false := by
    rw [(quartic_degree big).1 x]
    apply (computes x false (zeros N) i l).trans
    exact or_iff_right_of_imp (fun z ↦ ((quartic_degree big).1 x).symm.trans (vanish big z))
  refine ⟨Node c,inferInstance,G,rank,fun _ _ _ e ↦ dag e,?_,iden,(inhabited false),?_⟩
  · have ll : l.length ≤ N^4 := gate_bound _
    have nn : N ≤ N^4 := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < N)
        (by decide : 1 ≤ 4)
    have wl := length (N:=N)
    apply (program_size (zeros N) i l).trans
    omega
  · let E := events (fun x ↦ quartic N x = false ∧ G.Short (N/5) x)
    have lower : 2^N ≤ E.card * 2^(N/5) := by
      apply cover
      intro x z
      have short := quick x false (zeros N) i l z
      rw [length] at short
      simpa only [E,events,Finset.mem_filter,Finset.mem_univ,true_and] using And.intro (vanish big z) short
    have strict : (fiber N false).card < 2^N := by
      obtain ⟨x,hx⟩ := (inhabited true)
      have ne : x ∉ fiber N false := by simp [in_fiber.mp hx,in_fiber]
      have lt := Finset.card_lt_card (Finset.ssubset_iff_of_subset (Finset.subset_univ (fiber N false)) |>.mpr ⟨x,Finset.mem_univ _,ne⟩)
      simpa [Bits] using lt
    have fr : ((N/5:ℕ):ℝ) ≤ (N:ℝ)/5 := by
      apply (le_div_iff₀ (by norm_num : (0:ℝ)<5)).mpr
      exact_mod_cast Nat.div_mul_le_self N 5
    apply lt_of_le_of_lt (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (neg_le_neg fr))
    apply (lt_div_iff₀ (by exact_mod_cast Finset.card_pos.mpr (inhabited false) :
      (0:ℝ) < (fiber N false).card)).mpr
    rw [rpow_neg (by norm_num : (0:ℝ) ≤ 2),rpow_natCast,inv_mul_eq_div]
    exact (div_lt_iff₀ (by positivity)).mpr (by exact_mod_cast strict.trans_le lower)

#print axioms finite_zero
end Branching.Program.Paper.ZeroSlice
end
