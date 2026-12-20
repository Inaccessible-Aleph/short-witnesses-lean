import FixedStep

noncomputable section
namespace Branching.Program.Paper.ClockProof.Model
open Finset Real Ordered History
open scoped Classical
variable {n p i : ℕ} (M : Model n p)

theorem cell_insert (D : Finset (Fin n)) (B : List (Fin p)) {k : Fin n} (hk : k ∈ D)
    (x : W n) : M.Y D.toList B x = M.Y (k::(D.erase k).toList) B x := by
  ext y
  simp only [Y,cell,mem_filter,Finset.mem_toList,List.mem_cons,Finset.mem_erase]
  constructor
  · rintro ⟨a,b,c⟩
    refine ⟨a,b,fun i h ↦ c i ?_⟩
    by_contra u
    exact h (or_iff_not_imp_left.mpr (fun v ↦ ⟨v,u⟩))
  · rintro ⟨a,b,c⟩
    refine ⟨a,b,fun i h ↦ c i ?_⟩
    rintro (rfl|⟨_,u⟩)
    · exact h hk
    exact h u

theorem chain_bit (D : Finset (Fin n)) (B : List (Fin p)) {k : Fin n} (hk : k ∈ D) :
    marginal M.X (M.tag B) D.toList k =
      M.raw D.toList B - M.raw (D.erase k).toList B := by
  have v := chain M.X (M.tag B) (D.erase k).toList k (by simp)
  have t (x) : cell M.X (M.tag B) D.toList x =
      cell M.X (M.tag B) (k::(D.erase k).toList) x := M.cell_insert D B hk x
  have e : information M.X (M.tag B) D.toList -
      information M.X (M.tag B) (D.erase k).toList = marginal M.X (M.tag B) D.toList k := by
    unfold information marginal
    simp_rw [t]
    exact v
  exact e.symm

theorem drops (D : Finset (Fin n)) (s : ℝ) :
    M.clockSum D.toList s =
    D.card*M.clockH D.toList s - ∑ k ∈ D, M.clockH (D.erase k).toList s := by
  unfold clockSum clockH
  rw [← liftSum,← times,← minus]
  apply eqE
  intro B _
  rw [sumH,M.join_marg,toList_toFinset]
  refine (sum_congr rfl (fun k hk ↦ M.chain_bit D B hk)).trans ?_
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul]

theorem layer_diff (hi : i < M.U.card) (s : ℝ) :
    M.layerL (i+1) s = ((i+1:ℕ):ℝ)*(M.layerH (i+1) s-M.layerH i s) := by
  let f (D : Finset (Fin n)) := M.clockH D.toList s
  have e : M.layerL (i+1) s = av (powersetCard (i+1) M.U) (fun D ↦
      ((i+1:ℕ):ℝ)*f D - ∑ k ∈ D, f (D.erase k)) := by
    apply av_eq
    intro D hd
    rw [M.drops,(mem_powersetCard.mp hd).2]
  rw [e,av_sub,av_mul,Fixed.deletion M.U i hi f,mul_sub]
  rfl

theorem layer_identity (lo : 0 < i) (hi : i < M.U.card) (s : ℝ) :
    M.layerG (i+1) s = i*(M.layerF (i+1) s-M.layerF i s) := by
  unfold layerG layerF
  rw [M.layer_diff hi,Nat.cast_succ]
  field_simp
  ring

end Branching.Program.Paper.ClockProof.Model
end
