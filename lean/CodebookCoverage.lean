import VolumeGrowth

/-! Optimal coverage for the actual quadratic at the stated bit budget. -/
noncomputable section
namespace Branching.Program.Encoded.Optimum
open Finset Witness TraceBias Coding Reconstruction HarmonicBound HarmonicBound.Separation
open scoped Classical
set_option maxHeartbeats 1500000

theorem codebook {n q w : ℕ} [Fact q.Prime] (start : 2 ≤ n) (prime : n < q)
    (enc : ZMod q → Fin w → Bool) (inj : Function.Injective enc) (T : ℕ) :
    let A := sylvester q n
    let S := certified A enc inj T
    let c := cost enc inj
    let L := volume c (n-2) T (2*w)
    let U := n*q*volume c (n-1) T 0
    L ≤ S.card ∧ S.card ≤ U ∧
    (∃ (V : Type) (G : Graph (Fin n × Fin w) V), Finite V ∧ DAG G ∧
      (errors A Prod.fst (coded enc) G T).card = 0 ∧ correct A Prod.fst (coded enc) G T = S) ∧
    (∀ (V : Type) (G : Graph (Fin n × Fin w) V),
      (errors A Prod.fst (coded enc) G T).card = 0 → correct A Prod.fst (coded enc) G T ⊆ S) ∧
    (∀ b, (n-2)*c b + 2*w ≤ T → 1 ≤ L ∧ U ≤ 2^((3+4*w)*w)*L) ∧
    (∀ b u, 1 ≤ u → 4*u ≤ n → n*w + u*(n*c b) ≤ u*T → 1 ≤ L ∧ U ≤ 2^((3+8*u)*w)*L) := by
  intro A S c L U
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have ne : i ≠ j := by intro h; have e := congrArg Fin.val h; simp [i,j] at e
  have opt := optimalVolume A enc inj T i j ne (by simp [A,sylvester])
    (sylvester_mix (by omega : 2 < q))
  simp only [Fintype.card_fin,ZMod.card] at opt
  have n₁ : n-2+1=n-1 := by omega
  have n₂ : n-2+2=n := by omega
  have size : n-2+2 ≤ Fintype.card (ZMod q) := by rw [ZMod.card]; omega
  have width : Fintype.card (ZMod q) ≤ 2^w := by
    simpa [Fintype.card_fun] using Fintype.card_le_of_injective enc inj
  have live (b : ZMod q) (room : (n-2)*c b + 2*w ≤ T) : 1 ≤ L := by
    apply card_pos.mpr
    refine ⟨fun _ ↦ b,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using room
  refine ⟨opt.1,opt.2.1,opt.2.2.1,opt.2.2.2,?_,?_⟩
  · intro b room
    refine ⟨live b room,?_⟩
    simpa only [n₁,n₂,ZMod.card] using nearMinimum c b (n-2) T w room size width
  · intro b u pos many budget
    refine ⟨live b ?_,?_⟩
    · apply Nat.le_of_mul_le_mul_left _ pos
      have h := Nat.mul_le_mul_right w many
      have g := Nat.mul_le_mul_left u (Nat.mul_le_mul_right (c b) (Nat.sub_le n 2))
      nlinarith only [h,g,budget,Nat.zero_le (u*w)]
    have room : (n-2+2)*w + u*((n-2+2)*c b) ≤ u*T := by rw [n₂]; exact budget
    simpa only [n₁,n₂,ZMod.card] using linearSlack c b (n-2) T w u pos (by omega)
      room size width

end Branching.Program.Encoded.Optimum
end
