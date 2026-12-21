import DigitBook

noncomputable section
namespace Branching.Program.Paper.Encoded.HarmonicBound
open Finset Witness TraceBias Real Filter Coding
open scoped Classical Topology

variable {n q w k d r T H E : ℕ} {δ η γ ε : ℝ}

/-- A finite acyclic graph on the prescribed binary expansion. -/
def BinaryAchieved (q n : ℕ) [Fact q.Prime] (δ η γ : ℝ) (exactErrors : Prop) : Prop :=
  let w := Nat.clog 2 q
  let M := n*w
  ∃ (V : Type) (G : Graph (Fin n × Fin w) V) (T : ℕ),
    Finite V ∧ DAG G ∧ (T:ℝ) ≤ δ*M ∧
    (exactErrors → (errors (sylvester q n) Prod.fst binary G T).card = 0) ∧
    ((errors (sylvester q n) Prod.fst binary G T).card:ℝ) ≤ (2:ℝ)^((1-η)*M) ∧
    0 < (pos (sylvester q n)).card ∧
    (2:ℝ)^(-γ*M) ≤ ((correct (sylvester q n) Prod.fst binary G T).card:ℝ) /
      (pos (sylvester q n)).card

theorem realize_digits [Fact q.Prime] {exactErrors : Prop}
    (large : 3 ≤ n) (qp : n < q) (width : Nat.clog 2 q = w)
    (g : onCode (sylvester q n) (digits w) T H E)
    (hp : 0 < H)
    (budget : (T:ℝ) ≤ δ*((n*w:ℕ):ℝ))
    (nil : exactErrors → E = 0)
    (err : (E:ℝ) ≤ (2:ℝ)^((1-η)*((n*w:ℕ):ℝ)))
    (many : (1-γ)*((n*w:ℕ):ℝ) ≤ logb 2 H) :
    BinaryAchieved q n δ η γ exactErrors := by
  obtain ⟨V,G,_,fin,dag,matchH,matchE⟩ := g
  let A := sylvester q n
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have lower := dense A i j (by simp [A,sylvester]) (sylvester_mix (by omega) i j (by simp [i,j]))
  have ps : 0 < (pos A).card := Nat.pos_of_mul_pos_right
    (lt_of_lt_of_le (by positivity) lower)
  unfold BinaryAchieved
  dsimp only
  rw [width]
  refine ⟨V,G,T,fin,dag,budget,fun v ↦ Nat.eq_zero_of_le_zero
    (matchE.trans (nil v).le), (Nat.cast_le.mpr matchE).trans err,ps,?_⟩
  have p := pos_upper A
  rw [ZMod.card,Fintype.card_fin] at p
  have lim := p.trans (Nat.pow_le_pow_left (show q ≤ 2^w by rw [← width]; exact Nat.le_pow_clog (by decide) q) n)
  rw [← pow_mul,mul_comm w] at lim
  let M := n*w
  have up : ((pos A).card:ℝ) ≤ (2:ℝ)^(M:ℝ) := by rw [rpow_natCast]; exact_mod_cast lim
  apply (le_div_iff₀ (Nat.cast_pos.mpr ps)).mpr
  apply (mul_le_mul_of_nonneg_left up (by positivity)).trans
  rw [← rpow_add (by norm_num : (0:ℝ)<2), show -γ*(M:ℝ)+M = (1-γ)*M by ring]
  exact ((le_logb_iff_rpow_le (by norm_num) (Nat.cast_pos.mpr hp)).mp many).trans
    (Nat.cast_le.mpr matchH)

theorem word_width (p : n = 2^d) (lo : n < q) (hi : q ≤ 2*n) : Nat.clog 2 q = d+1 := by
  apply le_antisymm (Nat.clog_le_of_le_pow (show q ≤ 2^(d+1) by rw [pow_succ,← p]; omega))
  by_contra! h
  have a := (Nat.le_pow_clog (by decide : 1<2) q).trans
    (Nat.pow_le_pow_right (by decide) (show Nat.clog 2 q ≤ d by omega))
  exact lo.not_ge (a.trans p.ge)

theorem error_finite [Fact q.Prime] (big : 3 ≤ n) (lo : n < q)
    (room : q ≤ 2^w) (er : r ≤ n-2) :
    onCode (sylvester q n) (digits w) (r*w) (q^(n-r-2)) (q^(n-r)) := by
  obtain ⟨b,h⟩ := fullBook room
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have e : i ≠ j := by simp [i,j]
  have v := leak_on (sylvester q n) b 0 i j e (by simp [sylvester])
    (sylvester_mix (by omega) i j e) (r:=r) (by simpa using er)
  simpa only [h,Fintype.card_fin,ZMod.card] using v

end Branching.Program.Paper.Encoded.HarmonicBound
end
