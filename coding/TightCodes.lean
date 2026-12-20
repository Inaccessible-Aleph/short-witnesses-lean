import Attainment

/-! Matching rates, including the half-bit-budget endpoint. -/
noncomputable section
namespace Branching.Program.Paper.Encoded.Coding
open Finset Witness TraceBias Real Filter
open scoped Classical Topology

variable {n q m k t : ℕ} {δ a η : ℝ}

theorem exact_window [Fact q.Prime] (h : Window δ a n q t m k)
    (scale : 2 ≤ a*n) :
    Achieved q n δ η (1-Hbits δ+5*a) True := by
  obtain ⟨b⟩ := reserve (K:=ZMod q) (m:=m) (t:=t) (by rw [ZMod.card]; exact h.lo)
    (by rw [ZMod.card]; exact h.room) k
  have big := h.big
  have nq := h.nq
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have e : i ≠ j := by simp [i,j]
  have v := sound (sylvester q n) b i j e (by simp [sylvester]) (sylvester_mix (by omega) i j e)
  have w : Fintype.card (Slots t m) = t+m := by simp [Slots]
  rw [Fintype.card_fin,w,layer_card] at v
  exact convert h w v (pow_pos (Nat.choose_pos h.km) _) h.time (fun _ ↦ rfl)
    (by simp; positivity) (layer_log h scale)

theorem error_window [Fact q.Prime] (h : Window δ a n q t m k)
    (scale : 3 ≤ a*n) (s : (3:ℝ) ≤ a*((t:ℝ)+m))
    (ep : 0 < η) (small : 3 ≤ (1-η)*n) :
    Achieved q n δ η (η+5*a) False := by
  let r := ⌈η*n⌉₊
  have big := h.big
  have nq := h.nq
  have u : (r:ℝ) < η*n+1 := Nat.ceil_lt_add_one (by positivity)
  have er : r ≤ n-2 := by
    have l : (r:ℝ)+2 ≤ n := by linarith
    have j : r+2 ≤ n := by exact_mod_cast l
    omega
  obtain ⟨b⟩ := reserve (K:=ZMod q) (m:=m) (t:=t) (by rw [ZMod.card]; exact h.lo)
    (by rw [ZMod.card]; exact h.room) 0
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have e : i ≠ j := by simp [i,j]
  have v := leak (sylvester q n) b ⟨∅,by simp⟩ i j e
    (by simp [sylvester]) (sylvester_mix (by omega) i j e)
    (r:=r) (by simpa using er)
  have w : Fintype.card (Slots t m) = t+m := by simp [Slots]
  rw [Fintype.card_fin,ZMod.card] at v
  have cost : ((n*(t+0):ℕ):ℝ) ≤ δ*((n*(t+m):ℕ):ℝ) :=
    (Nat.cast_le.mpr ((Nat.mul_le_mul_left n (by omega : t+0 ≤ t+k)).trans
      (Nat.le_add_right _ _))).trans h.time
  exact convert h w v (pow_pos h.prime.pos _) cost (fun e ↦ e.elim)
    (error_log h er (Nat.le_ceil _)) (leak_log h scale s er u)

theorem Hnonneg (dl : 0 < δ) (du : δ ≤ 1/2) : 0 ≤ Hbits δ := by
  have p : 0 < 1-δ := by linarith
  have u : δ/(1-δ) ≤ 1 := (div_le_iff₀ p).mpr (by linarith)
  have a : 0 < δ/(1-δ) := by positivity
  exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos dl.le
    (show logb 2 (δ/(1-δ)) ≤ 0 from div_nonpos_of_nonpos_of_nonneg
      (log_nonpos a.le u) (log_nonneg (by norm_num)))).trans
      (logb_nonneg (by norm_num) (by linarith)))

/-- Both obstructions on unbounded genuine BJS parameters. The codes may
    differ between the two examples. The graph size is unrestricted. -/
theorem tight (δ η ε : ℝ) (dl : 0 < δ) (du : δ ≤ 1/2) (hp : 0 < η)
    (ep : 0 < ε) (N : ℕ) :
    ∃ (n q : ℕ) (_prime : Fact q.Prime), N ≤ n ∧ 3 ≤ n ∧
    (∃ d : ℕ, n = 2^d) ∧ n < q ∧ q < 2*n ∧
    Achieved q n δ η (1-Hbits δ+ε) True ∧
    Achieved q n δ η (min (1-Hbits δ) η + ε) (1-Hbits δ ≤ η) := by
  let a := ε/5
  have ap : 0 < a := by unfold a; positivity
  obtain ⟨u,scale⟩ := eventually_atTop.mp (eventual_cost (c:=3) ap)
  obtain ⟨v,limit⟩ : ∃ v : ℕ, ∀ j ≥ v, η < 1-Hbits δ → 3 ≤ (1-η)*(j:ℝ) := by
    by_cases hy : η < 1-Hbits δ
    · have e : 0 < 1-η := by linarith [Hnonneg dl du]
      obtain ⟨v,h⟩ := eventually_atTop.mp (eventual_cost (c:=3) e)
      exact ⟨v,fun j hj _ ↦ h j hj⟩
    · exact ⟨0,fun _ _ y ↦ (hy y).elim⟩
  obtain ⟨n,q,t,m,k,hn,h⟩ := windows dl du ap (N+u+v+2^u)
  have pw : 0 < 2^u := by positivity
  let : Fact q.Prime := ⟨h.prime⟩
  have un : u ≤ n := by omega
  have sw : u ≤ t+m := by
    by_contra! z
    have e := Nat.pow_lt_pow_right (by decide : 1 < 2) (show t+m-1 < u by omega)
    rw [← h.pow] at e
    omega
  have sn := scale n un
  have ex := exact_window (η:=η) h (by linarith)
  rw [show 5*a = ε by unfold a; ring] at ex
  refine ⟨n,q,inferInstance,by omega,h.big,⟨_,h.pow⟩,h.nq,h.hi,ex,?_⟩
  by_cases z : 1-Hbits δ ≤ η
  · rw [min_eq_left z, show (1-Hbits δ ≤ η) = True from eq_true z]
    exact ex
  · have w := scale _ sw
    push_cast at w
    have ex' := error_window h sn w hp (limit n (by omega) (lt_of_not_ge z))
    rw [min_eq_right (lt_of_not_ge z).le,show (1-Hbits δ ≤ η) = False from eq_false z]
    rw [show 5*a = ε by unfold a; ring] at ex'
    exact ex'

theorem half : Hbits (1/2) = 1 := by
  unfold Hbits logb
  norm_num [show (1:ℝ)/2/(1-1/2) = 1 by norm_num,div_self (log_pos (by norm_num : (1:ℝ)<2)).ne']

end Branching.Program.Paper.Encoded.Coding
end
