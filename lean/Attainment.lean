import Mistakes
import Width

/-! Comparison of actual correct and error counts with their desired exponents. -/
noncomputable section
namespace Branching.Program.Paper.Encoded.Coding
open Finset Witness TraceBias Real Filter
open scoped Classical Topology

variable {n q m k t w r : ℕ} {δ a η : ℝ}

theorem layer_log (h : Window δ a n q t m k) (scale : 2 ≤ a*n) :
    (1-(1-Hbits δ+5*a))*((n*(t+m):ℕ):ℝ) ≤
      logb 2 (((m.choose k ^ (n-2)):ℕ):ℝ) := by
  have z : 0 < (m.choose k:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos h.km)
  have up : logb 2 (m.choose k) ≤ m := by
    apply (logb_le_iff_le_rpow (by norm_num) z).mpr
    rw [rpow_natCast]
    exact_mod_cast Nat.choose_le_two_pow ..
  rw [Nat.cast_pow,logb_pow,Nat.cast_sub (by have := h.big; omega)]
  push_cast
  linarith [mul_le_mul_of_nonneg_left h.rate (Nat.cast_nonneg (α:=ℝ) n),
    mul_le_mul_of_nonneg_right scale (by positivity : 0 ≤ (t:ℝ)+m),
    Nat.cast_nonneg (α:=ℝ) t]

theorem leak_log (h : Window δ a n q t m k)
    (scale : 3 ≤ a*n) (s : (3:ℝ) ≤ a*((t:ℝ)+m)) (er : r ≤ n-2) (u : (r:ℝ) < η*n+1) :
    (1-(η+5*a))*((n*(t+m):ℕ):ℝ) ≤ logb 2 ((q^(n-r-2):ℕ):ℝ) := by
  have lo : (t:ℝ)+m-1 ≤ logb 2 q := by
    apply (le_logb_iff_rpow_le (by norm_num) (Nat.cast_pos.mpr h.prime.pos)).mpr
    have v : 1 ≤ t+m := by have := h.width; have := Nat.clog_pos (by decide : 1<2) h.prime.one_lt; omega
    rw [← Nat.cast_add,← Nat.cast_one (R:=ℝ),← Nat.cast_sub v,rpow_natCast]
    exact_mod_cast h.pow.symm.le.trans h.nq.le
  have g := h.big
  rw [Nat.cast_pow,logb_pow,Nat.cast_sub (by omega : 2 ≤ n-r),Nat.cast_sub (by omega : r ≤ n)]
  push_cast
  have hr : (r:ℝ)+2 ≤ n := by exact_mod_cast (show r+2 ≤ n by omega)
  have sz : 0 ≤ (n:ℝ)-r-2 := by linarith
  linarith [mul_le_mul_of_nonneg_left lo sz, Nat.cast_nonneg (α:=ℝ) r,
    mul_le_mul_of_nonneg_right u.le (by positivity : 0 ≤ (t:ℝ)+m),
    mul_le_mul_of_nonneg_right scale (by positivity : 0 ≤ (t:ℝ)+m),
    mul_le_mul_of_nonneg_right s (Nat.cast_nonneg (α:=ℝ) n)]

theorem error_log (h : Window δ a n q t m k)
    (er : r ≤ n-2) (u : η*n ≤ r) :
    ((q^(n-r):ℕ):ℝ) ≤ (2:ℝ)^((1-η)*((n*(t+m):ℕ):ℝ)) := by
  have room : q ≤ 2^(t+m) := (Nat.le_add_right _ _).trans h.room
  have e := Nat.pow_le_pow_left room (n-r)
  rw [← pow_mul] at e
  have up : ((q^(n-r):ℕ):ℝ) ≤ (2:ℝ)^((t+m)*(n-r)) := by exact_mod_cast e
  apply up.trans
  rw [← rpow_natCast]
  apply rpow_le_rpow_of_exponent_le (by norm_num)
  have g := h.big
  rw [Nat.cast_mul,Nat.cast_sub (by omega : r ≤ n)]
  push_cast
  linarith [mul_le_mul_of_nonneg_right u (by positivity : 0 ≤ (t:ℝ)+m)]

/-- A single symbol code, repeated on every coordinate. -/
def Achieved (q n : ℕ) [Fact q.Prime] (δ η γ : ℝ) (exactErrors : Prop) : Prop :=
  let M := n*Nat.clog 2 q
  ∃ (L V : Type) (_inst : Fintype L) (enc : ZMod q → L → Bool) (G : Graph (Fin n × L) V) (T : ℕ),
    @Fintype.card L _inst = Nat.clog 2 q ∧ Function.Injective enc ∧ Finite V ∧ DAG G ∧
    (T:ℝ) ≤ δ*M ∧
    (exactErrors → (errors (sylvester q n) Prod.fst (coded enc) G T).card = 0) ∧
    ((errors (sylvester q n) Prod.fst (coded enc) G T).card:ℝ) ≤ (2:ℝ)^((1-η)*M) ∧
    0 < (pos (sylvester q n)).card ∧
    (2:ℝ)^(-γ*M) ≤ ((correct (sylvester q n) Prod.fst (coded enc) G T).card:ℝ) /
      (pos (sylvester q n)).card

theorem convert [Fact q.Prime] {γ : ℝ} {exactErrors : Prop} {L : Type} [Fintype L]
    {T H E : ℕ} (h : Window δ a n q t m k)
    (width : Fintype.card L = t+m)
    (g : attainable (sylvester q n) L T H E)
    (hp : 0 < H)
    (budget : (T:ℝ) ≤ δ*((n*(t+m):ℕ):ℝ))
    (nil : exactErrors → E = 0)
    (err : (E:ℝ) ≤ (2:ℝ)^((1-η)*((n*(t+m):ℕ):ℝ)))
    (many : (1-γ)*((n*(t+m):ℕ):ℝ) ≤ logb 2 H) :
    Achieved q n δ η γ exactErrors := by
  obtain ⟨enc,V,G,inj,fin,dag,matchH,matchE⟩ := g
  let A := sylvester q n
  have qp := h.nq
  have large := h.big
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have lower := dense A i j (by simp [A,sylvester]) (sylvester_mix (by omega) i j (by simp [i,j]))
  have ps : 0 < (pos A).card := Nat.pos_of_mul_pos_right
    (lt_of_lt_of_le (by positivity) lower)
  unfold Achieved
  dsimp only
  rw [h.width]
  refine ⟨L,V,inferInstance,enc,G,T,width,inj,fin,dag,budget,fun v ↦ Nat.eq_zero_of_le_zero
    (matchE.trans (nil v).le), (Nat.cast_le.mpr matchE).trans err,ps,?_⟩
  have p := pos_upper A
  rw [ZMod.card,Fintype.card_fin] at p
  have lim := p.trans (Nat.pow_le_pow_left ((Nat.le_add_right _ _).trans h.room) n)
  rw [← pow_mul,mul_comm (t+m)] at lim
  let M := n*(t+m)
  have up : ((pos A).card:ℝ) ≤ (2:ℝ)^(M:ℝ) := by rw [rpow_natCast]; exact_mod_cast lim
  apply (le_div_iff₀ (Nat.cast_pos.mpr ps)).mpr
  apply (mul_le_mul_of_nonneg_left up (by positivity)).trans
  rw [← rpow_add (by norm_num : (0:ℝ)<2), show -γ*(M:ℝ)+M = (1-γ)*M by ring]
  exact ((le_logb_iff_rpow_le (by norm_num) (Nat.cast_pos.mpr hp)).mp many).trans
    (Nat.cast_le.mpr matchH)

end Branching.Program.Paper.Encoded.Coding
end
