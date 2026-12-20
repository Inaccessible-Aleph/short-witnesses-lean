import SharpCylinder
import BitEntropy

noncomputable section
namespace Branching.Program.Paper.Encoded
open Real Finset Witness
open scoped Classical
theorem combined {n q M w L P E T : ℕ} {η κ : ℝ}
    (width : M = n*w) (ceil : 2^w ≤ 2*q) (room : q ≤ 2^w) (nq : n ≤ q)
    (dense : q^n ≤ P*q^2) (many : L ≤ q*monomials M T + volume n q*E)
    (err : (E:ℝ) ≤ (2:ℝ)^((1-η)*M))
    (sparse : (monomials M T:ℝ) ≤ (2:ℝ)^(κ*M)) :
    0 < P ∧ (L:ℝ)/P ≤ (2:ℝ)^(-(min (1-κ) η)*M + 6*w + n + 2) := by
  have up : 2^M ≤ P * 2^(2*w+n) := by
    calc
      _ = (2^w)^n := by rw [width,mul_comm n,pow_mul]
      _ ≤ (2*q)^n := Nat.pow_le_pow_left ceil _
      _ = q^n * 2^n := by rw [mul_pow,mul_comm]
      _ ≤ P * (2^w)^2 * 2^n := by
        exact Nat.mul_le_mul_right _ (dense.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left room _)))
      _ = _ := by rw [← pow_mul,mul_comm w 2,pow_add,mul_assoc]
  have pp : 0 < P := Nat.pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) up)
  let D := min (1-κ) η
  let R := (2:ℝ)^((1-D)*M)
  have x : q ≤ 2^(4*w) := by
    apply room.trans
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have y : volume n q ≤ 2 * 2^(4*w) := by
    have f : n.choose 2 ≤ q^2 := by
      rw [Nat.choose_two_right]
      apply (Nat.div_le_self _ _).trans
      rw [pow_two]
      exact Nat.mul_le_mul nq (by omega)
    have v : n*(q-1) ≤ q^2 := by rw [pow_two]; exact Nat.mul_le_mul nq (by omega)
    have g : n.choose 2*(q-1)^2 ≤ q^4 :=
      (Nat.mul_le_mul f (Nat.pow_le_pow_left (Nat.sub_le _ _) 2)).trans_eq (by ring)
    have j : q^2 ≤ 2^(4*w) := calc
      _ ≤ (2^w)^2 := Nat.pow_le_pow_left room _
      _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
    have l : q^4 ≤ 2^(4*w) := (Nat.pow_le_pow_left room 4).trans_eq (by rw [← pow_mul,mul_comm w])
    unfold volume
    omega
  have b : (monomials M T:ℝ) ≤ R := sparse.trans
    (rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right
      (by unfold D; linarith [min_le_left (1-κ) η]) (Nat.cast_nonneg _)))
  have c : (E:ℝ) ≤ R := err.trans
    (rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right
      (sub_le_sub_left (min_le_right _ _) _) (Nat.cast_nonneg _)))
  have vx : (q:ℝ) ≤ (2:ℝ)^((4:ℝ)*w) := by
    rw [show (4:ℝ)*w = ((4*w:ℕ):ℝ) by norm_cast,rpow_natCast]
    exact_mod_cast x
  have vy : (volume n q:ℝ) ≤ 2*(2:ℝ)^((4:ℝ)*w) := by
    rw [show (4:ℝ)*w = ((4*w:ℕ):ℝ) by norm_cast,rpow_natCast]
    exact_mod_cast y
  have z : (L:ℝ) ≤ (2:ℝ)^(4*(w:ℝ)+(1-D)*M+2) := by
    rw [rpow_add (by norm_num : (0:ℝ)<2),rpow_two,rpow_add (by norm_num : (0:ℝ)<2)]
    have v : (L:ℝ) ≤ q*(monomials M T:ℝ) + (volume n q:ℝ)*E := by exact_mod_cast many
    have sum := add_le_add (mul_le_mul vx b (by positivity) (by positivity))
      (mul_le_mul vy c (by positivity) (by positivity))
    apply (v.trans sum).trans
    change _ ≤ (2:ℝ)^(4*(w:ℝ))*R*2^2
    have pr : 0 ≤ R := by unfold R; positivity
    linarith [mul_nonneg (show (0:ℝ) ≤ (2:ℝ)^(4*(w:ℝ)) by positivity) pr]
  have lower : (2:ℝ)^((M:ℝ) - (2*w+n)) ≤ P := by
    rw [rpow_sub (by norm_num : (0:ℝ)<2)]
    apply (div_le_iff₀ (by positivity)).mpr
    rw [show 2*(w:ℝ)+n = ((2*w+n:ℕ):ℝ) by push_cast; ring,rpow_natCast,rpow_natCast]
    exact_mod_cast up
  refine ⟨pp,(div_le_iff₀ (by positivity : 0 < (P:ℝ))).mpr ?_⟩
  apply z.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left lower (by positivity))
  rw [← rpow_add (by norm_num : (0:ℝ)<2)]
  apply le_of_eq
  congr 1
  unfold D
  ring

theorem bit_fraction (η ε δ : ℝ) (dl : 0 < δ) (du : δ < 1/2) (ep : 0 < ε) :
    ∃ n₀ : ℕ,
    ∀ {n w : ℕ} {F V : Type} [Field F] [Fintype F] (A : Fin n → Fin n → F)
      (owner : Fin (n*w) → Fin n) (code : Fin (n*w) → F → Bool)
      (G : Graph (Fin (n*w)) V) (T : ℕ),
      n₀ ≤ n → n ≤ Fintype.card F → Fintype.card F ≤ 2^w → 2^w ≤ 2*Fintype.card F →
      (∀ i, A i i = 0) → (∀ i j, i ≠ j → A i j + A j i ≠ 0) →
      (T:ℝ) ≤ δ*(n*w:ℕ) →
      ((errors A owner code G T).card:ℝ) ≤ (2:ℝ)^((1-η)*(n*w:ℕ)) →
      0 < (pos A).card ∧ ((correct A owner code G T).card:ℝ)/(pos A).card ≤
        (2:ℝ)^((-min (1-Hbits δ) η + ε)*(n*w:ℕ)) := by
  let k := ⌈16/ε⌉₊ + 2
  refine ⟨k+2^k,?_⟩
  intro n w F V field finite A owner code G T big nq room ceil zero mix low err
  have n₁ : k ≤ n := (Nat.le_add_right _ _).trans big
  have w₁ : k ≤ w := by
    by_contra! h
    have z := Nat.pow_lt_pow_right (by decide : 1 < 2) h
    omega
  have k₀ : 2 ≤ k := by unfold k; omega
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  let : Nonempty (Fin n) := ⟨i⟩
  have d := dense A i j (zero j) (mix i j (by simp [i,j]))
  have c := (le_min_iff.mp (sharp A owner code G T mix)).2
  simp only [Fintype.card_fin] at c d
  obtain ⟨p,h⟩ := combined rfl ceil room nq d c err (entropy_bound _ T dl du low)
  refine ⟨p,h.trans (rpow_le_rpow_of_exponent_le (by norm_num) ?_)⟩
  have sk : 16/ε ≤ (k:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (by unfold k; omega))
  have sn := (div_le_iff₀ ep).mp (sk.trans (Nat.cast_le.mpr n₁))
  have sw := (div_le_iff₀ ep).mp (sk.trans (Nat.cast_le.mpr w₁))
  rw [Nat.cast_mul]
  have two : (2:ℝ) ≤ w := by exact_mod_cast k₀.trans w₁
  linarith [mul_le_mul_of_nonneg_right sn (Nat.cast_nonneg (α:=ℝ) w),
    mul_le_mul_of_nonneg_right sw (Nat.cast_nonneg (α:=ℝ) n)]

/-- Explicit finite remainder on the encoded quadratic. Counting is on the
    symbol cube. No injectivity or bound on the state type is required. -/
theorem bjs_finite (η δ : ℝ) (dl : 0 < δ) (du : δ < 1/2)
    {n q : ℕ} [Fact q.Prime] {V : Type}
    (owner : Fin (n * Nat.clog 2 q) → Fin n)
    (code : Fin (n * Nat.clog 2 q) → ZMod q → Bool)
    (G : Graph (Fin (n * Nat.clog 2 q)) V) (T : ℕ)
    (big : 2 ≤ n) (nq : n ≤ q) (hq : 2 < q)
    (low : (T:ℝ) ≤ δ*(n * Nat.clog 2 q:ℕ))
    (err : ((errors (sylvester q n) owner code G T).card:ℝ) ≤ (2:ℝ)^((1-η)*(n * Nat.clog 2 q:ℕ))) :
    0 < (pos (sylvester q n)).card ∧
      ((correct (sylvester q n) owner code G T).card:ℝ)/(pos (sylvester q n)).card ≤
        (2:ℝ)^(-min (1-Hbits δ) η*(n * Nat.clog 2 q:ℕ) + 6*(Nat.clog 2 q:ℝ) + n + 2) := by
  have w : 0 < Nat.clog 2 q := Nat.clog_pos (by decide) (by omega)
  have hi : 2^Nat.clog 2 q ≤ 2*q := by
    have b := Nat.pow_pred_clog_lt_self (b:=2) (by decide) (x:=q) (by omega)
    calc
      _ = 2 * 2^(Nat.clog 2 q).pred := by
        rw [mul_comm,← pow_succ,show (Nat.clog 2 q).pred + 1 = Nat.clog 2 q from Nat.succ_pred_eq_of_pos w]
      _ ≤ _ := Nat.mul_le_mul_left _ b.le
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  let : Nonempty (Fin n) := ⟨i⟩
  have d := dense (sylvester q n) i j (by simp [sylvester]) (sylvester_mix hq i j (by simp [i,j]))
  have c := (le_min_iff.mp (sharp (sylvester q n) owner code G T (sylvester_mix hq))).2
  simp only [Fintype.card_fin, ZMod.card] at c d
  exact combined rfl hi (Nat.le_pow_clog (by decide) _) nq d c err (entropy_bound _ T dl du low)

theorem bjs_linear (η ε δ : ℝ) (dl : 0 < δ) (du : δ < 1/2) (ep : 0 < ε) :
    ∃ n₀ : ℕ,
    ∀ {n q : ℕ} [Fact q.Prime] {V : Type}
      (owner : Fin (n * Nat.clog 2 q) → Fin n)
      (code : Fin (n * Nat.clog 2 q) → ZMod q → Bool)
      (G : Graph (Fin (n * Nat.clog 2 q)) V) (T : ℕ),
      n₀ ≤ n → n ≤ q → (T:ℝ) ≤ δ*(n * Nat.clog 2 q:ℕ) →
      ((errors (sylvester q n) owner code G T).card:ℝ) ≤ (2:ℝ)^((1-η)*(n * Nat.clog 2 q:ℕ)) →
      0 < (pos (sylvester q n)).card ∧
      ((correct (sylvester q n) owner code G T).card:ℝ)/(pos (sylvester q n)).card ≤
        (2:ℝ)^((-min (1-Hbits δ) η + ε)*(n * Nat.clog 2 q:ℕ)) := by
  obtain ⟨n₀,h⟩ := bit_fraction η ε δ dl du ep
  refine ⟨max 3 n₀,?_⟩
  intro n q prime V owner code G T big nq low err
  have hq : 2 < q := by omega
  have w : 0 < Nat.clog 2 q := Nat.clog_pos (by decide) (by omega)
  have hi : 2^Nat.clog 2 q ≤ 2*q := by
    have b := Nat.pow_pred_clog_lt_self (b:=2) (by decide) (x:=q) (by omega)
    calc
      _ = 2 * 2^(Nat.clog 2 q).pred := by
        rw [mul_comm,← pow_succ,show (Nat.clog 2 q).pred + 1 = Nat.clog 2 q from Nat.succ_pred_eq_of_pos w]
      _ ≤ _ := Nat.mul_le_mul_left _ b.le
  exact h (sylvester q n) owner code G T (by omega) (by rw [ZMod.card]; exact nq)
    (by rw [ZMod.card]; exact Nat.le_pow_clog (by decide) _)
    (by rw [ZMod.card]; exact hi) (fun i ↦ by simp [sylvester]) (sylvester_mix hq) low err

end Branching.Program.Paper.Encoded
end
