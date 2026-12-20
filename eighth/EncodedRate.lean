import Patterns

noncomputable section
namespace Branching.Program.Paper.Encoded
open Real Finset Witness Filter
open scoped Classical

theorem accounting {n q M w L P E T : ℕ} {η κ : ℝ}
    (width : M = n*w) (ceil : 2^w ≤ 2*q) (room : q ≤ 2^w)
    (dense : q^n ≤ P*q^2) (many : L ≤ patterns M T * max q (4*E))
    (err : (E:ℝ) ≤ (2:ℝ)^((1-η)*M))
    (sparse : (patterns M T:ℝ) ≤ (2:ℝ)^κ) :
    0 < P ∧ (L:ℝ)/P ≤ (2:ℝ)^(-(min 1 η)*M + κ + 3*w + n + 2) := by
  have up : 2^M ≤ P * 2^(2*w+n) := by
    calc
      _ = (2^w)^n := by rw [width,mul_comm n,pow_mul]
      _ ≤ (2*q)^n := Nat.pow_le_pow_left ceil _
      _ = q^n * 2^n := by rw [mul_pow,mul_comm]
      _ ≤ P * (2^w)^2 * 2^n := by
        exact Nat.mul_le_mul_right _ (dense.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left room _)))
      _ = _ := by rw [← pow_mul,mul_comm w 2,pow_add,mul_assoc]
  have pp : 0 < P := Nat.pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) up)
  have b := min_le_left (1:ℝ) η
  have a := min_le_right (1:ℝ) η
  have cap : (max q (4*E):ℝ) ≤ (2:ℝ)^((1-min 1 η)*M+w+2) := by
    refine max_le ?_ ?_
    · apply le_trans (show (q:ℝ) ≤ (2:ℝ)^(w:ℝ) by rw [rpow_natCast]; exact_mod_cast room)
      exact rpow_le_rpow_of_exponent_le (by norm_num)
        (by linarith [mul_nonneg (sub_nonneg.mpr b) (Nat.cast_nonneg (α:=ℝ) M)])
    · have d := mul_le_mul_of_nonneg_left err (by norm_num : (0:ℝ) ≤ 4)
      have z : (4:ℝ) * (2:ℝ)^((1-η)*M) = (2:ℝ)^((1-η)*M+2) := by
        rw [rpow_add (by norm_num : (0:ℝ)<2),rpow_two]; ring
      rw [z] at d
      refine d.trans (rpow_le_rpow_of_exponent_le (by norm_num) ?_)
      linarith [mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α:=ℝ) M),Nat.cast_nonneg (α:=ℝ) w]
  have all : (L:ℝ) ≤ (patterns M T:ℝ) * max (q:ℝ) (4*E) := by exact_mod_cast many
  have z := all.trans (mul_le_mul sparse cap (by positivity) (by positivity))
  rw [← rpow_add (by norm_num : (0:ℝ)<2)] at z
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
  ring

variable {I J K Q : Type} [Fintype I] [Fintype J] [Field K] [Fintype K]
    (A : I → I → K) (owner : J → I) (code : J → K → Bool)
    (G : Graph J Q) (T : ℕ)

/-- A finite conditional bound, before the asymptotic estimates. -/
theorem proportion [Nonempty I] (mix : ∀ i j, i ≠ j → A i j + A j i ≠ 0)
    (i j : I) (ne : i ≠ j) (zero : A j j = 0) :
    0 < (pos A).card ∧
    ((correct A owner code G T).card:ℝ)/(pos A).card ≤
      (patterns (Fintype.card J) T:ℝ) *
        max (Fintype.card K:ℝ) (4*(errors A owner code G T).card) *
        (Fintype.card K:ℝ)^2 / (Fintype.card K:ℝ)^Fintype.card I := by
  have h := dense A i j zero (mix i j ne)
  have p : 0 < (pos A).card := Nat.pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) h)
  have z := count A owner code G T mix
  refine ⟨p,(div_le_div_iff₀ (by positivity : 0 < ((pos A).card:ℝ)) (by positivity)).mpr ?_⟩
  have l := Nat.mul_le_mul z h
  rw [mul_comm (pos A).card,← mul_assoc] at l
  exact_mod_cast l

/-- The small-o assertion in uniform epsilon-delta form. Both thresholds precede
the choice of field, matrix, code, program and cutoff. -/
theorem asymptotic (η ε : ℝ) (ep : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ,
    ∀ {n w : ℕ} {F V : Type} [Field F] [Fintype F] (A : Fin n → Fin n → F)
      (owner : Fin (n*w) → Fin n) (code : Fin (n*w) → F → Bool)
      (G : Graph (Fin (n*w)) V) (T : ℕ),
      n₀ ≤ n → n ≤ Fintype.card F → Fintype.card F ≤ 2^w → 2^w ≤ 2*Fintype.card F →
      (∀ i, A i i = 0) → (∀ i j, i ≠ j → A i j + A j i ≠ 0) →
      (T:ℝ) ≤ δ*(n*w:ℕ) →
      ((errors A owner code G T).card:ℝ) ≤ (2:ℝ)^((1-η)*(n*w:ℕ)) →
      0 < (pos A).card ∧ ((correct A owner code G T).card:ℝ)/(pos A).card ≤
        (2:ℝ)^((-min 1 η + ε)*(n*w:ℕ)) := by
  obtain ⟨δ,hδ,small⟩ := sparse (ε/2) (by positivity)
  let k := ⌈16/ε⌉₊ + 2
  refine ⟨δ,hδ,k+2^k,?_⟩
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
  have c := count A owner code G T mix
  rw [Fintype.card_fin] at c d
  obtain ⟨p,h⟩ := accounting rfl ceil room d c err (small _ T low)
  refine ⟨p,h.trans (rpow_le_rpow_of_exponent_le (by norm_num) ?_)⟩
  have sk : 16/ε ≤ (k:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (by unfold k; omega))
  have sn := (div_le_iff₀ ep).mp (sk.trans (Nat.cast_le.mpr n₁))
  have sw := (div_le_iff₀ ep).mp (sk.trans (Nat.cast_le.mpr w₁))
  rw [Nat.cast_mul]
  have two : (2:ℝ) ≤ w := by exact_mod_cast k₀.trans w₁
  linarith [mul_le_mul_of_nonneg_right sn (Nat.cast_nonneg (α:=ℝ) w),
    mul_le_mul_of_nonneg_right sw (Nat.cast_nonneg (α:=ℝ) n)]

/-- No short errors gives exponent one. -/
theorem no_error (ε : ℝ) (ep : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ,
    ∀ {n w : ℕ} {F V : Type} [Field F] [Fintype F] (A : Fin n → Fin n → F)
      (owner : Fin (n*w) → Fin n) (code : Fin (n*w) → F → Bool)
      (G : Graph (Fin (n*w)) V) (T : ℕ),
      n₀ ≤ n → n ≤ Fintype.card F → Fintype.card F ≤ 2^w → 2^w ≤ 2*Fintype.card F →
      (∀ i, A i i = 0) → (∀ i j, i ≠ j → A i j + A j i ≠ 0) →
      (T:ℝ) ≤ δ*(n*w:ℕ) → (∀ x, G.Short T (bits owner code x) → quad A x = 0) →
      0 < (pos A).card ∧ ((correct A owner code G T).card:ℝ)/(pos A).card ≤
        (2:ℝ)^((-1 + ε)*(n*w:ℕ)) := by
  obtain ⟨δ,d,n₀,h⟩ := asymptotic 1 ε ep
  refine ⟨δ,d,n₀,?_⟩
  intro n w F V field finite A owner code G T big nq room ceil zero mix low ok
  have z : errors A owner code G T = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    have e := (mem_filter.mp hx).2
    exact e.1 (ok x e.2)
  simpa only [min_self] using h A owner code G T big nq room ceil zero mix low (by
    rw [z,card_empty,Nat.cast_zero]; positivity)

/-- Dot-product sign computed by counting the common one-bits of the two
binary indices. The diagonal is erased before evaluating the form. -/
def sylvester (q n : ℕ) (i j : Fin n) : ZMod q :=
  if i = j then 0 else (-1) ^ (Nat.digits 2 (i.val &&& j.val)).sum

theorem sylvester_mix {q n : ℕ} [Fact q.Prime] (hq : 2 < q)
    (i j : Fin n) (ne : i ≠ j) :
    sylvester q n i j + sylvester q n j i ≠ 0 := by
  have two : (2:ZMod q) ≠ 0 := by
    intro h
    have m := (CharP.cast_eq_zero_iff (ZMod q) q 2).mp (by simpa using h)
    exact (not_le_of_gt hq) (Nat.le_of_dvd (by decide) m)
  refine symmetric (sylvester q n) ?_ ?_ two
  · simp only [sylvester,ne,ne.symm,↓reduceIte,Nat.and_comm i.val j.val]
  · simp [sylvester,ne]

/-- Direct specialization to prime fields and the bit length of Appendix A.4.
The elementary estimate also covers principal truncations and q beyond 2n. -/
theorem bjs_bits (η ε : ℝ) (ep : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ,
    ∀ {n q : ℕ} [Fact q.Prime] {V : Type}
      (owner : Fin (n * Nat.clog 2 q) → Fin n)
      (code : Fin (n * Nat.clog 2 q) → ZMod q → Bool)
      (G : Graph (Fin (n * Nat.clog 2 q)) V) (T : ℕ),
      n₀ ≤ n → n ≤ q → (T:ℝ) ≤ δ*(n * Nat.clog 2 q:ℕ) →
      ((errors (sylvester q n) owner code G T).card:ℝ) ≤ (2:ℝ)^((1-η)*(n * Nat.clog 2 q:ℕ)) →
      0 < (pos (sylvester q n)).card ∧
      ((correct (sylvester q n) owner code G T).card:ℝ)/(pos (sylvester q n)).card ≤
        (2:ℝ)^((-min 1 η + ε)*(n * Nat.clog 2 q:ℕ)) := by
  obtain ⟨δ,d,n₀,h⟩ := asymptotic η ε ep
  refine ⟨δ,d,max 3 n₀,?_⟩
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
