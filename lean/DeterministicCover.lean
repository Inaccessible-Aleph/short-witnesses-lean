import RandomizedPrediction
import ShortWitness

/-!
# Time required by deterministic covers of short witnesses

Each selector is deterministic. Its output can describe a subset of the
short-acceptance event. Total selection weight averaged over L must be at
least one. The negative term costs the total weight of the family times
the size of the common error set.
-/
noncomputable section
namespace Branching.Program.Selectors
open Branching.TraceBias Branching.TraceBias.Cube Branching.Program.Finite
open Family Family.Canonical Readout Witness
open scoped Classical
variable {N S T B : ℕ} {Q : Type} [Fintype Q]

/-- The state reached after T steps satisfies the chosen acceptance test. -/
def selected (D : Machine (Fin N) Q) (T : ℕ) (A : Q → Prop) (x : Bits (Fin N)) :=
  A (D.run x T D.entry)

/-- A one-sided test yields a bounded signed observer, including abstentions. -/
theorem gap_le (D : Machine (Fin N) Q) (A : Q → Prop) (b : Bool) (T : ℕ) :
    ((events (fun x ↦ selected D T A x ∧ quartic N x = b)).card : ℚ) -
      ((events (fun x ↦ selected D T A x ∧ quartic N x ≠ b)).card : ℚ) ≤
      (2 : ℚ)^N * stateBias D (quartic N) T Finset.univ.toList := by
  let g := fun q ↦ if A q then Polar.sign b else (0 : ℚ)
  have u : ∀ q, -1 ≤ g q ∧ g q ≤ 1 := by
    intro q
    by_cases h : A q <;> cases b <;> norm_num [g,h,Polar.sign,Leaf.bit]
  have v := (bounded D (quartic N) T Finset.univ.toList (by simp) g u).2
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left v (by positivity : (0:ℚ) ≤ 2^N))
  rw [count_inputs,count_inputs,← mul_sub,← Mass.sub]
  apply congrArg (fun a : Rat ↦ (2:Rat)^N * a)
  unfold watch
  apply Mass.congr
  intro x
  by_cases h : A (D.run x T D.entry) <;> cases b <;> cases quartic N x <;>
    simp [selected,g,h,Graph.ind,Leaf.bit,Polar.sign]

open Real Filter

/-- The fractional cost of covering the positives at a given accuracy. -/
theorem fractional_time {J V : Type} [Fintype J] {k : ℕ}
    (hn : 0 < N) (hb : 0 < B) (G : Graph (Fin N) V) (b : Bool)
    (D : J → Machine (Fin N) Q) (A : J → Q → Prop) (size : Fintype.card Q ≤ 2^S)
    (L : Finset (Bits (Fin N))) (w : J → ℝ) (pos : ∀ i, 0 ≤ w i)
    (target : ∀ x ∈ L, quartic N x = b)
    (cover : (L.card : ℝ) ≤ ∑ x ∈ L, ∑ i, if selected (D i) T (A i) x then w i else 0)
    (sound : ∀ i x, selected (D i) T (A i) x → G.Short k x)
    (many : (∑ i, w i) * (
      ((events (fun x ↦ G.Short k x ∧ quartic N x ≠ b)).card : ℝ) +
       (2:ℝ)^N * (10 * ((2:ℝ)^B)⁻¹)) < L.card) :
    let r := (N / (S+B)).log2
    3*N*r < 50*T + 3*N*(512+7*r.log2) := by
  by_contra bad
  let P := fun i ↦ events (fun x ↦ selected (D i) T (A i) x ∧ quartic N x = b)
  let E := events (fun x ↦ G.Short k x ∧ quartic N x ≠ b)
  have part (i : J) : ((P i).card : ℝ) ≤ E.card + (2:ℝ)^N * (10 * ((2:ℝ)^B)⁻¹) := by
    have h : stateBias (D i) (quartic N) T Finset.univ.toList ≤ 10*((2:ℚ)^B)⁻¹ :=
      le_of_not_gt fun v ↦ bad (MainTheorems.finite_bias hn hb (D i) size v)
    have sub : events (fun x ↦ selected (D i) T (A i) x ∧ quartic N x ≠ b) ⊆ E := by
      intro x hx
      simp only [E,events,Finset.mem_filter,Finset.mem_univ,true_and] at hx ⊢
      exact ⟨sound i x hx.1,hx.2⟩
    have f := (gap_le (D i) (A i) b T).trans (mul_le_mul_of_nonneg_left h (by positivity))
    have q : ((P i).card : ℚ) ≤ E.card + (2:ℚ)^N * (10 * ((2:ℚ)^B)⁻¹) := by
      rw [add_comm]
      exact (sub_le_iff_le_add.mp f).trans
        (add_le_add le_rfl (Nat.cast_le.mpr (Finset.card_le_card sub)))
    have cast := (Rat.cast_le (K := ℝ)).mpr q
    push_cast at cast
    exact cast
  have one := cover
  rw [Finset.sum_comm] at one
  refine (not_lt_of_ge (one.trans ?_)) many
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
  apply mul_le_mul_of_nonneg_left _ (pos i)
  refine le_trans ?_ (part i)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hx,h⟩ := Finset.mem_filter.mp hx
  simpa only [P,events,Finset.mem_filter,Finset.mem_univ,true_and] using And.intro h (target x hx)

/-- Transfer state prediction to the number of selectors at any common deadline.
    The time of the selectors may differ from the witness deadline. -/
theorem cover_time {J V : Type} [Fintype J] {k : ℕ}
    (hn : 0 < N) (hb : 0 < B) (G : Graph (Fin N) V) (b : Bool)
    (D : J → Machine (Fin N) Q) (A : J → Q → Prop) (size : Fintype.card Q ≤ 2^S)
    (L : Finset (Bits (Fin N)))
    (cover : ∀ x ∈ L, quartic N x = b ∧ ∃ i, selected (D i) T (A i) x)
    (sound : ∀ i x, selected (D i) T (A i) x → G.Short k x)
    (many : (Fintype.card J : ℚ) * (
      ((events (fun x ↦ G.Short k x ∧ quartic N x ≠ b)).card : ℚ) +
       (2:ℚ)^N * (10 * ((2:ℚ)^B)⁻¹)) < L.card) :
    let r := (N / (S+B)).log2
    3*N*r < 50*T + 3*N*(512+7*r.log2) := by
  have mass := (Rat.cast_lt (K := ℝ)).mpr many
  push_cast at mass
  refine fractional_time hn hb G b D A size L (fun _ ↦ 1) (by simp)
    (fun x hx ↦ (cover x hx).1) ?_ sound (by simpa using mass)
  have full (x) (hx : x ∈ L) :
      1 ≤ ∑ j, if selected (D j) T (A j) x then (1:ℝ) else 0 := by
    obtain ⟨_,i,h⟩ := cover x hx
    simpa only [ite_eq_left h] using (Finset.single_le_sum
      (f:=fun j ↦ if selected (D j) T (A j) x then (1:ℝ) else 0)
      (fun j _ ↦ by split <;> norm_num) (Finset.mem_univ i))
  simpa using (Finset.sum_le_sum (s:=L) full)

/-- Uniform asymptotic cover bound, including a nonintegral cover cost. -/
theorem cover_limit {η ε : ℝ} (hp : 0 < η) (he : 0 < ε) :
    ∃ R₀ : ℝ, ∀ {n s t k : ℕ} {J V Q : Type} [Fintype J] [Fintype Q]
      (G : Graph (Fin n) V) (b : Bool) (D : J → Machine (Fin n) Q)
      (A : J → Q → Prop) (L : Finset (Bits (Fin n))) (w : J → ℝ),
      Fintype.card Q ≤ 2^s → L.Nonempty → (∀ i, 0 ≤ w i) →
      (∀ x ∈ L, quartic n x = b) →
      ((L.card : ℝ) ≤ ∑ x ∈ L, ∑ i, if selected (D i) t (A i) x then w i else 0) →
      (∀ i x, selected (D i) t (A i) x → G.Short k x) →
      ((events (fun x ↦ G.Short k x ∧ quartic n x ≠ b)).card : ℝ) ≤ (2:ℝ)^((1-η)*n) →
      let R := (n:ℝ)/(s + ((n:ℝ) - logb 2 L.card) + logb 2 (∑ i, w i) + 2)
      R₀ ≤ R → (3/50-ε)*n*logb 2 R ≤ t := by
  obtain ⟨r,hr⟩ := eventually_atTop.1 (overhead_zero.eventually (gt_mem_nhds he))
  refine ⟨max (max r 2) (1/η), ?_⟩
  intro n s t k J V Q fj fq G b D A L w size ne pos target cover sound err R large
  let M := ∑ i, w i
  have lv : (0:ℝ) < L.card := by exact_mod_cast ne.card_pos
  have m : 1 ≤ M := by
    have top : (L.card : ℝ) ≤ ∑ _x ∈ L, M := by
      refine cover.trans (Finset.sum_le_sum ?_)
      intro x _
      apply Finset.sum_le_sum
      intro i _
      split <;> [exact le_rfl; exact pos i]
    rw [Finset.sum_const,nsmul_eq_mul] at top
    exact le_of_mul_le_mul_left ((mul_one _).le.trans top) lv
  have mp : 0 < M := by linarith
  have cap : (L.card : ℝ) ≤ (2:ℝ)^n := by
    have h : L.card ≤ 2^n := by simpa [Bits] using L.card_le_univ
    exact_mod_cast h
  let δ := (L.card : ℝ) / (2*M*2^n)
  have dp : 0 < δ := by unfold δ; positivity
  have du : δ ≤ 1 := by
    apply (div_le_iff₀ (by positivity : (0:ℝ) < 2*M*2^n)).mpr
    rw [one_mul]
    exact cap.trans (le_mul_of_one_le_left (by positivity) (by linarith))
  have h2 : (1:ℝ) < 2 := by norm_num
  have eq : logb 2 (2 / δ) = n - logb 2 L.card + logb 2 M + 2 := by
    unfold δ
    rw [logb_div (by norm_num) (by positivity),logb_div lv.ne' (by positivity),
      logb_mul (by positivity) (by positivity),logb_mul (by norm_num) mp.ne',
      logb_pow,logb_self_eq_one h2]
    ring
  have id : R = ratioReal n s δ := by unfold ratioReal; rw [eq]; unfold R M; ring
  obtain ⟨h,hη⟩ := max_le_iff.mp large
  obtain ⟨hR,two⟩ := max_le_iff.mp h
  have den : 0 < (s:ℝ) + ((n:ℝ) - logb 2 L.card) + logb 2 M + 2 := by
    have le := logb_le_logb_of_le h2 lv cap
    rw [logb_pow,logb_self_eq_one h2] at le
    linarith [logb_nonneg h2 m,Nat.cast_nonneg (α:=ℝ) s]
  have room := (div_le_div_iff₀ hp den).mp hη
  have hn : 0 < n := Nat.cast_pos.mp (show 0 < (n:ℝ) from
    pos_of_mul_pos_right (by linarith : 0 < η * n) hp.le)
  let E := events (fun x ↦ G.Short k x ∧ quartic n x ≠ b)
  have er : M * E.card ≤ (L.card:ℝ)/2 := by
    refine le_trans (mul_le_mul_of_nonneg_left err mp.le) ?_
    rw [← logb_le_logb h2 (by positivity) (by positivity),
      logb_mul mp.ne' (by positivity), logb_rpow (by norm_num) h2.ne',
      logb_div lv.ne' (by norm_num),logb_self_eq_one h2]
    linarith [Nat.cast_nonneg (α:=ℝ) s]
  obtain ⟨hb,small,_⟩ := precision_bounds dp du
  have strong : M * ((E.card:ℝ) + 2^n * (10 * ((2:ℝ)^precision δ)⁻¹)) < L.card := by
    have c := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left small (by positivity : (0:ℝ) ≤ 2^n)) mp.le
    have a : M * (2^n * (δ/2)) = (L.card:ℝ)/4 := by unfold δ; field_simp; ring
    rw [a] at c
    rw [mul_add]
    linarith
  have e := fractional_time hn hb G b D A size L w pos target cover sound strong
  have bound := leading dp du (id ▸ two : 2 ≤ ratioReal n s δ) e
  rw [← id] at bound
  have low : overhead R < ε := hr R hR
  have pn := logb_nonneg h2 (show 1 ≤ R by linarith)
  exact le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (sub_le_sub_left low.le _) (Nat.cast_nonneg n)) pn) bound

/-- A random selector which succeeds with probability p on average over positives
    incurs a logarithmic precision cost of log₂(1/p). -/
theorem sampling_limit {η ε : ℝ} (hp : 0 < η) (he : 0 < ε) :
    ∃ R₀ : ℝ, ∀ {n s t k : ℕ} {J V Q : Type} [Fintype J] [Fintype Q]
      (G : Graph (Fin n) V) (b : Bool) (D : J → Machine (Fin n) Q)
      (A : J → Q → Prop) (L : Finset (Bits (Fin n))) (w : J → ℝ) (p : ℝ),
      Fintype.card Q ≤ 2^s → L.Nonempty → 0 < p → (∑ i, w i) = 1 → (∀ i, 0 ≤ w i) →
      (∀ x ∈ L, quartic n x = b) →
      (L.card * p ≤ ∑ x ∈ L, ∑ i, if selected (D i) t (A i) x then w i else 0) →
      (∀ i x, selected (D i) t (A i) x → G.Short k x) →
      ((events (fun x ↦ G.Short k x ∧ quartic n x ≠ b)).card : ℝ) ≤ (2:ℝ)^((1-η)*n) →
      let R := (n:ℝ)/(s + ((n:ℝ) - logb 2 L.card) + logb 2 (1/p) + 2)
      R₀ ≤ R → (3/50-ε)*n*logb 2 R ≤ t := by
  obtain ⟨r,h⟩ := cover_limit hp he
  refine ⟨r,?_⟩
  intro n s t k J V Q fj fq G b D A L w p size ne pp sum pos target cover sound err
  let u := fun i ↦ w i / p
  have mass : ∑ i, u i = 1/p := by unfold u; rw [← Finset.sum_div,sum]
  have full : (L.card : ℝ) ≤
      ∑ x ∈ L, ∑ i, if selected (D i) t (A i) x then u i else 0 := by
    have e := (le_div_iff₀ pp).mpr cover
    rw [Finset.sum_div] at e
    refine e.trans_eq (Finset.sum_congr rfl ?_)
    intro x _
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    split <;> simp [u]
  have a := h (s:=s) G b D A L u size ne (fun i ↦ div_nonneg (pos i) pp.le)
    target full sound err
  rw [mass] at a
  exact a

end Branching.Program.Selectors
end
