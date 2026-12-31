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

/-- Fractional selection under the graph’s common error budget. -/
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

noncomputable section
namespace Branching.Program.Selectors
open Branching.TraceBias Branching.TraceBias.Cube Branching.Program.Finite
open Family Family.Canonical Readout Witness
open scoped Classical
variable {N S T B : ℕ} {Q : Type} [Fintype Q]

open Real Filter
/-- Fractional selection charged for the weighted sum of the individual errors. -/
theorem weighted_errors {J : Type} [Fintype J]
    (hn : 0 < N) (hb : 0 < B) (b : Bool)
    (D : J → Machine (Fin N) Q) (A : J → Q → Prop) (size : Fintype.card Q ≤ 2^S)
    (L : Finset (Bits (Fin N))) (w : J → ℝ) (pos : ∀ i, 0 ≤ w i)
    (target : ∀ x ∈ L, quartic N x = b)
    (cover : (L.card : ℝ) ≤ ∑ x ∈ L, ∑ i, if selected (D i) T (A i) x then w i else 0)
    (many : (∑ i, w i * (
      ((events (fun x ↦ selected (D i) T (A i) x ∧ quartic N x ≠ b)).card : ℝ) +
       (2:ℝ)^N * (10 * ((2:ℝ)^B)⁻¹))) < L.card) :
    let r := (N / (S+B)).log2
    3*N*r < 50*T + 3*N*(512+7*r.log2) := by
  by_contra bad
  let P := fun i ↦ events (fun x ↦ selected (D i) T (A i) x ∧ quartic N x = b)
  let E := fun i ↦ events (fun x ↦ selected (D i) T (A i) x ∧ quartic N x ≠ b)
  have part (i : J) : ((P i).card : ℝ) ≤ (E i).card + (2:ℝ)^N * (10 * ((2:ℝ)^B)⁻¹) := by
    have h : stateBias (D i) (quartic N) T Finset.univ.toList ≤ 10*((2:ℚ)^B)⁻¹ :=
      le_of_not_gt fun v ↦ bad (MainTheorems.finite_bias hn hb (D i) size v)
    have f := (gap_le (D i) (A i) b T).trans (mul_le_mul_of_nonneg_left h (by positivity))
    have q : ((P i).card : ℚ) ≤ (E i).card + (2:ℚ)^N * (10 * ((2:ℚ)^B)⁻¹) := by
      rw [add_comm]
      exact sub_le_iff_le_add.mp f
    have cast := (Rat.cast_le (K := ℝ)).mpr q
    push_cast at cast
    exact cast
  have one := cover
  rw [Finset.sum_comm] at one
  refine (not_lt_of_ge (one.trans ?_)) many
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

/-- Linear support inequality for the relative entropy, including absent atoms. -/
theorem atom {u v t : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (ht : 0 < t)
    (supp : 0 < u → 0 < v) :
    u * log t + u - v*t ≤ u * log (u/v) := by
  rcases hu.eq_or_lt with z|h
  · rw [← z]; nlinarith
  have p := supp h
  have a := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
    (show 0 < v*t/u by positivity)) h.le
  rw [log_div (by positivity) h.ne',log_mul p.ne' ht.ne'] at a
  rw [log_div h.ne' p.ne']
  have e : u*(v*t/u) = v*t := by field_simp
  linarith

/-- Log-sum with an upper bound for the reference mass. -/
theorem group_cost {X : Type} (s : Finset X) (w v : X → ℝ) {m d : ℝ}
    (hw : ∀ x ∈ s, 0 ≤ w x) (hv : ∀ x ∈ s, 0 ≤ v x)
    (supp : ∀ x ∈ s, 0 < w x → 0 < v x)
    (total : ∑ x ∈ s, w x = m) (cap : ∑ x ∈ s, v x ≤ d) (pd : 0 < d) :
    m * log (m/d) ≤ ∑ x ∈ s, w x * log (w x/v x) := by
  have nn : 0 ≤ m := total ▸ Finset.sum_nonneg hw
  rcases nn.eq_or_lt with z|h
  · have e := (Finset.sum_eq_zero_iff_of_nonneg hw).mp (total.trans z.symm)
    rw [← z,zero_mul,Finset.sum_eq_zero (fun x hx ↦ by rw [e x hx,zero_mul])]
  have p := div_pos h pd
  have a := Finset.sum_le_sum (s:=s) (fun x hx ↦ atom (hw x hx) (hv x hx) p (supp x hx))
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,←Finset.sum_mul,←Finset.sum_mul,total] at a
  have b : (∑ x ∈ s, v x) * (m/d) ≤ m := by
    apply le_trans (mul_le_mul_of_nonneg_right cap p.le)
    exact le_of_eq (by field_simp)
  linarith

/-- A successful input-dependent choice forces independent success at the information scale.
The joint law has been multiplied by the size of the input set. -/
theorem independent_mass {X : Type} (s : Finset X) (A : X → Prop)
    (w v : X → ℝ) {n q M : ℝ}
    (hn : 0 < n) (hq : 0 < q) (hm : 0 < M)
    (hw : ∀ x ∈ s, 0 ≤ w x) (hv : ∀ x ∈ s, 0 ≤ v x)
    (supp : ∀ x ∈ s, 0 < w x → 0 < v x)
    (tot : ∑ x ∈ s, w x = n) (refmass : ∑ x ∈ s, v x = n)
    (hit : ∑ x ∈ s.filter A, w x = n*q)
    (info : ∑ x ∈ s, w x * log (w x/v x) ≤ n*(q*log (q*M)+(1-q)*log (1-q))) :
    n ≤ M * ∑ x ∈ s.filter A, v x := by
  let a := s.filter A
  let b := s.filter (fun x ↦ ¬ A x)
  have ap : a ⊆ s := Finset.filter_subset _ _
  have bp : b ⊆ s := Finset.filter_subset _ _
  let d := ∑ x ∈ a, v x
  have pd : 0 < d := by
    have z := (Finset.sum_pos_iff_of_nonneg (s:=a) (fun x hx ↦ hw x (ap hx))).mp
      (show 0 < ∑ x ∈ a, w x from hit.symm ▸ mul_pos hn hq)
    obtain ⟨x,hx,e⟩ := z
    exact (Finset.sum_pos_iff_of_nonneg (s:=a) (fun y hy ↦ hv y (ap hy))).mpr
      ⟨x,hx,supp x (ap hx) e⟩
  have hitbd := group_cost a w v (fun x hx ↦ hw x (ap hx)) (fun x hx ↦ hv x (ap hx))
    (fun x hx ↦ supp x (ap hx)) hit le_rfl pd
  have fail : ∑ x ∈ b, w x = n*(1-q) := by
    have z := Finset.sum_filter_add_sum_filter_not s A w
    rw [hit,tot] at z
    unfold b
    linarith
  have sm : ∑ x ∈ b, v x ≤ n :=
    (Finset.sum_le_sum_of_subset_of_nonneg bp (fun x hx _ ↦ hv x hx)).trans_eq refmass
  have miss := group_cost b w v (fun x hx ↦ hw x (bp hx)) (fun x hx ↦ hv x (bp hx))
    (fun x hx ↦ supp x (bp hx)) fail sm hn
  rw [mul_div_cancel_left₀ _ hn.ne'] at miss
  have h := add_le_add hitbd miss
  unfold a b at h
  rw [Finset.sum_filter_add_sum_filter_not] at h
  have lg : log (n*q/d) ≤ log (q*M) := by
    apply le_of_mul_le_mul_left _ (mul_pos hn hq)
    linarith
  have lt := (log_le_log_iff (div_pos (mul_pos hn hq) pd) (mul_pos hq hm)).mp lg
  apply le_of_mul_le_mul_left _ hq
  change q*n ≤ q*(M*d)
  rw [mul_comm q n,←mul_assoc]
  exact (div_le_iff₀ pd).mp lt

/-- Transfer a randomized routing law using its marginal and its information cost.
The success parameter may be one. -/
theorem information_limit {η ε : ℝ} (hp : 0 < η) (he : 0 < ε) :
    ∃ R₀ : ℝ, ∀ {n s t k : ℕ} {J V Q : Type} [Fintype J] [Fintype Q]
      (G : Graph (Fin n) V) (b : Bool) (D : J → Machine (Fin n) Q)
      (A : J → Q → Prop) (L : Finset (Bits (Fin n)))
      (w : Bits (Fin n) → J → ℝ) (μ : J → ℝ) (q M : ℝ),
      Fintype.card Q ≤ 2^s → L.Nonempty → 0 < q → 0 < M →
      (∀ x ∈ L, ∀ i, 0 ≤ w x i) → (∀ x ∈ L, ∑ i, w x i = 1) →
      (∀ i, ∑ x ∈ L, w x i = L.card * μ i) →
      (∑ x ∈ L, ∑ i, if selected (D i) t (A i) x then w x i else 0) = L.card * q →
      (∑ x ∈ L, ∑ i, w x i * log (w x i / μ i)) ≤
        L.card * (q*log (q*M)+(1-q)*log (1-q)) →
      (∀ x ∈ L, quartic n x = b) →
      (∀ i x, selected (D i) t (A i) x → G.Short k x) →
      ((events (fun x ↦ G.Short k x ∧ quartic n x ≠ b)).card : ℝ) ≤ (2:ℝ)^((1-η)*n) →
      let R := (n:ℝ)/(s + ((n:ℝ) - logb 2 L.card) + logb 2 M + 2)
      R₀ ≤ R → (3/50-ε)*n*logb 2 R ≤ t := by
  obtain ⟨r,h⟩ := sampling_limit hp he
  refine ⟨r,?_⟩
  intro n s t k J V Q fj fq G b D A L w μ q M size ne hq hm pos norm marg hit info target sound err
  have p : (0:ℝ) < L.card := by exact_mod_cast Finset.card_pos.mpr ne
  have mass : ∑ i, μ i = 1 := by
    apply mul_left_cancel₀ p.ne'
    rw [Finset.mul_sum,mul_one]
    simp_rw [← marg]
    rw [Finset.sum_comm]
    simp [Finset.sum_congr rfl norm]
  have nonneg i : 0 ≤ μ i := by
    apply nonneg_of_mul_nonneg_right _ p
    rw [← marg]
    exact Finset.sum_nonneg fun x hx ↦ pos x hx i
  have support x (hx : x ∈ L) i (u : 0 < w x i) : 0 < μ i := by
    apply pos_of_mul_pos_right _ p.le
    rw [← marg]
    exact (Finset.sum_pos_iff_of_nonneg (fun y hy ↦ pos y hy i)).mpr ⟨x,hx,u⟩
  let P := fun z : Bits (Fin n) × J ↦ selected (D z.2) t (A z.2) z.1
  have bound := independent_mass (L ×ˢ (Finset.univ : Finset J)) P
    (fun z ↦ w z.1 z.2) (fun z ↦ μ z.2) p hq hm
    (fun z hz ↦ pos z.1 (Finset.mem_product.mp hz).1 z.2) (fun z _ ↦ nonneg z.2)
    (fun z hz ↦ support z.1 (Finset.mem_product.mp hz).1 z.2)
    (by rw [Finset.sum_product]; simp [Finset.sum_congr rfl norm])
    (by rw [Finset.sum_product]; simp [mass])
    (by rw [Finset.sum_filter,Finset.sum_product]; exact hit)
    (by rw [Finset.sum_product]; exact info)
  rw [Finset.sum_filter,Finset.sum_product,mul_comm M] at bound
  have v := h (s:=s) G b D A L μ (1/M) size ne (by positivity) mass nonneg target
    (by rw [←div_eq_mul_one_div]; exact (div_le_iff₀ hm).mpr bound) sound err
  rw [one_div_one_div] at v
  exact v


/-- The success bit partitions relative entropy into a success and a failure cost.
    The second reference mass is bounded by the full mass. -/
theorem bit_cost {X : Type} (s : Finset X) (A : X → Prop)
    (w v : X → ℝ) {n q d : ℝ}
    (hn : 0 < n) (hq : 0 < q) (pd : 0 < d)
    (hw : ∀ x ∈ s, 0 ≤ w x) (hv : ∀ x ∈ s, 0 ≤ v x)
    (supp : ∀ x ∈ s, 0 < w x → 0 < v x)
    (tot : ∑ x ∈ s, w x = n) (refmass : ∑ x ∈ s, v x = n)
    (hit : ∑ x ∈ s.filter A, w x = n*q) (cap : ∑ x ∈ s.filter A, v x ≤ d) :
    q * (logb 2 n - logb 2 d) + q * logb 2 q + (1-q)*logb 2 (1-q) ≤
    (∑ x ∈ s, w x * log (w x/v x)) / n / log 2 := by
  let a := s.filter A
  let b := s.filter (fun x ↦ ¬ A x)
  have ap : a ⊆ s := Finset.filter_subset _ _
  have bp : b ⊆ s := Finset.filter_subset _ _
  have u := group_cost a w v (fun x hx ↦ hw x (ap hx)) (fun x hx ↦ hv x (ap hx))
    (fun x hx ↦ supp x (ap hx)) hit cap pd
  have fail : ∑ x ∈ b, w x = n*(1-q) := by
    have z := Finset.sum_filter_add_sum_filter_not s A w
    rw [hit,tot] at z
    unfold b
    linarith
  have sm : ∑ x ∈ b, v x ≤ n :=
    (Finset.sum_le_sum_of_subset_of_nonneg bp (fun x hx _ ↦ hv x hx)).trans_eq refmass
  have t := group_cost b w v (fun x hx ↦ hw x (bp hx)) (fun x hx ↦ hv x (bp hx))
    (fun x hx ↦ supp x (bp hx)) fail sm hn
  rw [mul_div_cancel_left₀ _ hn.ne'] at t
  have h := add_le_add u t
  unfold a b at h
  rw [Finset.sum_filter_add_sum_filter_not, log_div (by positivity) pd.ne',
    log_mul hn.ne' hq.ne'] at h
  have p : 0 < log 2 := log_pos (by norm_num)
  unfold logb
  rw [le_div_iff₀ p,le_div_iff₀ hn]
  refine le_trans (le_of_eq ?_) h
  field_simp
  ring

/-- When the state prediction bound applies, no one selector can select
    more than the sum of the graph's error budget and the bias allowance. -/
theorem list_size {V : Type} (G : Graph (Fin N) V) (b : Bool)
    {k d : ℕ} (D : Machine (Fin N) Q) (A : Q → Prop) (L : Finset (Bits (Fin N)))
    (hn : 0 < N) (hb : 0 < B) (size : Fintype.card Q ≤ 2^S)
    (target : ∀ x ∈ L, quartic N x = b)
    (sound : ∀ x, selected D T A x → G.Short k x)
    (err : ((events (fun x ↦ G.Short k x ∧ quartic N x ≠ b)).card : ℝ) ≤ (2:ℝ)^N / 2^d)
    (short : let r := (N / (S+B)).log2
             50*T + 3*N*(512+7*r.log2) ≤ 3*N*r) :
    ((L.filter (selected D T A)).card : ℝ) ≤ 11 * ((2:ℝ)^N / 2^(min B d)) := by
  have h : stateBias D (quartic N) T Finset.univ.toList ≤ 10*((2:ℚ)^B)⁻¹ :=
    le_of_not_gt fun v ↦ (not_lt_of_ge short) (MainTheorems.finite_bias hn hb D size v)
  have f := (gap_le D A b T).trans (mul_le_mul_of_nonneg_left h (by positivity))
  have z := (Rat.cast_le (K := ℝ)).mpr f
  push_cast at z
  have u : ((L.filter (selected D T A)).card : ℝ) ≤
      (events (fun x ↦ selected D T A x ∧ quartic N x = b)).card := by
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hx,m⟩ := Finset.mem_filter.mp hx
    simpa only [events,Finset.mem_filter,Finset.mem_univ,true_and] using And.intro m (target x hx)
  have v : ((events (fun x ↦ selected D T A x ∧ quartic N x ≠ b)).card : ℝ) ≤ 2^N / (2:ℝ)^d := by
    refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) err
    intro x hx
    simp only [events,Finset.mem_filter,Finset.mem_univ,true_and] at *
    exact ⟨sound x hx.1,hx.2⟩
  have bound (j : ℕ) (hj : min B d ≤ j) :
      (2:ℝ)^N / 2^j ≤ (2:ℝ)^N / 2^(min B d) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ (by norm_num) hj)
  simp only [div_eq_mul_inv] at *
  linarith only [u,v,z,bound B (min_le_left _ _),bound d (min_le_right _ _)]

/-- Information in a randomized choice, measured in bits. The selector time T
    and the acceptance cutoff k of the graph are independent parameters. -/
theorem information_bits {n s t k d : ℕ} {J V : Type} [Fintype J]
    (G : Graph (Fin n) V) (b : Bool) (D : J → Machine (Fin n) Q)
    (A : J → Q → Prop) (L : Finset (Bits (Fin n)))
    (w : Bits (Fin n) → J → ℝ) (μ : J → ℝ) (q : ℝ)
    (hn : 0 < n) (hb : 0 < B) (size : Fintype.card Q ≤ 2^s) (ne : L.Nonempty) (hq : 0 < q)
    (pos : ∀ x ∈ L, ∀ i, 0 ≤ w x i) (norm : ∀ x ∈ L, ∑ i, w x i = 1)
    (marg : ∀ i, ∑ x ∈ L, w x i = L.card * μ i)
    (hit : (∑ x ∈ L, ∑ i, if selected (D i) t (A i) x then w x i else 0) = L.card * q)
    (target : ∀ x ∈ L, quartic n x = b)
    (sound : ∀ i x, selected (D i) t (A i) x → G.Short k x)
    (err : ((events (fun x ↦ G.Short k x ∧ quartic n x ≠ b)).card : ℝ) ≤ (2:ℝ)^n / 2^d)
    (short : let r := (n / (s+B)).log2
             50*t + 3*n*(512+7*r.log2) ≤ 3*n*r) :
    q * ((min B d : ℕ) - ((n:ℝ) - logb 2 L.card) - logb 2 11) +
       q * logb 2 q + (1-q)*logb 2 (1-q) ≤
       (∑ x ∈ L, ∑ i, w x i * log (w x i / μ i)) / L.card / log 2 := by
  have p : (0:ℝ) < L.card := by exact_mod_cast Finset.card_pos.mpr ne
  have mass : ∑ i, μ i = 1 := by
    apply mul_left_cancel₀ p.ne'
    rw [Finset.mul_sum,mul_one]
    simp_rw [← marg]
    rw [Finset.sum_comm]
    simp [Finset.sum_congr rfl norm]
  have nonneg i : 0 ≤ μ i := by
    apply nonneg_of_mul_nonneg_right _ p
    rw [← marg]
    exact Finset.sum_nonneg fun x hx ↦ pos x hx i
  have support x (hx : x ∈ L) i (u : 0 < w x i) : 0 < μ i := by
    apply pos_of_mul_pos_right _ p.le
    rw [← marg]
    exact (Finset.sum_pos_iff_of_nonneg (fun y hy ↦ pos y hy i)).mpr ⟨x,hx,u⟩
  let P := fun z : Bits (Fin n) × J ↦ selected (D z.2) t (A z.2) z.1
  let C := 11 * ((2:ℝ)^n / 2^(min B d))
  have cap : (∑ z ∈ (L ×ˢ (Finset.univ : Finset J)).filter P, μ z.2) ≤ C := by
    rw [Finset.sum_filter, Finset.sum_product,Finset.sum_comm]
    calc
      _ ≤ ∑ i, C * μ i := by
        apply Finset.sum_le_sum
        intro i _
        simp only [P,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (list_size G b (D i) (A i) L hn hb size target (sound i) err short) (nonneg i)
      _ = _ := by rw [← Finset.mul_sum,mass,mul_one]
  have bound := bit_cost (L ×ˢ (Finset.univ : Finset J)) P
    (fun z ↦ w z.1 z.2) (fun z ↦ μ z.2) p hq (show 0 < C by unfold C; positivity)
    (fun z hz ↦ pos z.1 (Finset.mem_product.mp hz).1 z.2) (fun z _ ↦ nonneg z.2)
    (fun z hz ↦ support z.1 (Finset.mem_product.mp hz).1 z.2)
    (by rw [Finset.sum_product]; simp [Finset.sum_congr rfl norm])
    (by rw [Finset.sum_product]; simp [mass])
    (by rw [Finset.sum_filter,Finset.sum_product]; exact hit) cap
  have e : logb 2 C = logb 2 11 + n - (min B d : ℕ) := by
    have h : 0 < log 2 := log_pos (by norm_num)
    unfold logb C
    rw [log_mul (by norm_num) (by positivity),log_div (by positivity) (by positivity),
      log_pow,log_pow]
    field_simp
    ring
  rw [Finset.sum_product,e] at bound
  convert bound using 1
  ring

end Branching.Program.Selectors
end
