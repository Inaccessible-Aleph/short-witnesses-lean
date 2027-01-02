import RecordPrediction

/-!
# What a short computation must hide

One partition exposes three constraints on the same class. The last sections
combine the midpoint estimates with the difficulty of certifying low load
and give the time bound for graphs with few matching words.
-/

noncomputable section
namespace Branching.Program.SuperlinearTime
open Finset Real TraceBias ThreeReturns ThreeReturns.Walk Family.Canonical
open Witness Witness.Graph ClockEntropy ThreeReturns.Mixture
open scoped Classical
variable {N p t T D m : ℕ} {Q : Type} {G : Graph (Fin N) Q}
  {B L : Finset (Bits (Fin N))} {b : Bool} {S j : ℝ}

/-- The same number of slots permits all three prediction estimates. -/
theorem common_slots {a : ℝ} (hn : 5 ≤ N)
    (ha : 10^7 * (1 + (T:ℝ)/N) ≤ a) :
    ∃ d p : ℕ, 0 < d ∧ 0 < p ∧
      1024 * (T:ℝ) ≤ d * ((N/5:ℕ):ℝ) ∧ exp (16*d) ≤ (p:ℝ) ∧
      log (20*p) + 204 + 432*d ≤ a := by
  have np : (0:ℝ) < N := by positivity
  have h9 : (N:ℝ) ≤ 9*((N/5:ℕ):ℝ) := by exact_mod_cast (show N ≤ 9*(N/5) by omega)
  let d := ⌈9216 * (T:ℝ)/N⌉₊ + 1
  let p := ⌈exp (16*d)⌉₊
  have dp : 0 < d := Nat.succ_pos _
  have dn : 9216 * (T:ℝ)/N ≤ d := (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  have dm : (d:ℝ) ≤ 9216 * (T:ℝ)/N + 2 := by
    unfold d
    push_cast
    linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ 9216 * (T:ℝ)/N)]
  have pp : 0 < p := Nat.ceil_pos.mpr (exp_pos _)
  refine ⟨d,p,dp,pp,?_,Nat.le_ceil _,?_⟩
  · linarith only [(div_le_iff₀ np).mp dn,
      mul_le_mul_of_nonneg_left h9 (Nat.cast_nonneg (α:=ℝ) d)]
  have lp : log (20*p) ≤ 40 + 16*d := by
    apply (log_le_iff_le_exp (by positivity)).mpr
    rw [exp_add]
    have e : (p:ℝ) < exp (16*d) + 1 := Nat.ceil_lt_add_one (exp_pos _).le
    have g : (1:ℝ) ≤ exp (16*d) := one_le_exp (by positivity)
    linarith only [e,g,mul_le_mul_of_nonneg_right (add_one_le_exp 40)
      (exp_pos (16*d)).le]
  rw [mul_div_assoc] at dm
  linarith only [ha,lp,dm,show (0:ℝ) ≤ (T:ℝ)/N by positivity]

end Branching.Program.SuperlinearTime
end

noncomputable section
namespace Branching.Program.SuperlinearTime
open Finset Real TraceBias ThreeReturns ThreeReturns.Walk Family.Canonical
open Witness Witness.Graph ClockEntropy ThreeReturns.Mixture
open scoped Classical
variable {N p t T D m : ℕ} {Q : Type} {G : Graph (Fin N) Q}
  {B L : Finset (Bits (Fin N))} {b : Bool} {S j : ℝ}

/-- One slot count works for every sufficiently large endpoint class.
The choices of colors and subsets can differ among the three estimates. -/
def predictionRates (P : Partition G L T p) (t : ℕ) (j g a : ℝ) : Prop :=
  let l (m : ℕ) := log (((N/5:ℕ):ℝ)/m)
  (∃ m, 0 < m ∧ l m ≤ a ∧ g/7-a ≤ j/7-33-2*l m ∧
    stableLists P.domain P.word P.tested p m t j) ∧
  (∃ m, 0 < m ∧ l m ≤ a ∧ 5*g/34-a ≤ 5*(j-215)/34-3-2*l m ∧
    refinedLists P.domain P.word P.tested p m t j) ∧
  (∃ m, 0 < m ∧ l m ≤ a ∧ g-a ≤ j-201-14*l m ∧
    predictionCosts P m t j)

/-- Eliminating the parameters of the coloring and both loss estimates. -/
theorem prediction_at_slots [Fintype Q] {d : ℕ} {a : ℝ}
    (hn : 5 ≤ N) (hd : D ≤ N) (ne : L.Nonempty)
    (ok : ∀ x ∈ L, quartic N x = b ∧ G.Short T x)
    (space : (Fintype.card Q:ℝ) ≤ (2:ℝ)^S)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D))
    (dp : 0 < d) (pp : 0 < p) (time : 1024 * (T:ℝ) ≤ d * ((N/5:ℕ):ℝ))
    (big : exp (16*d) ≤ (p:ℝ))
    (cost : log (20*p) + 204 + 432*d ≤ a) (gap : a ≤ log (budgetRatio N D S L.card))
    (P : Partition G L T p) (size : L.card ≤ Fintype.card Q ^ p * P.domain.card) :
    let g := log (budgetRatio N D S L.card)
    predictionRates P ⌈p * (S + deficit N L.card + 2)⌉₊ (g-log (20*p)) g a ∧
      (D:ℝ)*exp (-(432*d)) ≤ matchingCharge P.domain P.word p := by
  intro g
  let j := g - log (20*p)
  have small : (0:ℝ) ≤ log (20*p) :=
    log_nonneg (by linarith [show (1:ℝ) ≤ p by exact_mod_cast pp])
  have gpos : 0 < g := by linarith [Nat.cast_nonneg (α:=ℝ) d]
  have hj : 8 ≤ j := by
    unfold j
    linarith
  have hn' : 0 < budgetRatio N D S L.card := by
    have nn : 0 ≤ budgetRatio N D S L.card := by
      unfold budgetRatio
      exact div_nonneg (by positivity) (by linarith [nonnegativeSpace G space,deficit_nonneg L ne])
    exact lt_of_le_of_ne nn (fun e ↦ gpos.ne (by unfold g; rw [← e,log_zero]))
  have room : 20 * (p:ℝ) * exp j ≤ budgetRatio N D S L.card := by
    rw [show j = log (budgetRatio N D S L.card) - log (20*p) by rfl,
      exp_sub,exp_log hn',exp_log (by positivity),mul_div_cancel₀ _ (by positivity)]
  have u : p * exp j ≤ budgetRatio N D S L.card := by
    linarith [show 0 ≤ (p:ℝ) * exp j by positivity]
  have fit : 128 * (T:ℝ) ≤ d * ((N/5:ℕ):ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) T]
  have exactRoom : p * exp (432*d) ≤ budgetRatio N D S L.card := by
    refine le_trans ?_ u
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
      unfold j
      linarith)) (by positivity)
  refine ⟨⟨?_,?_,?_⟩,words_necessary hn hd ne ok space err dp fit big exactRoom P size⟩
  · obtain ⟨m,mp,cost,bound⟩ := word_predictions hn hd ne ok space err dp fit big hj u P size
    exact ⟨m,mp,by linarith,by linarith,bound⟩
  · obtain ⟨m,mp,cost,bound⟩ := refined_predictions hn hd ne ok space err dp time big hj room P size
    exact ⟨m,mp,by linarith,by linarith,bound⟩
  · obtain ⟨m,mp,cost,bound⟩ := forecast_bounds hn hd ne ok space err dp fit big hj u P size
    exact ⟨m,mp,by linarith,by linarith,bound⟩

end Branching.Program.SuperlinearTime
end

noncomputable section
namespace Branching.Program.SuperlinearTime
open Finset Real TraceBias ThreeReturns ThreeReturns.Walk Family.Canonical
open Witness Witness.Graph ClockEntropy ThreeReturns.Mixture
open scoped Classical
variable {N p t T D m : ℕ} {Q : Type} {G : Graph (Fin N) Q}
  {B L : Finset (Bits (Fin N))} {b : Bool} {S j : ℝ}


/-- Counts distinct matching test strings, regardless of the number of silent walks. -/
def fewWords (G : Graph (Fin N) Q) (a : ℕ) (c : ℝ) :=
  ∀ q q' z (W : Finset (Word (Fin N))),
    (∀ w ∈ W, G.Piece a q q' w ∧ Fits z w) → (W.card : ℝ) ≤ exp c

/-- The pair of vertices for a slot is independent of the selected input. -/
theorem common_pair {q : Q} {l : List ℕ} {ts : List Q} {a : ℕ}
    {f : Bits (Fin N) → ℕ → Word (Fin N)}
    (ok : ∀ x ∈ L, G.reads x (f x) q l ts) (ne : L.Nonempty)
    (cap : ∀ u ∈ l, u ≤ a) {i : ℕ} (hi : i < l.length) :
    ∃ v v', ∀ x ∈ L, G.Piece a v v' (f x i) := by
  induction l generalizing q ts with
  | nil => simp at hi
  | cons u l ih =>
    cases ts with
    | nil =>
      obtain ⟨x,hx⟩ := ne
      simpa [reads] using ok x hx
    | cons z ts =>
      simp only [reads] at ok
      by_cases e : i = l.length
      · subst i
        exact ⟨q,z,fun x hx ↦ ⟨(ok x hx).1.1,(ok x hx).1.2.trans
          (cap u List.mem_cons_self)⟩⟩
      · simp only [List.length_cons] at hi
        exact ih (q:=z) (ts:=ts) (fun x hx ↦ (ok x hx).2.2)
          (fun v hv ↦ cap v (List.mem_cons_of_mem _ hv)) (by omega)

end Branching.Program.SuperlinearTime
end

noncomputable section
namespace Branching.Program.SuperlinearTime
open Finset Real TraceBias ThreeReturns ThreeReturns.Walk Family.Canonical
open Witness Witness.Graph ClockEntropy ThreeReturns.Mixture
open scoped Classical
variable {N p t T D m : ℕ} {Q : Type} {G : Graph (Fin N) Q}
  {B L : Finset (Bits (Fin N))} {b : Bool} {S j : ℝ}


/-- Control of the matching volume uses no bound on the number of complete paths. -/
theorem matching_cap (P : Partition G L T p) {c : ℝ} (hc : 0 ≤ c)
    (few : fewWords G ((T+p-1)/p) c) :
    matchingCharge P.domain P.word p ≤ p*c := by
  have live : 0 < matchVolume P.domain P.word p := by
    rw [← P.matching_volume]
    exact lt_of_lt_of_le (by positivity) (volume_pos _ _ _ _)
  have bound : (matchVolume P.domain P.word p:ℝ) ≤
      ∑ _ : Bits (Fin N), ∏ _ : Fin p, exp c := by
    simp only [matchVolume,Nat.cast_sum,Nat.cast_prod,Nat.cast_max,Nat.cast_one]
    refine (sum_le_sum (g:=fun _ ↦ ∏ _ : Fin p, exp c) ?_).trans (by simp [Bits])
    intro z _
    apply prod_le_prod₀
    · intros
      positivity
    intro i _
    refine max_le (one_le_exp hc) ?_
    obtain ⟨q,q',h⟩ := common_pair P.valid P.nonempty P.limit
      (i:=i.val) (by rw [P.length];exact i.isLt)
    apply few q q' z
    intro w hw
    let _ : DecidableEq (Fin N) := fun a b ↦ Classical.propDecidable (a = b)
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    exact ⟨h x (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
  simp [Bits] at bound
  rw [matchingCharge,sub_le_iff_le_add]
  refine (log_le_log (by exact_mod_cast live) bound).trans ?_
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_exp]
  linarith

end Branching.Program.SuperlinearTime
end

noncomputable section
namespace Branching.Program.SuperlinearTime
open Finset Real TraceBias ThreeReturns ThreeReturns.Walk Family.Canonical
open Witness Witness.Graph ClockEntropy ThreeReturns.Mixture
open scoped Classical
variable {N p t T D m : ℕ} {Q : Type} {G : Graph (Fin N) Q}
  {B L : Finset (Bits (Fin N))} {b : Bool} {S j : ℝ}


/-- In the square-root choice of slot count, the exponent is linear in the time per bit. -/
theorem root_slots [Fintype Q]
    (hn : 5 ≤ N) (hd : D ≤ N) (ne : L.Nonempty)
    (ok : ∀ x ∈ L, quartic N x = b ∧ G.Short T x)
    (space : (Fintype.card Q:ℝ) ≤ (2:ℝ)^S)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D))
    (gap : 2 * 10^7 * (1 + (T:ℝ)/N) ≤ log (budgetRatio N D S L.card)) :
    let p := ⌊√(budgetRatio N D S L.card)⌋₊
    0 < p ∧ ∀ P : Partition G L T p, L.card ≤ Fintype.card Q ^ p * P.domain.card →
      (D:ℝ) * exp (-(10^7 * (1 + (T:ℝ)/N))) ≤ matchingCharge P.domain P.word p := by
  intro p
  let g := log (budgetRatio N D S L.card)
  have sp := nonnegativeSpace G space
  have de := deficit_nonneg L ne
  have gp : 0 < g := lt_of_lt_of_le (by positivity) gap
  have pos : 0 < budgetRatio N D S L.card := by
    have nn : 0 ≤ budgetRatio N D S L.card := by
      unfold budgetRatio
      exact div_nonneg (by positivity) (by linarith)
    exact lt_of_le_of_ne nn (fun e ↦ gp.ne (by unfold g; rw [← e,log_zero]))
  obtain ⟨d,r,dp,rp,time,big,fee⟩ :=
    common_slots hn (le_refl (10^7 * (1 + (T:ℝ)/N)))
  have small : 0 ≤ log (20*r) :=
    log_nonneg (by linarith [show (1:ℝ) ≤ r by exact_mod_cast rp])
  have pc : exp (g/2) = √(budgetRatio N D S L.card) := by
    rw [exp_half,show g = log (budgetRatio N D S L.card) from rfl,exp_log pos]
  have large : exp (16*d) ≤ (p:ℝ) := by
    have n : (2:ℝ) * exp (16*d) ≤ exp (g/2) := by
      refine le_trans (b := exp (1 + 16*d)) ?_ (exp_le_exp.mpr ?_)
      · rw [exp_add]
        exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp 1]) (exp_pos _).le
      · unfold g
        linarith [Nat.cast_nonneg (α:=ℝ) d]
    rw [pc] at n
    have e : √(budgetRatio N D S L.card) < (p:ℝ)+1 := Nat.lt_floor_add_one _
    linarith [one_le_exp (by positivity : 0 ≤ (16:ℝ)*d)]
  have pp : 0 < p := by exact_mod_cast ((exp_pos _).trans_le large)
  refine ⟨pp,?_⟩
  intro P size
  have room : p * exp (432*d) ≤ budgetRatio N D S L.card := by
    refine le_trans (b := √(budgetRatio N D S L.card)^2) ?_ (sq_sqrt pos.le).le
    rw [pow_two]
    exact mul_le_mul (Nat.floor_le (by positivity)) (pc ▸ exp_le_exp.mpr
      (show (432:ℝ)*d ≤ g/2 by unfold g;linarith)) (exp_pos _).le (by positivity)
  apply le_trans _ (words_necessary hn hd ne ok space err dp
    (by linarith [Nat.cast_nonneg (α:=ℝ) T]) large room P size)
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by positivity)

end Branching.Program.SuperlinearTime
end

noncomputable section
namespace Branching.Program.SuperlinearTime
open Finset Real TraceBias ThreeReturns ThreeReturns.Walk Family.Canonical
open Witness Witness.Graph ClockEntropy ThreeReturns.Mixture
open scoped Classical
variable {N p t T D m : ℕ} {Q : Type} {G : Graph (Fin N) Q}
  {B L : Finset (Bits (Fin N))} {b : Bool} {S j : ℝ}


/-- Every unit by which the log of the volume falls below log D costs time. -/
theorem volume_deadline [Fintype Q] {a : ℝ}
    (hn : 5 ≤ N) (hd : D ≤ N) (ne : L.Nonempty)
    (ok : ∀ x ∈ L, quartic N x = b ∧ G.Short T x)
    (space : (Fintype.card Q:ℝ) ≤ (2:ℝ)^S)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D))
    (scale : 2*10^7 ≤ a) (gap : 2*a ≤ log (budgetRatio N D S L.card))
    (cap : let p := ⌊√(budgetRatio N D S L.card)⌋₊
           ∀ P : Partition G L T p, L.card ≤ Fintype.card Q ^ p * P.domain.card →
             matchingCharge P.domain P.word p ≤ D * exp (-a)) :
    (N:ℝ)*a/(2*10^7) ≤ T := by
  by_contra! slow
  have np : (0:ℝ) < N := by positivity
  have small : 10^7 * (1 + (T:ℝ)/N) < a := by
    rw [mul_add,← mul_div_assoc,← lt_sub_iff_add_lt',div_lt_iff₀ np]
    linarith only [lt_div_iff₀ (show (0:ℝ)<2*10^7 by norm_num) |>.mp slow,
      mul_le_mul_of_nonneg_right scale np.le]
  obtain ⟨pp,large⟩ := root_slots hn hd ne ok space err (by linarith)
  obtain ⟨P,size⟩ := partition_size ne (fun x hx ↦ (ok x hx).2) pp
  have dp : 0 < D := by
    by_contra! e
    simp [budgetRatio,show D=0 by omega] at gap
    linarith
  exact not_lt_of_ge ((large P size).trans (cap P size))
    (mul_lt_mul_of_pos_left (exp_lt_exp.mpr (by linarith)) (by positivity))

end Branching.Program.SuperlinearTime
end

noncomputable section
namespace Branching.Program.SuperlinearTime
open Finset Real TraceBias ThreeReturns ThreeReturns.Walk Family.Canonical
open Witness Witness.Graph ClockEntropy ThreeReturns.Mixture
open scoped Classical
variable {N p t T D m : ℕ} {Q : Type} {G : Graph (Fin N) Q}
  {B L : Finset (Bits (Fin N))} {b : Bool} {S j : ℝ}


/-- Even a factor of R^(1/4) in the exponent of the word count is affordable. -/
theorem few_deadline [Fintype Q]
    (hn : 5 ≤ N) (hd : D ≤ N) (ne : L.Nonempty)
    (ok : ∀ x ∈ L, quartic N x = b ∧ G.Short T x)
    (space : (Fintype.card Q:ℝ) ≤ (2:ℝ)^S)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D))
    (gap : 8*10^7 ≤ log (budgetRatio N D S L.card))
    (few : let g := log (budgetRatio N D S L.card)
           let p := ⌊√(budgetRatio N D S L.card)⌋₊
           fewWords G ((T+p-1)/p) ((S + deficit N L.card + 2) * exp (g/4))) :
    (N:ℝ) * log (budgetRatio N D S L.card) / (8*10^7) ≤ T := by
  let g := log (budgetRatio N D S L.card)
  let a := S + deficit N L.card + 2
  have ha : 0 < a := by
    unfold a
    linarith [nonnegativeSpace G space,deficit_nonneg L ne]
  have pos : 0 < budgetRatio N D S L.card := by
    have nn : 0 ≤ budgetRatio N D S L.card := div_nonneg (by positivity) ha.le
    exact lt_of_le_of_ne nn (fun e ↦ by rw [←e,log_zero] at gap;norm_num at gap)
  have ratio : exp g = (D:ℝ)/a := exp_log pos
  change (N:ℝ) * g / (8*10^7) ≤ _
  rw [show (N:ℝ)*g/(8*10^7) = N*(g/4)/(2*10^7) by ring]
  apply volume_deadline hn hd ne ok space err (by unfold g;linarith) (by unfold g;linarith)
  intro p P _
  apply le_trans (matching_cap P (mul_nonneg ha.le (exp_pos _).le) few)
  have ep : (p:ℝ) ≤ exp (g/2) := by
    rw [exp_half,show exp g = budgetRatio N D S L.card from exp_log pos]
    exact Nat.floor_le (by positivity)
  refine (mul_le_mul_of_nonneg_right ep (mul_nonneg ha.le (exp_pos (g/4)).le)).trans ?_
  calc
    _ = exp (g/2 + g/4) * a := by rw [exp_add];ring
    _ ≤ (D:ℝ) * exp (-(g/4)) := by
      apply le_of_eq
      rw [show g/2+g/4 = g + -(g/4) by ring,exp_add,ratio]
      field_simp

end Branching.Program.SuperlinearTime
end

noncomputable section
namespace Branching.Program.SuperlinearTime
open Finset Real TraceBias ThreeReturns ThreeReturns.Walk Family.Canonical
open Witness Witness.Graph ClockEntropy ThreeReturns.Mixture
open scoped Classical
variable {N p t T D m : ℕ} {Q : Type} {G : Graph (Fin N) Q}
  {B L : Finset (Bits (Fin N))} {b : Bool} {S j : ℝ}


set_option exponentiation.threshold 400
variable {K : ℕ}

/-- A common number of slots with room for a long certificate search. -/
theorem joint_parameters (kp : 1 ≤ K) {R : ℝ} (rp : 0 < R)
    (gap : 4 * (2^240 * K) ≤ log R) :
    let a := (2:ℝ)^240 * K
    let p := ⌈exp (2*a)⌉₊
    let h := ⌊R * exp (-(4*a))⌋₊
    0 < p ∧ 0 < h ∧ exp (2*(2^228*(1+1024*K))) ≤ (p:ℝ) ∧
      exp (16*((9216*K:ℕ):ℝ)) ≤ (p:ℝ) ∧
      log (20*p) + 204 + 432*((9216*K:ℕ):ℝ) ≤ 4*a ∧
      exp (2^228*(1+1024*K))*h*p ≤ R := by
  intro a p h
  have k1 : (1:ℝ) ≤ K := by exact_mod_cast kp
  have ap : 100 ≤ a := by unfold a;linarith
  have pp : 0 < p := Nat.ceil_pos.mpr (exp_pos _)
  have hp : 0 < h := Nat.floor_pos.mpr (by
    rw [← exp_log rp,← exp_add]
    exact one_le_exp (by unfold a; linarith))
  have sl : (2:ℝ)^228*(1+1024*K) ≤ a := by unfold a;linarith
  have low : exp (2*a) ≤ (p:ℝ) := Nat.le_ceil _
  have high : 20*p ≤ exp (3*a) := by
    rw [show 3*a = a+2*a by ring,exp_add]
    have h1 : (p:ℝ) < exp (2*a)+1 := Nat.ceil_lt_add_one (exp_pos _).le
    have h2 : 1 ≤ exp (2*a) := one_le_exp (by linarith)
    linarith [mul_le_mul_of_nonneg_right (show 40 ≤ exp a by linarith [add_one_le_exp a])
      (exp_pos (2*a)).le]
  refine ⟨pp,hp,(exp_le_exp.mpr (by linarith)).trans low,
    (exp_le_exp.mpr ?_).trans low,?_,?_⟩
  · push_cast
    unfold a
    linarith
  · have price := (log_le_iff_le_exp (by positivity)).mpr high
    push_cast
    unfold a at price ⊢
    linarith
  · have pc : (p:ℝ) ≤ exp (3*a) := by linarith [Nat.cast_nonneg (α:=ℝ) p]
    have hc : (h:ℝ) ≤ R * exp (-(4*a)) := Nat.floor_le (by positivity)
    refine (mul_le_mul (mul_le_mul (exp_le_exp.mpr sl) hc (by positivity) (by positivity))
      pc (by positivity) (by positivity)).trans ?_
    rw [show exp a * (R * exp (-(4*a))) * exp (3*a) =
      R * (exp a * exp (-(4*a)) * exp (3*a)) by ring,←exp_add,←exp_add]
    simp [show a + -(4*a) + 3*a = 0 by ring]

end Branching.Program.SuperlinearTime
end

noncomputable section
namespace Branching.Program.SuperlinearTime
open Finset Real TraceBias ThreeReturns ThreeReturns.Walk Family.Canonical
open Witness Witness.Graph ClockEntropy ThreeReturns.Mixture
open scoped Classical
variable {N p t T D m : ℕ} {Q : Type} {G : Graph (Fin N) Q}
  {B L : Finset (Bits (Fin N))} {b : Bool} {S j : ℝ}


set_option exponentiation.threshold 400
variable {K : ℕ}

/-- Midpoint entropy, list bounds, matching volume and hard light sites on the
same endpoint class. The three experiments may make different color choices. -/
theorem prediction_rates [Fintype Q]
    (hn : 5 ≤ N) (hd : D ≤ N) (ne : L.Nonempty)
    (ok : ∀ x ∈ L, quartic N x = b ∧ G.Short T x)
    (space : (Fintype.card Q:ℝ) ≤ (2:ℝ)^S)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D))
    (kp : 1 ≤ K) (budget : T ≤ K*N)
    (gap : 4 * (2^240 * K) ≤ log (budgetRatio N D S L.card)) :
    let a := (2:ℝ)^240 * K
    let R := budgetRatio N D S L.card
    let p := ⌈exp (2*a)⌉₊
    let h := ⌊R * exp (-(4*a))⌋₊
    0 < p ∧ 0 < h ∧
    (∃ A : Partition G L T p, L.card ≤ Fintype.card Q ^ p * A.domain.card) ∧
    ∀ P : Partition G L T p, L.card ≤ Fintype.card Q ^ p * P.domain.card →
      predictionRates P ⌈p * (S + deficit N L.card + 2)⌉₊
        (log R-log (20*p)) (log R) (4*a) ∧
      (D:ℝ) * exp (-(432*((9216*K:ℕ):ℝ))) ≤ matchingCharge P.domain P.word p ∧
      ∃ i, P.domain.card*(N/5) < 64 * unrecognized (originalLines P)
        (univ.map (threePools N i)) h (1024*K) := by
  intro a R p h
  have cost : 0 < S + deficit N L.card + 2 := by
    linarith [nonnegativeSpace G space,deficit_nonneg L ne]
  have rp : 0 < R := by
    have nn : 0 ≤ R := div_nonneg (by positivity) cost.le
    have k1 : (1:ℝ) ≤ K := by exact_mod_cast kp
    exact lt_of_le_of_ne nn (fun e ↦ by change _ ≤ log R at gap;rw [←e,log_zero] at gap;linarith)
  obtain ⟨pp,hp,big,fit,fee,room⟩ := joint_parameters kp rp gap
  refine ⟨pp,hp,partition_size ne (fun x hx ↦ (ok x hx).2) pp,?_⟩
  intro P size
  have tb : (T:ℝ) ≤ 9*K*((N/5:ℕ):ℝ) := by
    have z : N ≤ 9*(N/5) := by omega
    exact_mod_cast budget.trans (by rw [mul_comm 9,mul_assoc];exact Nat.mul_le_mul_left K z)
  have time : 1024*(T:ℝ) ≤ ((9216*K:ℕ):ℝ) * ((N/5:ℕ):ℝ) := by
    push_cast
    linarith
  obtain ⟨rates,high⟩ :=
    prediction_at_slots hn hd ne ok space err (by omega) pp time fit fee gap P size
  refine ⟨rates,high,hard_to_recognize ne hn hd ok err space P size hp (by positivity)
    (by linarith [Nat.cast_nonneg (α:=ℝ) T]) big ((le_div_iff₀ cost).mp room)⟩

end Branching.Program.SuperlinearTime
end
