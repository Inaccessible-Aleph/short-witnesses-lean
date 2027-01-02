import UnequalReturns

/-!
# Posterior entropy and list prediction

The pointwise bound on return probabilities survives further restriction.
A single choice of view works for all start-dependent laws, all further
subsets and all list widths averaged over the ambient cube.
-/

noncomputable section
namespace Branching.ThreeReturns.Trial
open Real Finset Program.ClockEntropy
open scoped Classical
variable {X D Y C : Type} [Fintype D] [Fintype Y] [Fintype C] {B V : Finset X}

omit [Fintype Y] [Fintype C] in
/-- Restricting the set of incoming starts can only decrease the number of pairs. -/
theorem pairs_mono (sub : V ⊆ B) (m : X → D → Y) (x : X) :
    pairs V m x ≤ pairs B m x := by
  refine sum_le_sum fun d _ ↦ ?_
  unfold arrivals push
  exact sum_le_sum_of_subset_of_nonneg sub fun _ _ _ ↦
    sum_nonneg fun _ _ ↦ by split <;> norm_num

omit [Fintype C] in
/-- A pointwise mass cap and a bound on pairs control the squared image masses. -/
theorem joint_square (Q : Trial V D) (m : X → D → Y)
    {k l : ℝ} (cap : ∀ x ∈ V, ∀ d, Q.q x d ≤ k)
    (price : ∀ x ∈ V, pairs V m x ≤ l) :
    ∑ y, push V m Q.q y ^ 2 ≤ k^2 * (V.card * l) := by
  have pt (z : Y) : push V m Q.q z ≤ k * arrivals V m z := by
    unfold arrivals push
    simp only [mul_sum]
    refine sum_le_sum fun x hx ↦ sum_le_sum fun d _ ↦ ?_
    split <;> simp [cap x hx d]
  have sq (z : Y) : push V m Q.q z ^ 2 ≤ k^2 * (arrivals V m z * arrivals V m z) := by
    rw [← pow_two,← mul_pow]
    exact pow_le_pow_left₀ (push_nonneg m Q.nonneg _) (pt z) _
  refine (sum_le_sum (s:=univ) fun z _ ↦ sq z).trans ?_
  rw [← mul_sum]
  have e := push_sum (B:=V) m (fun _ _ ↦ 1) (arrivals V m)
  simp only [one_mul] at e
  apply mul_le_mul_of_nonneg_left _ (_root_.sq_nonneg _)
  refine e.le.trans ?_
  simpa [pairs] using sum_le_sum price

end Branching.ThreeReturns.Trial
end

noncomputable section
namespace Branching.ThreeReturns.Trial
open Real Finset Program.ClockEntropy
open scoped Classical
variable {X D Y C : Type} [Fintype D] [Fintype Y] [Fintype C] {B V : Finset X}
variable (Q : Trial V D) (m : X → D → Y × C)

/-- This includes averaged, rather than only worst-case, list lengths. -/
def success (R : Y → Finset C) :=
  (∑ x ∈ V, ∑ d, if (m x d).2 ∈ R (m x d).1 then Q.q x d else 0)/(V.card:ℝ)

/-- Cauchy–Schwarz bounds list success by the total list size and the squared image masses. -/
theorem square_list (R : Y → Finset C) {L : ℝ}
    (price : ∑ y, ((R y).card:ℝ) ≤ L) :
    (Q.success m R)^2 ≤ (∑ y, push V m Q.q y ^ 2) * L / (V.card:ℝ)^2 := by
  let f (z : Y × C) : ℝ := if z.2 ∈ R z.1 then 1 else 0
  have e : ∑ z, f z ^ 2 ≤ L := by
    rw [Fintype.sum_prod_type]
    refine le_trans (sum_le_sum fun y _ ↦ ?_) price
    simp [f,ite_pow]
  have k := sum_mul_sq_le_sq_mul_sq univ (push V m Q.q) f
  rw [push_sum] at k
  unfold success
  rw [div_pow]
  refine div_le_div_of_nonneg_right ?_ (_root_.sq_nonneg _)
  refine le_trans (le_of_eq ?_) (k.trans (mul_le_mul_of_nonneg_left e
    (sum_nonneg fun z _ ↦ _root_.sq_nonneg _)))
  simp [f,mul_ite]

end Branching.ThreeReturns.Trial
end

noncomputable section
namespace Branching.ThreeReturns.Trial
open Real Finset Program.ClockEntropy
open scoped Classical
variable {X D Y C : Type} [Fintype D] [Fintype Y] [Fintype C] {B V : Finset X}
variable (m : X → D → Y × C)

/-- The same view works for all subsequent start-dependent trials.
The parameter g is minus the log of a pointwise upper bound on the return probability. -/
def resists (V : Finset X) (g : ℝ) : Prop :=
  ∀ Q : Trial V D, let H := g + log V.card - log (Fintype.card Y)
    H ≤ 2*Q.divergence + Q.conditional m ∧
    ∀ k L : ℝ, ∀ R : Y → Finset C,
      (∀ x ∈ V, ∀ d, Q.q x d ≤ k/Fintype.card D) →
      (∑ y, ((R y).card:ℝ) ≤ Fintype.card Y * L) →
      (Q.success m R)^2 ≤ k^2 * L * exp (-H)

/-- A small pair count forces high conditional entropy or a large cost of choosing directions.
-/
theorem resist [Nonempty Y] [Nonempty D] {g : ℝ} (ne : V.Nonempty)
    (price : ∀ x ∈ V, pairs V m x ≤ exp (-g) * (Fintype.card D:ℝ)^2) :
    resists m V g := by
  intro Q H
  have vp : 0 < (V.card:ℝ) := by exact_mod_cast ne.card_pos
  constructor
  · obtain ⟨pos,q⟩ := Q.posterior_pairs m ne inferInstance
    have z := av_bound ne (fun x hx ↦ Real.log_le_log (pos x hx) (price x hx))
    rw [log_mul (by positivity) (by positivity),log_exp,log_pow] at z
    push_cast at z
    unfold H
    linarith only [q,z]
  intro k L R hk hL
  refine (Q.square_list m R hL).trans ?_
  have nn : 0 ≤ (Fintype.card Y:ℝ)*L :=
    le_trans (sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) hL
  have z := Q.joint_square m hk price
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right z nn)
    (_root_.sq_nonneg _)).trans_eq ?_
  unfold H
  rw [neg_sub,exp_sub,exp_log (by positivity),exp_add,exp_log vp,exp_neg]
  field_simp

end Branching.ThreeReturns.Trial
end

noncomputable section
namespace Branching.Program.Witness.Graph
open Finset TraceBias ThreeReturns ThreeReturns.Walk ClockEntropy Real
open scoped Classical
variable {X I Q : Type} [Fintype X] [Fintype I] {G : Graph X Q}
  {p t T : ℕ} {s B : Finset (Bits X)} {v : Bits X → ℕ → Word X} {c : ℕ → Fin 3}
  {target : Bits X → Prop} {w : Fin 3 → I ↪ X}

variable {i : Fin 3} {g : ℝ} {U V : Finset (Bits X)}

/-- A sparse return law gives the prediction inequality on every smaller set. -/
theorem sparse_view [Nonempty I] (sub : U ⊆ B)
    (low : ∀ x ∈ U, chance s B v c p w t x i ≤ exp (-g)) (within : V ⊆ U) (ne : V.Nonempty) :
    Trial.resists (midpoint (t:=t) (bitStep (w i)) (visible s v c p i)) V g := by
  refine Trial.resist _ ne ?_
  intro x hx
  refine (Trial.pairs_mono (within.trans sub) _ x).trans ?_
  rw [pairs_eq (u:=bitStep (w i)) (fun a ↦ Cube.flip_flip (w i a))]
  have l := low x (within hx)
  unfold chance at l
  rw [div_le_iff₀ (by positivity)] at l
  simpa only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow, mul_comm 2 t,pow_mul] using l

omit [Fintype X] [Fintype I] in
/-- Each half-length is between one and four times the initial half-length. -/
theorem comparable_length (t : ℕ) (i : Fin 3) :
    t ≤ halfLength t i ∧ halfLength t i ≤ 4*t := by
  fin_cases i <;> simp [halfLength] <;> omega

end Branching.Program.Witness.Graph
end

noncomputable section
namespace Branching.Program.Witness.Graph
open Finset TraceBias ThreeReturns ThreeReturns.Walk ClockEntropy Real
open scoped Classical
variable {X I Q : Type} [Fintype X] [Fintype I] {G : Graph X Q}
  {p t T : ℕ} {s B : Finset (Bits X)} {v : Bits X → ℕ → Word X} {c : ℕ → Fin 3}
  {target : Bits X → Prop} {w : Fin 3 → I ↪ X}

variable {i : Fin 3} {m : ℕ} {U : Finset (Bits X)}
  {C : Bits X → ℕ → Finset X} {g y : ℝ}

/-- Uniform free draws give entropy and list bounds at the selected length. -/
theorem free_view (ne : U.Nonempty) (sub : U ⊆ s)
    (loss : log (Fintype.card (Bits X)) - log U.card ≤ y)
    (mp : 0 < m) (size : ∀ j, ∀ x ∈ U, m ≤ (freeSteps C p c (w j) j x).card)
    (hard : Trial.resists (midpoint (t:=t) (bitStep (w i)) (visible s v c p i)) U g) :
    let H := g - y - 2*t*log ((Fintype.card I:ℝ)/m)
    let law := uniformSteps (freeSteps C p c (w i) i) mp (size i) t
    let u := (midpoint (t:=t) (bitStep (w i)) (visible s v c p i))
    H ≤ law.conditional u ∧
    law.conditional u ≤ log (listVolume s v C p) - log U.card + t*log ((Fintype.card I:ℝ)/m) ∧
    ∀ (L : ℝ) (R : Bits X → Finset (Finset (Bits X))),
      (∑ z, ((R z).card:ℝ) ≤ Fintype.card (Bits X) * L) → law.success u R ^ 2 ≤ L*exp (-H) := by
  intro H law u
  obtain ⟨x,hx⟩ := ne
  have np := mp.trans_le ((size i x hx).trans (card_le_univ _))
  have ni : 0 < (Fintype.card I:ℝ) := by positivity
  obtain ⟨low,hit⟩ := hard law
  obtain ⟨kl,hi⟩ := list_entropy sub ⟨x,hx⟩ v c w mp size i t
  refine ⟨?_,hi,?_⟩
  · unfold H law u
    unfold law at low
    linarith only [loss,low,kl]
  intro L R hL
  let k := exp (t * log ((Fintype.card I:ℝ)/m))
  have cap (a : Bits X) (ha : a ∈ U) (d : Fin t → I) :
      law.q a d ≤ k/Fintype.card (Fin t → I) := by
    refine (Trial.restricted_mass (wordsOn _ t) (words_length _ (size i))
        (pow_pos mp t) ha d).trans_eq ?_
    unfold k
    rw [exp_nat_mul,exp_log (by positivity),Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,
      Nat.cast_pow,div_pow]
    field_simp
  refine (hit k L R cap hL).trans ?_
  have lp : 0 ≤ L := nonneg_of_mul_nonneg_right
    (le_trans (sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) hL) (by positivity)
  unfold k H
  rw [mul_comm (_^2) L,mul_assoc,← exp_nat_mul,← exp_add]
  apply mul_le_mul_of_nonneg_left _ lp
  apply exp_le_exp.mpr
  push_cast
  linarith only [loss]

end Branching.Program.Witness.Graph
end

noncomputable section
namespace Branching.Program.Witness.Graph
open Finset TraceBias ThreeReturns ThreeReturns.Walk ClockEntropy Real
open scoped Classical
variable {X I Q : Type} [Fintype X] [Fintype I] {G : Graph X Q}
  {p t T : ℕ} {s B : Finset (Bits X)} {v : Bits X → ℕ → Word X} {c : ℕ → Fin 3}
  {target : Bits X → Prop} {w : Fin 3 → I ↪ X}

variable {i : Fin 3} {m : ℕ} {U : Finset (Bits X)}
  {C : Bits X → ℕ → Finset X} {g y : ℝ}

/-- The same starts and the same pool are used for all lists, likelihood caps
and further restrictions. Free steps are drawn with replacement. -/
def predictionAt (s U : Finset (Bits X)) (v : Bits X → ℕ → Word X) (c : ℕ → Fin 3)
    (p : ℕ) (w : Fin 3 → I ↪ X) (i : Fin 3) (C : Bits X → ℕ → Finset X)
    (mp : 0 < m) (t : ℕ) (j : ℝ) : Prop :=
  ∃ (size : ∀ i, ∀ x ∈ U, m ≤ (freeSteps C p c (w i) i x).card),
    (∀ V ⊆ U, V.Nonempty → Trial.resists
        (midpoint (t:=t) (bitStep (w i)) (visible s v c p i)) V (t*j)) ∧
    let H := (t:ℝ)*(j - 3 - 2*log ((Fintype.card I:ℝ)/m))
    let law := uniformSteps (freeSteps C p c (w i) i) mp (size i) t
    let u := (midpoint (t:=t) (bitStep (w i)) (visible s v c p i))
    H ≤ law.conditional u ∧
    law.conditional u ≤ log (listVolume s v C p) - log U.card + t*log ((Fintype.card I:ℝ)/m) ∧
    ∀ (L : ℝ) (R : Bits X → Finset (Finset (Bits X))),
      (∑ z, ((R z).card:ℝ) ≤ Fintype.card (Bits X) * L) → law.success u R ^ 2 ≤ L*exp (-H)

/-- One common subset supports both the arbitrary-law and free-draw inequalities. -/
theorem prediction_by_rate [Nonempty I] {j : ℝ} (sub : U ⊆ B) (top : B ⊆ s) (ne : U.Nonempty)
    (loss : log ((2:ℝ)^Fintype.card X) - log U.card ≤ 3*t)
    (mp : 0 < m) (size : ∀ j, ∀ x ∈ U, m ≤ (freeSteps C p c (w j) j x).card)
    (low : ∀ x ∈ U, chance s B v c p w t x i ≤ exp (-(t:ℝ) * (j))) :
    predictionAt s U v c p w i C mp t j := by
  simp only [neg_mul] at low
  have hard (V : Finset (Bits X)) := sparse_view (V:=V) sub low
  refine ⟨size,hard,?_⟩
  have card : (Fintype.card (Bits X):ℝ) = 2^Fintype.card X := by simp [Bits]
  rw [← card] at loss
  have h := free_view ne (sub.trans top) loss mp size (hard _ (Subset.refl _) ne)
  rw [show (t:ℝ)*j - 3*t - 2*t*log ((Fintype.card I:ℝ)/m) =
      (t:ℝ)*(j - 3 - 2*log ((Fintype.card I:ℝ)/m)) by ring] at h
  exact h

/-- The rate for the first choice of lengths. -/
def fixedView (s U : Finset (Bits X)) (v : Bits X → ℕ → Word X) (c : ℕ → Fin 3)
    (p : ℕ) (w : Fin 3 → I ↪ X) (i : Fin 3) (C : Bits X → ℕ → Finset X)
    (mp : 0 < m) (t : ℕ) (j : ℝ) : Prop :=
  predictionAt s U v c p w i C mp t (j/7-30)

/-- One common subset supports both the arbitrary-law and free-draw inequalities. -/
theorem stable_view [Nonempty I] {j : ℝ} (sub : U ⊆ B) (top : B ⊆ s) (ne : U.Nonempty)
    (loss : log ((2:ℝ)^Fintype.card X) - log U.card ≤ 3*t)
    (mp : 0 < m) (size : ∀ j, ∀ x ∈ U, m ≤ (freeSteps C p c (w j) j x).card)
    (low : ∀ x ∈ U, chance s B v c p w t x i ≤ exp (-(t:ℝ) * (j/7-30))) :
    fixedView s U v c p w i C mp t j := by
  exact prediction_by_rate (j:=j/7-30) sub top ne loss mp size low

end Branching.Program.Witness.Graph
end

noncomputable section
namespace Branching.Program.SuperlinearTime
open Finset Real TraceBias ThreeReturns ThreeReturns.Walk Family.Canonical
open Witness Witness.Graph ClockEntropy
open scoped Classical
variable {N p t n D T : ℕ} {Q : Type} {G : Graph (Fin N) Q}
  {A B L : Finset (Bits (Fin N))} {b : Bool} {S : ℝ}

variable {j a u : ℝ} {v : W N → ℕ → Word (Fin N)} {c : ℕ → Fin 3}

variable {m : ℕ} {C : W N → ℕ → Finset (Fin N)}

/-- The same pool works for all predictors and all further restrictions of a large subset. -/
theorem common_midpoint (hn : 5 ≤ N) (hd : D ≤ N) (ht : 0 < t) (hj : 8 ≤ j)
    (js : (t:ℝ) * exp j ≤ 2*D)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D))
    (sub : B ⊆ A) (pos : ∀ x ∈ B, quartic N x = b)
    (ok : G.compatible A T p v c (change (t:=4*t) (threePools N))) (ne : B.Nonempty)
    (cost : deficit N B.card ≤ t)
    (mp : 0 < m) (size : ∀ i, ∀ x ∈ B, m ≤ (freeSteps C p c (threePools N i) i x).card) :
    ∃ (i : Fin 3) (U : Finset (W N)), U ⊆ B ∧ U.Nonempty ∧ B.card ≤ 4*U.card ∧
      fixedView A U v c p (threePools N) i C mp (halfLength t i) j := by
  obtain ⟨i,U,subU,big,low⟩ := isolated_pool hn hd ht hj js err sub pos ok ne cost
  let l := halfLength t i
  have live : U.Nonempty := card_pos.mp (by have := ne.card_pos;omega)
  have wide (i) (x) (hx : x ∈ U) := size i x (subU hx)
  have : Nonempty (Fin (N/5)) := ⟨⟨0,by omega⟩⟩
  refine ⟨i,U,subU,live,big,?_⟩
  have loss : log (Fintype.card (W N)) - log U.card ≤ 3*l := by
    rw [← deficit_nat]
    have h : deficit N U.card ≤ t+2 := by linarith [quarter_loss ne live big]
    have u : (t:ℝ) ≤ l := by exact_mod_cast (comparable_length t i).1
    have tp : (1:ℝ) ≤ t := by exact_mod_cast ht
    linarith only [u,tp,mul_le_mul_of_nonneg_right h
      (show 0 ≤ log 2 by linarith [half_log_two]),
      mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num))
        (show (0:ℝ) ≤ t+2 by positivity)]
  rw [show (Fintype.card (W N):ℝ) = 2^Fintype.card (Fin N) by simp [W]] at loss
  exact stable_view subU sub live loss mp wide low

end Branching.Program.SuperlinearTime
end

noncomputable section
namespace Branching.Program.SuperlinearTime
open Finset Real TraceBias ThreeReturns ThreeReturns.Walk Family.Canonical
open Witness Witness.Graph ClockEntropy
open scoped Classical
variable {N p t n D T : ℕ} {Q : Type} {G : Graph (Fin N) Q}
  {A B L : Finset (Bits (Fin N))} {b : Bool} {S : ℝ}

variable {m : ℕ} {a j : ℝ}

/-- A common colouring, pool and at least 1/16 of the starts.
The choice is independent of all subsequent subpopulations and list predictors. -/
def stableLists (A : Finset (W N)) (v : W N → ℕ → Word (Fin N))
    (C : W N → ℕ → Finset (Fin N)) (k m t : ℕ) (j : ℝ) : Prop :=
  ∃ (c : ℕ → Fin 3) (B : Finset (W N)), B ⊆ A ∧ B.Nonempty ∧ A.card ≤ 4 * B.card ∧
  ∃ (mp : 0 < m),
    ∃ (i : Fin 3) (U : Finset (W N)), U ⊆ B ∧ U.Nonempty ∧ B.card ≤ 4*U.card ∧
      fixedView A U v c k (threePools N) i C mp (halfLength t i) j

/-- Free sites and the moment bound produce a common coloring, length and pool. -/
theorem stable_lists (hn : 5 ≤ N) (hd : D ≤ N) (ne : A.Nonempty)
    (pos : ∀ x ∈ A, quartic N x = b)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D))
    (cost : deficit N A.card + 2 ≤ a) (hj : 8 ≤ j) (js : a * exp j ≤ D)
    {v : W N → ℕ → Word (Fin N)} {C : W N → ℕ → Finset (Fin N)}
    (ok : ∀ c, G.compatible A T p v c (change (t:=4*⌈a⌉₊) (threePools N)))
    (h : freeInformation A v C p m ⌈a⌉₊ j) :
    stableLists A v C p m ⌈a⌉₊ j := by
  obtain ⟨ht,_,step⟩ := steps_at hd (by linarith [deficit_nonneg A ne]) (by linarith) js
  obtain ⟨c,B,sub,nb,big,mp,size,_,_⟩ := h
  have cap := (quarter_loss ne nb big).trans (cost.trans (Nat.le_ceil a))

  exact ⟨c,B,sub,nb,big,mp,common_midpoint hn hd ht hj step err sub (fun x hx ↦ pos x (sub hx))
    (ok c) nb cap mp size⟩

end Branching.Program.SuperlinearTime
end

noncomputable section
namespace Branching.Program.SuperlinearTime
open Finset Real TraceBias ThreeReturns ThreeReturns.Walk Family.Canonical
open Witness Witness.Graph ClockEntropy
open scoped Classical
variable {N p t n D T : ℕ} {Q : Type} {G : Graph (Fin N) Q}
  {A B L : Finset (Bits (Fin N))} {b : Bool} {S : ℝ}

/-- The list lower bound from the original deadline experiment, without
assumptions on the multiplicities of matching words. -/
theorem word_predictions [Fintype Q] {j : ℝ} {d : ℕ} (hn : 5 ≤ N) (hd : D ≤ N)
    (ne : L.Nonempty) (ok : ∀ x ∈ L, quartic N x = b ∧ G.Short T x)
    (space : (Fintype.card Q:ℝ) ≤ (2:ℝ)^S)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D))
    (dp : 0 < d) (time : 128 * (T:ℝ) ≤ d * ((N/5:ℕ):ℝ))
    (big : exp (16*d) ≤ (p:ℝ)) (hj : 8 ≤ j) (room : p * exp j ≤ budgetRatio N D S L.card)
    (P : Partition G L T p) (size : L.card ≤ Fintype.card Q ^ p * P.domain.card) :
    ∃ m : ℕ, 0 < m ∧ log (((N/5:ℕ):ℝ)/m) ≤ 5*d ∧
       stableLists P.domain P.word P.tested p m ⌈p * (S + deficit N L.card + 2)⌉₊ j := by
  obtain ⟨m,mp,small,h⟩ := word_posterior hn hd ne ok space err dp time big
      (by linarith) room P size
  have pp : 0 < p := by exact_mod_cast ((exp_pos _).trans_le big)
  have sp := nonnegativeSpace G space
  have hd' := deficit_nonneg L ne
  have hi := (le_div_iff₀ (show 0 < S + deficit N L.card + 2 by linarith)).mp room
  exact ⟨m,mp,small,stable_lists hn hd P.nonempty (fun x hx ↦ (ok x (P.sub hx)).1)
    err (record_cost P ne pp size space) hj (by linarith only [hi])
    (fun _ ↦ partition_compatible P (Or.inl rfl)) h⟩

/-- Existence of a sufficiently large class is included here. -/
theorem graph_predictions [Fintype Q] {j : ℝ} {d : ℕ} (hn : 5 ≤ N) (hd : D ≤ N)
    (ne : L.Nonempty) (ok : ∀ x ∈ L, quartic N x = b ∧ G.Short T x)
    (space : (Fintype.card Q:ℝ) ≤ (2:ℝ)^S)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D))
    (dp : 0 < d) (time : 128 * (T:ℝ) ≤ d * ((N/5:ℕ):ℝ))
    (big : exp (16*d) ≤ (p:ℝ)) (hj : 8 ≤ j) (room : p * exp j ≤ budgetRatio N D S L.card) :
    ∃ P : Partition G L T p, L.card ≤ Fintype.card Q ^ p * P.domain.card ∧
    ∃ m : ℕ, 0 < m ∧ log (((N/5:ℕ):ℝ)/m) ≤ 5*d ∧
       stableLists P.domain P.word P.tested p m ⌈p * (S + deficit N L.card + 2)⌉₊ j := by
  have pp : 0 < p := by exact_mod_cast ((exp_pos _).trans_le big)
  obtain ⟨P,size⟩ := partition_size ne (fun x hx ↦ (ok x hx).2) pp
  exact ⟨P,size,word_predictions hn hd ne ok space err dp time big hj room P size⟩

end Branching.Program.SuperlinearTime
end

noncomputable section
namespace Branching.Program.SuperlinearTime
open Finset Real TraceBias ThreeReturns ThreeReturns.Walk Family.Canonical
open Witness Witness.Graph ClockEntropy ThreeReturns.Mixture
open scoped Classical
variable {N p t T D m : ℕ} {Q : Type} {G : Graph (Fin N) Q}
  {B L : Finset (Bits (Fin N))} {b : Bool} {S j : ℝ}
  {A E : Finset (Bits (Fin N))} {v : W N → ℕ → Word (Fin N)}
  {c : ℕ → Fin 3} {w : Fin 3 → Fin (N/5) ↪ Fin N}

/-- A second application of the signed estimate picks the final pool
before the midpoint distribution and the lists are chosen. -/
theorem reserved_pool (hn : 5 ≤ N) (hd : D ≤ N) (ht : 0 < t) (hj : 8 ≤ j)
    (js : 10 * (t:ℝ) * exp j ≤ 2*D) (hw : poolOrder N w)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D))
    (pos : ∀ x ∈ E, quartic N x = b)
    (ok : G.compatible E T p v c (change (t:=secondLengths t 2) w))
    {l : W N → Finset (W N)} (rare : rareCell E w l t j)
    (refines : ∀ x y, bundle v c p 0 x = bundle v c p 0 y → l x = l y)
    (ne : E.Nonempty) (cost : deficit N E.card ≤ 3*t)
    {C : W N → ℕ → Finset (Fin N)}
    (mp : 0 < m) (size : ∀ i, ∀ x ∈ E, m ≤ (freeSteps C p c (w i) i x).card) :
    ∃ (i : Fin 3) (V : Finset (W N)), V ⊆ E ∧ V.Nonempty ∧ E.card ≤ 4*V.card ∧
      predictionAt E V v c p w i C mp (secondLengths t i) (5*(j-215)/34) := by
  let H (i : Fin 3) := (secondLengths t i:ℝ) * (5*(j-215)/34)
  have q := restricted_product hn hd ht hj js hw err pos ok rare refines
  have h : deficit N E.card ≤ (↑(5*t:ℕ):ℝ) := by push_cast;linarith
  have u : ∑ i, H i = (↑(5*t:ℕ):ℝ)*((j-205)-10) := by
    unfold H
    rw [← sum_mul,← Nat.cast_sum,second_sum]
    push_cast; ring
  obtain ⟨i,V,sub,few,low⟩ := choose_by_cost _ H (by omega) ne h
    (fun i x ↦ chance_nn ..) u q
  have live : V.Nonempty := card_pos.mp (by have := ne.card_pos;omega)
  have : Nonempty (Fin (N/5)) := ⟨⟨0,by omega⟩⟩
  refine ⟨i,V,sub,live,few,?_⟩
  have loss : log (Fintype.card (W N)) - log V.card ≤ 3*secondLengths t i := by
    rw [← deficit_nat]
    have bv := quarter_loss ne live few
    have u : 4*(t:ℝ) ≤ secondLengths t i := by
      exact_mod_cast (show 4*t ≤ secondLengths t i by
        fin_cases i <;> simp [secondLengths] <;> omega)
    have tp : (1:ℝ) ≤ t := by exact_mod_cast ht
    linarith only [u,tp,mul_le_mul_of_nonneg_right (by linarith only [cost,bv] :
      deficit N V.card ≤ 3*t+2) (show 0 ≤ log 2 by linarith [half_log_two]),
      mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num))
        (show (0:ℝ) ≤ 3*t+2 by positivity)]
  rw [show (Fintype.card (W N):ℝ) = 2^Fintype.card (Fin N) by simp [W]] at loss
  refine prediction_by_rate sub (Subset.refl E) live loss mp (fun i x hx ↦ size i x (sub hx)) ?_
  intro x hx
  exact (low x hx).trans_eq (by unfold H; congr 1; ring)

end Branching.Program.SuperlinearTime
end

noncomputable section
namespace Branching.ThreeReturns.Color
open Finset
open scoped Classical
variable {X I J A : Type} [Fintype I] [Fintype J] {d m : ℕ}

/-- The two colors are chosen at once. A site is accepted if all of
its incident slots have a given pair of colors. -/
def pairedSupports (C : J → Finset X) : J × Bool → Finset X := fun j ↦ C j.1

/-- The second coloring only subdivides one class of the first coloring. -/
def splitColor (z : J × Bool → Fin 3) (i : Fin 3) (j : J) : Fin 3 :=
  if z (j,false) = i then z (j,true) else 0

/-- A permutation of the colors on each copy takes any requested pair
to the single color used by the variance calculation. -/
def colorCondition (J : Type) (i k : Fin 3) : Equiv.Perm (J × Bool → Fin 3) :=
  Equiv.piCongrRight fun j ↦ Equiv.swap (if j.2 then k else i) 0

/-- A contribution to one of the joint counts gives a free site for the
corresponding subdivision. -/
theorem pair_subset (C : J → Finset X) (w : I ↪ X) (z : J × Bool → Fin 3)
    (i k : Fin 3) :
    admitted 0 (incident (pairedSupports C) w) (colorCondition J i k z) ⊆
      admitted k (incident C w) (splitColor z i) := by
  intro a ha
  simp only [admitted,mem_filter,mem_univ,true_and] at ha
  refine mem_filter.mpr ⟨mem_univ _,fun j hj ↦ ?_⟩
  have h (b : Bool) : z (j,b) = if b then k else i := by
    have t := ha (j,b) (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩)
    exact (Equiv.swap (if b then k else i) 0).injective (t.trans (Equiv.swap_apply_left _ _).symm)
  simp [splitColor,h]

omit [Fintype I] in
/-- Copying the slots doubles both support moments. -/
theorem paired_cost (n : ℕ) (C : J → Finset X) (d : ℕ) :
    price n (pairedSupports C) d = 2 * price n C d := by
  simp only [price,pairedSupports,Fintype.sum_prod_type,Fintype.sum_bool,sum_add_distrib]
  ring

/-- The same variance bound controls each possible second choice. -/
theorem rare_split (i k : Fin 3) (C : J → Finset X) (w : I ↪ X)
    (dp : 0 < d) (range : 4 * (3:ℝ)^d * m ≤ Fintype.card I) :
    (∑ z, if (admitted k (incident C w) (splitColor z i)).card < m then (1:ℝ) else 0) *
      (d * (Fintype.card I:ℝ)^2) ≤
        8 * Fintype.card (J × Bool → Fin 3) * price (Fintype.card I) C d := by
  have h := rare 0 (pairedSupports C) w dp range
  rw [paired_cost] at h
  have h' : (∑ z, if (admitted 0 (incident (pairedSupports C) w) z).card < m then (1:ℝ) else 0) *
      (d * (Fintype.card I:ℝ)^2) ≤
        4 * Fintype.card (J × Bool → Fin 3) * (2 * price (Fintype.card I) C d) := by
    convert h using 1 <;> congr!
  rw [← Equiv.sum_comp (colorCondition J i k)] at h'
  refine le_trans ?_ (h'.trans_eq ?_)
  swap
  · ring
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro z _
  have u := card_le_card (pair_subset C w z i k)
  split_ifs <;> norm_num
  omega

end Branching.ThreeReturns.Color
end

noncomputable section
namespace Branching.ThreeReturns.Color
open Finset
open scoped Classical
variable {X I J A : Type} [Fintype I] [Fintype J] {d m : ℕ}

/-- A single choice works on a common set of centers for all subdivisions,
all pools and all target colors. -/
theorem split_choice (s : Finset A) (C : A → J → Finset X) (w : Fin 3 → I ↪ X)
    (dp : 0 < d) (np : 0 < Fintype.card I)
    (range : 4 * (3:ℝ)^d * m ≤ Fintype.card I)
    (small : 512 * ∑ x ∈ s, price (Fintype.card I) (C x) d ≤
      s.card * (d * (Fintype.card I:ℝ)^2)) :
    ∃ (z : J × Bool → Fin 3) (B : Finset A), B ⊆ s ∧ s.card ≤ 2*B.card ∧
      ∀ i k j, ∀ x ∈ B, m ≤ (admitted k (incident (C x) (w j)) (splitColor z i)).card := by
  let bad (z : J × Bool → Fin 3) (r : Fin 3 × Fin 3 × Fin 3) :=
    s.filter fun x ↦ (admitted r.2.1 (incident (C x) (w r.2.2)) (splitColor z r.1)).card < m
  let a : ℝ := d * (Fintype.card I:ℝ)^2
  have ha : 0 < a := by unfold a; positivity
  have hi (r : Fin 3 × Fin 3 × Fin 3) : (∑ z, ((bad z r).card:ℝ)) * a ≤
      8 * Fintype.card (J × Bool → Fin 3) * ∑ x ∈ s, price (Fintype.card I) (C x) d := by
    unfold bad
    simp_rw [← Finset.sum_boole]
    rw [sum_comm,sum_mul,mul_sum]
    exact sum_le_sum fun x _ ↦ rare_split r.1 r.2.1 (C x) (w r.2.2) dp range
  have all := sum_le_sum (s:=univ) (fun i _ ↦ hi i)
  rw [← sum_mul,sum_comm,sum_const,card_univ,Fintype.card_prod,Fintype.card_prod,
    Fintype.card_fin,nsmul_eq_mul] at all
  have comp : ∑ z, 2 * (∑ i, ((bad z i).card:ℝ)) ≤ ∑ _z : J × Bool → Fin 3, (s.card:ℝ) := by
    rw [← mul_sum,sum_const,card_univ,nsmul_eq_mul]
    apply le_of_mul_le_mul_right _ ha
    change 512 * _ ≤ (s.card:ℝ) * a at small
    push_cast at all
    have e : 432 * ∑ x ∈ s, price (Fintype.card I) (C x) d ≤ s.card * a :=
      by linarith only [small, show 0 ≤ (s.card:ℝ) * a by positivity]
    linarith only [all,mul_le_mul_of_nonneg_left e
      (Nat.cast_nonneg (α:=ℝ) (Fintype.card (J × Bool → Fin 3)))]
  obtain ⟨z,hz⟩ : ∃ z, 2 * (∑ i, (bad z i).card) ≤ s.card := by
    by_contra! h
    exact comp.not_gt (sum_lt_sum_of_nonempty univ_nonempty fun z _ ↦ by exact_mod_cast h z)
  let E := univ.biUnion (bad z)
  have low : E.card ≤ ∑ i, (bad z i).card := card_biUnion_le
  refine ⟨z,s \ E,sdiff_subset,?_,?_⟩
  · have := le_card_sdiff E s;omega
  intro i k j x hx
  obtain ⟨mem,no⟩ := mem_sdiff.mp hx
  exact le_of_not_gt fun h ↦ no
    (mem_biUnion.mpr ⟨(i,k,j),mem_univ _,mem_filter.mpr ⟨mem,h⟩⟩)

end Branching.ThreeReturns.Color
end

noncomputable section
namespace Branching.Program.SuperlinearTime
open Finset Real TraceBias ThreeReturns ThreeReturns.Walk Family.Canonical
open Witness Witness.Graph ClockEntropy ThreeReturns.Mixture
open scoped Classical
variable {N p t T D m : ℕ} {Q : Type} {G : Graph (Fin N) Q}
  {B L : Finset (Bits (Fin N))} {b : Bool} {S j : ℝ}
  {A E : Finset (Bits (Fin N))} {v : W N → ℕ → Word (Fin N)}
  {c : ℕ → Fin 3} {w : Fin 3 → Fin (N/5) ↪ Fin N}

/-- With a larger absolute load cutoff the two coloring choices fit
the same exponential slot budget. -/
theorem split_moments (P : Partition G L T p) {d : ℕ}
    (dp : 0 < d) (time : 1024 * (T:ℝ) ≤ d * ((N/5:ℕ):ℝ))
    (big : exp (16*d) ≤ (p:ℝ)) (fit : p ≤ N/5) :
    512 * ∑ x ∈ P.domain, Color.price (N/5) (fun l : Fin p ↦ P.tested x l) d ≤
      P.domain.card * (d * ((N/5:ℕ):ℝ)^2) := by
  let n := N/5
  have h := word_price (T:=8*T) dp (by push_cast;linarith only [time]) big fit
  have le : (((T+p-1)/p:ℕ):ℝ) ≤ (((8*T+p-1)/p:ℕ):ℝ) :=
    Nat.cast_le.mpr (Nat.div_le_div_right (by omega))
  have u := sum_le_sum (s:=P.domain) fun x hx ↦ P.moments hx n d
  rw [sum_const,nsmul_eq_mul] at u
  have step := mul_le_mul_of_nonneg_left le
    (show (0:ℝ) ≤ d * (3^d)^2 * T by positivity)
  have cap : 512 * ((n:ℝ) * T + d * (3^d)^2 * (((T+p-1)/p:ℕ):ℝ) * T) ≤ d * (n:ℝ)^2 := by
    rw [Nat.cast_mul (m:=8) (n:=T),Nat.cast_ofNat] at h
    unfold n
    linarith only [h,step]
  linarith only [u,mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg (α:=ℝ) P.domain.card)]

/-- Choose the two colors before picking the reserved label. -/
theorem split_selection (P : Partition G L T p) {d : ℕ} (hn : 5 ≤ N)
    (dp : 0 < d) (time : 1024 * (T:ℝ) ≤ d * ((N/5:ℕ):ℝ))
    (big : exp (16*d) ≤ (p:ℝ)) (fit : p ≤ N/5)
    (range : 4 * (3:ℝ)^d * m ≤ (↑(N/5:ℕ):ℝ)) :
    ∃ (c : ℕ → Fin 3) (B : Finset (W N)), B ⊆ P.domain ∧ P.domain.card ≤ 2*B.card ∧
    ∀ i, ∃ c' : ℕ → Fin 3, (∀ a < p, i ≠ c a → c' a = 0) ∧
      ∀ k j, ∀ x ∈ B, m ≤ (freeSteps P.tested p c' (threePools N j) k x).card := by
  have costs := split_moments P dp time big fit
  obtain ⟨z,B,sub,large,free⟩ := Color.split_choice P.domain
    (fun x (j : Fin p) ↦ P.tested x j) (threePools N) dp
    (by rw [Fintype.card_fin];omega) (m:=m) (by rw [Fintype.card_fin];exact range)
    (by rw [Fintype.card_fin];exact costs)
  refine ⟨extendColor (fun j ↦ z (j,false)),B,sub,large,fun i ↦
    ⟨extendColor (Color.splitColor z i),?_,?_⟩⟩
  · intro a ha h
    simp only [extendColor,dite_eq_left ha] at h ⊢
    simp [Color.splitColor,Ne.symm h]
  intro k j x hx
  rw [admitted_eq]
  exact free i k j x hx

end Branching.Program.SuperlinearTime
end

noncomputable section
namespace Branching.Program.SuperlinearTime
open Finset Real TraceBias ThreeReturns ThreeReturns.Walk Family.Canonical
open Witness Witness.Graph ClockEntropy ThreeReturns.Mixture
open scoped Classical
variable {N p t T D m : ℕ} {Q : Type} {G : Graph (Fin N) Q}
  {B L : Finset (Bits (Fin N))} {b : Bool} {S j : ℝ}
  {A E : Finset (Bits (Fin N))} {v : W N → ℕ → Word (Fin N)}
  {c : ℕ → Fin 3} {w : Fin 3 → Fin (N/5) ↪ Fin N}

/-- The witness rule survives restriction to a smaller domain and
interchanging the first two pools. -/
theorem subpool_words (P : Partition G L T p) (sub : E ⊆ P.domain) (hw : poolOrder N w) :
    G.compatible E T p P.word c (change (t:=t) w) := by
  have q : G.compatible P.domain T p P.word c (change (t:=t) w) := by
    refine mixed_compatible (ts:=P.endpoints) ?_ P.length P.budget
    refine mixed_words P.valid P.nonempty ?_
    intro x i k hik d e j
    by_cases hj : ∀ u, w i u ≠ j
    · exact Or.inl (unchanged_off_pool _ _ d j hj).symm
    push Not at hj
    obtain ⟨u,hu⟩ := hj
    exact Or.inr (unchanged_off_pool _ _ e j
      (fun a eq ↦ order_injective hw i k hik u a (hu.trans eq.symm))).symm
  exact fun x d h ↦ q x d ⟨fun i ↦ sub (h.1 i),h.2⟩

/-- Place the first rare label in the ordered triple for the second
estimate, with the same exact length in its own pool. -/
theorem place_cell {i : Fin 3} (sub : E ⊆ B)
    (low : ∀ x ∈ E, Graph.chance A B v c p (threePools N) (halfLength (10*t) i) x i ≤
        exp (-(2:ℝ) * reserveUnit t i * (j - 205))) :
    ∃ w, poolOrder N w ∧ rareCell E w (visible A v c p i) (reserveUnit t i) j := by
  obtain ⟨w,hw,e⟩ := place_pool N t i
  have h := restrict_visits (a:=threePools N i) (k:=halfLength (10*t) i)
    (r:=i) (A:=A) (v:=v) (c:=c) (p:=p) sub low
  refine ⟨w,hw,?_⟩
  rcases e with ⟨pw,pt⟩|⟨pw,pt⟩
  · rw [pw,pt] at h
    exact Or.inl h
  rw [pw,pt] at h
  exact Or.inr h

end Branching.Program.SuperlinearTime
end

noncomputable section
namespace Branching.Program.SuperlinearTime
open Finset Real TraceBias ThreeReturns ThreeReturns.Walk Family.Canonical
open Witness Witness.Graph ClockEntropy ThreeReturns.Mixture
open scoped Classical
variable {N p t T D m : ℕ} {Q : Type} {G : Graph (Fin N) Q}
  {B L : Finset (Bits (Fin N))} {b : Bool} {S j : ℝ}
  {A E : Finset (Bits (Fin N))} {v : W N → ℕ → Word (Fin N)}
  {c : ℕ → Fin 3} {w : Fin 3 → Fin (N/5) ↪ Fin N}

/-- In units of the initial half-length, these are all possible lengths. -/
def admissibleLength (t s : ℕ) : Prop :=
  s = 4*t ∨ s = 8*t ∨ s = 10*t ∨ s = 20*t ∨ s = 40*t

/-- Both placements produce one of these five lengths. -/
theorem admissible_length (t : ℕ) (i k : Fin 3) :
    admissibleLength t (secondLengths (reserveUnit t i) k) := by
  fin_cases i <;> fin_cases k <;> simp [admissibleLength,secondLengths,reserveUnit] <;> omega

/-- The new pool is fixed on a common subset of the endpoint class.
The tag encodes exactly the visible words on the intermediate class. -/
def refinedLists (A : Finset (W N)) (v : W N → ℕ → Word (Fin N))
    (C : W N → ℕ → Finset (Fin N)) (p m t : ℕ) (j : ℝ) : Prop :=
  ∃ (w : Fin 3 → Fin (N/5) ↪ Fin N) (c : ℕ → Fin 3) (i : Fin 3) (s : ℕ)
      (E V : Finset (W N)) (mp : 0 < m),
    poolOrder N w ∧ admissibleLength t s ∧ E ⊆ A ∧ V ⊆ E ∧ V.Nonempty ∧ A.card ≤ 32*V.card ∧
      predictionAt E V v c p w i C mp s (5*(j-215)/34)

end Branching.Program.SuperlinearTime
end

noncomputable section
namespace Branching.Program.SuperlinearTime
open Finset Real TraceBias ThreeReturns ThreeReturns.Walk Family.Canonical
open Witness Witness.Graph ClockEntropy ThreeReturns.Mixture
open scoped Classical
variable {N p t T D m : ℕ} {Q : Type} {G : Graph (Fin N) Q}
  {B L : Finset (Bits (Fin N))} {b : Bool} {S j : ℝ}
  {A E : Finset (Bits (Fin N))} {v : W N → ℕ → Word (Fin N)}
  {c : ℕ → Fin 3} {w : Fin 3 → Fin (N/5) ↪ Fin N}

/-- Apply the two moment bounds to the same prescribed endpoint class.
The first application determines which labels to retain in the second. -/
theorem choose_twice (P : Partition G L T p) (hn : 5 ≤ N) (hd : D ≤ N) (hj : 8 ≤ j)
    (ht : 0 < t) (js : 20 * (t:ℝ) * exp j ≤ 2*D)
    (pos : ∀ x ∈ P.domain, quartic N x = b)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D))
    (cost : deficit N P.domain.card + 2 ≤ t)
    (sub : B ⊆ P.domain) (large : P.domain.card ≤ 2*B.card)
    (mp : 0 < m) (avail : ∀ i, ∃ c' : ℕ → Fin 3, (∀ a < p, i ≠ c a → c' a = 0) ∧
      ∀ k l, ∀ x ∈ B, m ≤ (freeSteps P.tested p c' (threePools N l) k x).card) :
    refinedLists P.domain P.word P.tested p m t j := by
  have enough (v : ℕ) (hv : v ≤ 2*t) : 10 * (v:ℝ) * exp j ≤ 2*D := by
    apply le_trans _ js
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    linarith [show (v:ℝ) ≤ 2*t by exact_mod_cast hv]
  have ne : B.Nonempty := card_pos.mp (by have := P.nonempty.card_pos;omega)
  have d : deficit N B.card ≤ t :=
    (quarter_loss P.nonempty ne (by omega)).trans cost
  obtain ⟨i,E,se,big,low⟩ := reserve_label hn hd ht hj (enough t (by omega))
    err sub (fun x hx ↦ pos x (sub hx)) (partition_compatible (c:=c) P (Or.inl rfl)) ne d
  obtain ⟨w,hw,rare⟩ := place_cell se low
  obtain ⟨c',keep,free⟩ := avail i
  have sz (k : Fin 3) (x : W N) (hx : x ∈ E) :
      m ≤ (freeSteps P.tested p c' (w k) k x).card := by
    rcases hw with rfl|rfl
    · exact free k k x (se hx)
    exact free k _ x (se hx)
  have live : E.Nonempty := card_pos.mp (by have := ne.card_pos;omega)
  have bd : t ≤ reserveUnit t i ∧ reserveUnit t i ≤ 2*t := by
    fin_cases i <;> simp [reserveUnit] <;> omega
  have h : deficit N E.card ≤ 3*reserveUnit t i := by
    linarith [quarter_loss ne live big,show (t:ℝ) ≤ reserveUnit t i by exact_mod_cast bd.1,
      show (1:ℝ) ≤ t by exact_mod_cast ht]
  have top := se.trans sub
  obtain ⟨k,V,sv,nv,few,view⟩ := reserved_pool hn hd (Nat.lt_of_lt_of_le ht bd.1)
    hj (enough _ bd.2) hw err (fun x hx ↦ pos x (top hx)) (subpool_words P top hw)
    rare (reserve_refines keep) live h mp sz
  exact ⟨w,c',k,_,E,V,mp,hw,admissible_length t i k,top,sv,nv,by omega,view⟩

end Branching.Program.SuperlinearTime
end

noncomputable section
namespace Branching.Program.SuperlinearTime
open Finset Real TraceBias ThreeReturns ThreeReturns.Walk Family.Canonical
open Witness Witness.Graph ClockEntropy ThreeReturns.Mixture
open scoped Classical
variable {N p t T D m : ℕ} {Q : Type} {G : Graph (Fin N) Q}
  {B L : Finset (Bits (Fin N))} {b : Bool} {S j : ℝ}
  {A E : Finset (Bits (Fin N))} {v : W N → ℕ → Word (Fin N)}
  {c : ℕ → Fin 3} {w : Fin 3 → Fin (N/5) ↪ Fin N}

/-- The original graph hypotheses imply the improved finite exponent on
every endpoint class of the required size. -/
theorem refined_predictions [Fintype Q] {d : ℕ} (hn : 5 ≤ N) (hd : D ≤ N)
    (ne : L.Nonempty) (ok : ∀ x ∈ L, quartic N x = b ∧ G.Short T x)
    (space : (Fintype.card Q:ℝ) ≤ (2:ℝ)^S)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D))
    (dp : 0 < d) (time : 1024 * (T:ℝ) ≤ d * ((N/5:ℕ):ℝ))
    (big : exp (16*d) ≤ (p:ℝ)) (hj : 8 ≤ j) (room : 20 * p * exp j ≤ budgetRatio N D S L.card)
    (P : Partition G L T p) (size : L.card ≤ Fintype.card Q ^ p * P.domain.card) :
    ∃ m : ℕ, 0 < m ∧ log (((N/5:ℕ):ℝ)/m) ≤ 5*d ∧
       refinedLists P.domain P.word P.tested p m ⌈p * (S + deficit N L.card + 2)⌉₊ j := by
  have live : 1 ≤ S + deficit N L.card + 2 := by
    linarith [nonnegativeSpace G space,deficit_nonneg L ne]
  have hi := (le_div_iff₀ (show 0 < S + deficit N L.card + 2 by linarith)).mp room
  have spare : (p:ℝ) * exp 4 ≤ D := by
    refine le_trans ?_ ((le_mul_of_one_le_right (by positivity) live).trans hi)
    gcongr
    · linarith [Nat.cast_nonneg (α:=ℝ) p]
    · linarith
  obtain ⟨pp,fit,np⟩ := radius hd spare big (by positivity)
  obtain ⟨m,mp,range,small⟩ := free_scale dp np
  obtain ⟨c,B,sub,large,avail⟩ := split_selection P hn dp time big fit range
  let a := p * (S + deficit N L.card + 2)
  have ap : 1 ≤ a := one_le_mul_of_one_le_of_one_le (by exact_mod_cast pp) live
  have step : 20 * (↑⌈a⌉₊:ℝ) * exp j ≤ 2*D := by
    have le : (↑⌈a⌉₊:ℝ) ≤ 2*a := by linarith [Nat.ceil_lt_add_one (show 0 ≤ a by linarith)]
    calc
      _ ≤ 20 * (2*a) * exp j := by gcongr
      _ = 2*(20*p*exp j*(S+deficit N L.card+2)) := by unfold a; ring
      _ ≤ _ := by linarith
  exact ⟨m,mp,small,choose_twice P hn hd hj (Nat.ceil_pos.mpr (by linarith : 0 < a)) step
    (fun x hx ↦ (ok x (P.sub hx)).1) err ((record_cost P ne pp size space).trans (Nat.le_ceil a))
    sub large mp avail⟩

/-- The endpoint class itself is selected from the input experiment. -/
theorem graph_refined_predictions [Fintype Q] {d : ℕ} (hn : 5 ≤ N) (hd : D ≤ N)
    (ne : L.Nonempty) (ok : ∀ x ∈ L, quartic N x = b ∧ G.Short T x)
    (space : (Fintype.card Q:ℝ) ≤ (2:ℝ)^S)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D))
    (dp : 0 < d) (time : 1024 * (T:ℝ) ≤ d * ((N/5:ℕ):ℝ))
    (big : exp (16*d) ≤ (p:ℝ)) (hj : 8 ≤ j) (room : 20 * p * exp j ≤ budgetRatio N D S L.card) :
    ∃ P : Partition G L T p, L.card ≤ Fintype.card Q ^ p * P.domain.card ∧
    ∃ m : ℕ, 0 < m ∧ log (((N/5:ℕ):ℝ)/m) ≤ 5*d ∧
       refinedLists P.domain P.word P.tested p m ⌈p * (S + deficit N L.card + 2)⌉₊ j := by
  have pp : 0 < p := by exact_mod_cast ((exp_pos _).trans_le big)
  obtain ⟨P,size⟩ := partition_size ne (fun x hx ↦ (ok x hx).2) pp
  exact ⟨P,size,refined_predictions hn hd ne ok space err dp time big hj room P size⟩

end Branching.Program.SuperlinearTime
end
