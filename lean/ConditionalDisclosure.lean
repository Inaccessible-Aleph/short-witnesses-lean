import RandomAddressLists

/-!
# Conditional entropy after disclosing selected words

A mutual certificate of an observation distinguishes it from another one
when both certificates are tested on the two points. On a public list of
addresses avoiding both certificates there is at most one possible report.
We use the posterior given that report, with all probabilities under the
original law of the three walks.

For ordered words, the tests in a small family of slots give just such
certificates. Hence revealing those words still leaves high conditional
entropy, even for labels satisfying only the mixed reachability condition.
-/

noncomputable section
namespace Branching.Program.SuperlinearTime
open Finset Real TraceBias ThreeReturns ThreeReturns.Walk Family.Canonical
open Witness Witness.Graph ClockEntropy ThreeReturns.Mixture
open scoped Classical
variable {N p t T D m : ℕ} {Q : Type} {G : Graph (Fin N) Q}
  {B L : Finset (Bits (Fin N))} {b : Bool} {S j : ℝ}

namespace PublicLists

open Rectangles Rectangles.Slots
variable {k : ℕ}

/-! ## Information certified by exposed sites -/

section

variable {U H : Type} [Fintype U]
variable (A : Trial B (Directions N t)) (l : W N → Directions N t → Record U)
variable (h : Fin 3 → W N → Directions N t → H) (V : W N → Directions N t → Finset (Fin N))

/-- Actual visible labels and observations, with extra information supplied to the observer. -/
def disclosed (i : Fin 3) (x : W N) (d : Directions N t) :=
  ((missing i x d,h i x d),side (l x d) i)

omit [Fintype U] in
/-- Even triples of compatible pairs from three different atoms must certify acceptance. -/
def sufficient (G : Graph (Fin N) Q) (T : ℕ) :=
  ∀ x d r, (∀ i, ∃ y ∈ B, ∃ e, 0 < A.q y e ∧ missing i y e = missing i x d ∧
    side (l y e) i = side r i) → G.Short T x

/-- Mutual certificates are tested only between supported atoms with the same view.
The observer need not be able to recognize the certifying sites. -/
def localInfo (k : ℕ) :=
  (∀ x ∈ B, ∀ d, 0 < A.q x d → 2*k*(V x d).card ≤ N/5 ∧ avoids (V x d) d) ∧
  ∀ i, ∀ x ∈ B, ∀ y ∈ B, ∀ d e, 0 < A.q x d → 0 < A.q y e →
    missing i x d = missing i y e → (∀ v ∈ V x d ∪ V y e, x v = y v) → h i x d = h i y e

/-- With the proposed sites hidden, this atom can certify the extra information. -/
def representative (M : Finset (Fin N)) (i : Fin 3) (z : View N t) (u : H) :=
  ∃ x ∈ B, ∃ d, 0 < A.q x d ∧ missing i x d = z ∧ h i x d = u ∧
    displaced x d ⊆ M ∧ M ⊆ (V x d)ᶜ

/-- All representatives give the same answer, even though their underlying words can differ. -/
theorem representative_unique (good : localInfo A h V k) {M : Finset (Fin N)}
    {i : Fin 3} {z : View N t} {u v : H}
    (first : representative A h V M i z u) (second : representative A h V M i z v) :
    u = v := by
  obtain ⟨x,hx,d,a,eq,rfl,sub,free⟩ := first
  obtain ⟨y,hy,e,b,st,rfl,sub',free'⟩ := second
  have same := eq.trans st.symm
  refine good.2 i x hx y hy d e a b same ?_
  intro r hr
  have miss : r ∉ M := by
    intro mem
    exact (mem_union.mp hr).elim (mem_compl.mp (free mem)) (mem_compl.mp (free' mem))
  have left : observations x d i r = x r := by
    by_contra fail
    exact miss (sub (mem_filter.mpr ⟨mem_univ _,i,fail⟩))
  have right : observations y e i r = y r := by
    by_contra fail
    exact miss (sub' (mem_filter.mpr ⟨mem_univ _,i,fail⟩))
  rw [← left,← right,← decode_missing,← decode_missing y,same]

/-- Read the posterior with the extra information fixed by the exposed bits. -/
def reported (M : Finset (Fin N)) (i : Fin 3) (z : View N t) : U × U → ℝ :=
  if p : ∃ u, representative A h V M i z u then
    A.amplitude (disclosed l h i) (z,p.choose)
  else fun _ ↦ 0

/-- A point with no representative contributes the zero matrix. -/
theorem report_unit (M : Finset (Fin N)) (i : Fin 3) (z : View N t) :
    energy (reported A l h V M i z) ≤ 1 := by
  unfold reported
  split
  · exact A.amplitude_unit _ _
  simp [energy]

/-- The matrix at a representative is exactly the conditional amplitude under the given law. -/
theorem report_at (good : localInfo A h V k) {M : Finset (Fin N)}
    {i : Fin 3} {z : View N t} {u : H} (rep : representative A h V M i z u) :
    reported A l h V M i z = A.amplitude (disclosed l h i) (z,u) := by
  unfold reported
  split
  · next p => rw [representative_unique A h V good p.choose_spec rep]
  next no => exact (no ⟨u,rep⟩).elim

/-- Each positive matrix entry occurs with the indicated view at a supported atom. -/
theorem report_origin {M : Finset (Fin N)} {i : Fin 3} {z : View N t} {r : U × U}
    (hp : 0 < reported A l h V M i z r) :
    ∃ y ∈ B, ∃ e, 0 < A.q y e ∧ missing i y e = z ∧ side (l y e) i = r := by
  unfold reported at hp
  split at hp
  · obtain ⟨y,hy,e,pe,same⟩ := A.amplitude_origin _ hp
    exact ⟨y,hy,e,pe,(Prod.mk.inj (Prod.mk.inj same).1).1,(Prod.mk.inj same).2⟩
  exact (lt_irrefl _ hp).elim

/-- Restricting the set of reports cannot introduce negative entries. -/
theorem report_nn (M : Finset (Fin N)) (i : Fin 3) (z : View N t) (r : U × U) :
    0 ≤ reported A l h V M i z r := by
  unfold reported
  split
  · exact sqrt_nonneg _
  exact le_rfl

/-- Weight of a single consistent triple in the contraction. -/
def triple (M : Finset (Fin N)) (x : W N) (d : Directions N t) (r : Record U) :=
  ∏ i, reported A l h V M i (missing i x d) (side r i)

/-- Summation over one common triple coordinates all three predictions. -/
theorem triple_sum (M : Finset (Fin N)) (x : W N) (d : Directions N t) :
    contract (reported A l h V M) x d = ∑ r, triple A l h V M x d r := by
  simp only [contract,network_sum,triple,Fin.prod_univ_three]

/-- A nonnegative test, without any support condition on its argument. -/
def reportTest (M : Finset (Fin N)) : Test N t U where
  entry := reported A l h V M
  norm := report_unit A l h V M
  positive x d := by
    rw [triple_sum]
    exact sum_nonneg fun r _ ↦ prod_nonneg fun i _ ↦ report_nn _ _ _ _ _ _ _ _

/-- Each positive summand supplies the three witnesses required for a splice. -/
theorem test_sound (legal : sufficient A l G T) (M : Finset (Fin N)) (x : W N)
    (d : Directions N t) (hit : 0 < Slots.score (reportTest A l h V M) x d) :
    G.Short T x := by
  change 0 < contract (reported A l h V M) x d at hit
  rw [triple_sum] at hit
  obtain ⟨r,pr⟩ : ∃ r, 0 < triple A l h V M x d r := by
    by_contra! no
    exact hit.not_ge (sum_nonpos fun r _ ↦ no r)
  apply legal x d r
  intro i
  refine report_origin A l h V (M:=M) ((report_nn ..).lt_of_ne fun no ↦ ?_)
  exact pr.ne' (prod_eq_zero (mem_univ i) no.symm)

/-- On compatible tables the actual triple of labels alone contributes the desired product. -/
theorem actual_score (good : localInfo A h V k) {x : W N} (hx : x ∈ B)
    {d : Directions N t} (p : 0 < A.q x d)
    (a : Choices k t) (M : Tables N k t) (ok : M ∈ compatible (V x d) a d) :
    A.overlap (disclosed l h) x d ≤ Slots.score (reportTest A l h V (mask M)) x d := by
  have all : displaced x d ⊆ mask M := by
    have e := masked M a x
    rwa [compatible_draws ok] at e
  have vis (i) : representative A h V (mask M) i (missing i x d) (h i x d) :=
    ⟨x,hx,d,p,rfl,rfl,all,compatible_mask ok (good.1 x hx d p).2⟩
  change _ ≤ contract (reported A l h V (mask M)) x d
  rw [triple_sum]
  have pay : A.overlap (disclosed l h) x d = triple A l h V (mask M) x d (l x d) := by
    refine prod_congr rfl fun i _ ↦ ?_
    rw [report_at A l h V good (vis i)]
    rfl
  rw [pay]
  exact single_le_sum (f:=triple A l h V (mask M) x d)
    (fun _ _ ↦ prod_nonneg fun _ _ ↦ report_nn _ _ _ _ _ _ _ _) (mem_univ _)

/-- The cost of all three reports is at most one bit per sampled address. -/
theorem hints_transfer (np : 0 < N/5) (kp : 0 < k)
    (good : localInfo A h V k) {x : W N} (hx : x ∈ B) :
    (avg fun d ↦ A.overlap (disclosed l h) x d * (if 0 < A.q x d then (1:ℝ) else 0)) ≤
      2^(14*t) * avg fun y : Tables N k t × Choices k t ↦
        Slots.score (reportTest A l h V (mask y.1)) x (draws y.1 y.2) := by
  refine table_transfer np kp _ (fun M ↦ Slots.score (reportTest A l h V (mask M)) x)
    (fun M d ↦ (reportTest A l h V (mask M)).positive x d) _ (A.overlap_nn _ x) ?_
  intro d p
  exact ⟨_,(good.1 x hx d p).1,actual_score A l h V good hx p⟩

end

/-! ## The price of the three disclosures -/

section

/-- In Jensen's inequality the lower bound already comes from the supported atoms. -/
theorem observed_mass {X D Y C : Type} {S : Finset X} [Fintype D] [Fintype C]
    (A : Trial S D) (M : Fin 3 → X → D → Y × C) (ne : S.Nonempty) :
    S.card * exp (A.choiceEntropy - A.sideEntropy M) ≤
      ∑ x ∈ S, ∑ d, A.overlap M x d * (if 0 < A.q x d then (1:ℝ) else 0) := by
  let f := fun x d ↦ A.overlap M x d * (if 0 < A.q x d then (1:ℝ) else 0)
  let a := A.choiceEntropy - A.sideEntropy M
  let g (x : X) := ∑ d, A.q x d * (log (f x d) - log (A.q x d))
  have eq : av S g = a := by
    have e (x) (hx : x ∈ S) (d) : A.q x d * log (f x d) =
        A.q x d * log (A.overlap M x d) := by
      rcases (A.nonneg x hx d).eq_or_lt with h|h
      · rw [← h,zero_mul,zero_mul]
      simp [f,h]
    have ee : av S g = av S fun x ↦
        (∑ d, A.q x d * log (A.overlap M x d)) - ∑ d, A.q x d * log (A.q x d) := by
      unfold av
      congr 1
      refine sum_congr rfl fun x hx ↦ ?_
      simp only [g,mul_sub,sum_sub_distrib,e x hx]
    rw [ee,av_sub,A.log_overlap M]
    unfold a Trial.choiceEntropy
    ring
  have cost (x) (hx : x ∈ S) :
      (g x-a+1)*exp a ≤ ∑ d, f x d := by
    obtain ⟨p,l⟩ := Trial.gibbs (A.q x) (f x) (A.nonneg _ hx) (A.norm _ hx)
      (fun d ↦ mul_nonneg (A.overlap_nn _ _ _) (by split <;> norm_num)) (fun d hd ↦ by
        rw [show f x d = A.overlap M x d by simp [f,hd]]
        exact prod_pos fun i _ ↦ A.amplitude_used _ hx hd)
    have t := mul_le_mul_of_nonneg_right (add_one_le_exp (g x-a)) (exp_pos a).le
    rw [← exp_add,sub_add_cancel] at t
    exact t.trans ((exp_le_exp.mpr l).trans_eq (exp_log p))
  refine le_trans ?_ (sum_le_sum cost)
  have cp : 0 < (S.card:ℝ) := by exact_mod_cast ne.card_pos
  have eq' := (div_eq_iff cp.ne').mp eq
  rw [← sum_mul,sum_add_distrib,sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,eq']
  unfold a;exact le_of_eq (by ring)

variable {U H : Type} [Fintype U]
variable (A : Trial B (Directions N t)) (l : W N → Directions N t → Record U)
variable (h : Fin 3 → W N → Directions N t → H) (V : W N → Directions N t → Finset (Fin N))

/-- The mean is restricted to supported atoms. The posterior is evaluated under A,
whereas the averaging weights here are uniform over the three strings. -/
theorem reported_mass (good : localInfo A h V k) (legal : sufficient A l G T)
    (hn : 5 ≤ N) (hd : D ≤ N) (ht : 0 < t) (hj : 8 ≤ j) (hk : exp j ≤ k)
    (js : (t:ℝ) * exp j ≤ 2*D) (ne : B.Nonempty) (cap : deficit N B.card ≤ t)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D)) :
    (∑ x ∈ B, avg fun d ↦ A.overlap (disclosed l h) x d *
      (if 0 < A.q x d then (1:ℝ) else 0)) ≤ B.card * exp (-(t:ℝ)*(j-220)) := by
  let F := fun M : Tables N k t ↦ reportTest A l h V (mask M)
  have a := listed_assignment (fun M (_ : Fin 1) ↦ F M)
    (fun M x d hit ↦ test_sound A l h V legal _ x d (hit 0))
    hn hd ht hj hk js ne cap err
  simp only [Fin.prod_univ_one] at a
  have kp : 0 < k := by exact_mod_cast (exp_pos _).trans_le hk
  have h1 := sum_le_sum fun x (hx : x ∈ B) ↦ hints_transfer A l h V (by omega) kp good hx
  rw [← mul_sum] at h1
  have price : (2:ℝ)^(14*t) ≤ exp (14*t) := by
    have e : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
    simpa [← exp_nat_mul] using pow_le_pow_left₀ (by norm_num) e (14*t)
  refine h1.trans ((mul_le_mul_of_nonneg_left a (by positivity)).trans
    ((mul_le_mul_of_nonneg_right price (by positivity)).trans_eq ?_))
  rw [mul_left_comm,← exp_add]
  congr 2
  ring

/-- For arbitrary joint draws, add the entropy deficit of the three strings relative to
the full pools to half the sum of the three conditional entropies, all in nats. -/
theorem conditional_entropy (good : localInfo A h V k) (legal : sufficient A l G T)
    (hn : 5 ≤ N) (hd : D ≤ N) (ht : 0 < t) (hj : 8 ≤ j) (hk : exp j ≤ k)
    (js : (t:ℝ) * exp j ≤ 2*D) (ne : B.Nonempty) (cap : deficit N B.card ≤ t)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D)) :
    t*(j-220) ≤ 14*(t:ℝ)*log ((N/5:ℕ):ℝ) - A.choiceEntropy +
      A.sideEntropy (disclosed l h) := by
  have np : 0 < N/5 := by omega
  have mass := reported_mass A l h V good legal hn hd ht hj hk js ne cap err
  simp_rw [avg_eq,← sum_div,Forecast.card_directions,Nat.cast_pow] at mass
  have cert := observed_mass A (disclosed l h) ne
  have ub := cert.trans ((div_le_iff₀ (by positivity)).mp mass)
  rw [mul_assoc, mul_le_mul_iff_right₀ (by exact_mod_cast ne.card_pos :
    (0:ℝ) < B.card)] at ub
  have e := log_le_log (exp_pos _) ub
  rw [log_exp,log_mul (exp_pos _).ne' (by positivity),log_exp,log_pow] at e
  push_cast at e
  linarith only [e]

end

/-! ## Actual probabilities on the free sites -/

section

variable (P : Partition G L T p) (c : ℕ → Fin 3)
variable (mp : 0 < m) (valid : ∀ x ∈ B, eligible P P.word c m x (x,x,x))

/-- Independently choose each string with replacement from its own free sites. -/
def fromFree (t : ℕ) (mp : 0 < m) (valid : ∀ x ∈ B, eligible P P.word c m x (x,x,x)) :
    Trial B (Directions N t) where
  q x d := if d ∈ freeStrings P c t x then 1 / ((freeStrings P c t x).card:ℝ) else 0
  nonneg x hx d := by split <;> positivity
  norm x hx := by
    have high : 0 < (freeStrings P c t x).card :=
      (pow_pos mp (14*t)).trans_le (sequences_card (valid x hx))
    rw [← sum_filter]
    simp [high.ne']

/-- The entropy of these draws is a sum of logarithms of their actual numbers of options. -/
theorem free_entropy (t : ℕ) (ne : B.Nonempty) :
    14*(t:ℝ)*log m ≤ (fromFree P c t mp valid).choiceEntropy := by
  rw [Trial.choiceEntropy,le_neg,← av_const ne (-(14*(t:ℝ)*log m))]
  unfold av
  refine div_le_div_of_nonneg_right (sum_le_sum fun x hx ↦ ?_) (by positivity)
  rw [le_neg]
  let s := freeStrings P c t x
  have high : m^(14*t) ≤ s.card := sequences_card (valid x hx)
  have lo : (0:ℝ) < (m:ℝ)^(14*t) := by positivity
  have le : (m:ℝ)^(14*t) ≤ s.card := by exact_mod_cast high
  have pos := lo.trans_le le
  refine le_trans ?_ (b:=log (s.card:ℝ)) ?_
  · simpa only [log_pow,Nat.cast_mul,Nat.cast_ofNat] using log_le_log lo le
  have q (d) : (fromFree P c t mp valid).q x d * log ((fromFree P c t mp valid).q x d) =
      if d ∈ s then 1/(s.card:ℝ) * log (1/(s.card:ℝ)) else 0 := by
    by_cases h : d ∈ freeStrings P c t x <;> simp [fromFree,s,h]
  simp_rw [q]
  rw [← sum_filter]
  simp [one_div,log_inv,pos.ne']

variable {U H : Type} [Fintype U] (l : W N → Directions N t → Record U)
variable (h : Fin 3 → W N → Directions N t → H) (V : W N → Directions N t → Finset (Fin N))

/-- A tail bound on simultaneous posterior prediction under the same start-dependent law. -/
theorem actual_tail
    (good : localInfo (fromFree P c t mp valid) h V k)
    (legal : sufficient (fromFree P c t mp valid) l G T)
    (hn : 5 ≤ N) (hd : D ≤ N) (ht : 0 < t) (hj : 8 ≤ j) (hk : exp j ≤ k)
    (js : (t:ℝ) * exp j ≤ 2*D) (ne : B.Nonempty) (cap : deficit N B.card ≤ t)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D)) (u : ℝ) :
    let A := fromFree P c t mp valid
    conditional B (freeStrings P c t) (fun x d ↦ exp (-u) ≤ A.overlap (disclosed l h) x d) ≤
      exp (u-t*(j-220-14*log (((N/5:ℕ):ℝ)/m))) := by
  intro A
  let M := disclosed l h
  let E := fun x d ↦ exp (-u) ≤ A.overlap M x d
  let F := fun x d ↦ 0 < A.q x d ∧ E x d
  have incl : conditional B (freeStrings P c t) E ≤ conditional B (freeStrings P c t) F := by
    refine conditional_le _ (fun x hx d hd e ↦ ⟨?_,e⟩)
    have z : 0 < (freeStrings P c t x).card := card_pos.mpr ⟨d,hd⟩
    simp only [A,fromFree,ite_eq_left hd]
    positivity
  have step (x : W N) (d : Directions N t) :
      exp (-u) * (if F x d then (1:ℝ) else 0) ≤
        A.overlap M x d * (if 0 < A.q x d then (1:ℝ) else 0) := by
    split
    · next e => rw [ite_eq_left e.1,mul_one,mul_one]; exact e.2
    rw [mul_zero]
    exact mul_nonneg (A.overlap_nn M x d) (by split <;> norm_num)
  have pass := reported_mass A l h V good legal hn hd ht hj hk js ne cap err
  have pbound : probability B F ≤ exp (u-t*(j-220)) := by
    have bp : (0:ℝ) < B.card := by exact_mod_cast ne.card_pos
    rw [probability,div_le_iff₀ bp]
    apply (mul_le_mul_iff_right₀ (exp_pos (-u))).mp
    rw [mul_sum]
    refine le_trans (sum_le_sum fun x _ ↦ ?_) (pass.trans_eq ?_)
    · rw [← avg_mul]
      refine avg_mono fun d ↦ ?_
      by_cases f : F x d <;> simpa only [f,↓reduceIte] using step x d
    rw [mul_comm (exp (u-t*(j-220))) (B.card:ℝ),mul_left_comm (exp (-u)),← exp_add]
    congr 2
    ring
  refine incl.trans ((sample F _ hn mp (fun x hx ↦ sequences_card (valid x hx))).trans ?_)
  refine (mul_le_mul_of_nonneg_left pbound (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  congr 1
  ring

end

/-! ## Mixed reachability -/

section

variable (P : Partition G L T p) (c : ℕ → Fin 3) {U : Type}

/-- Passing every slot within its own budget is enough, including empty slots. -/
theorem concatenate {q : Q} {a : List ℕ} {ts : List Q} {y : W N} {w : ℕ → Word (Fin N)}
    (walk : G.reads y w q a ts) (x : W N)
    (ok : ∀ i < a.length, ∃ v, language G q a ts i v ∧ Fits x v) :
    ∃ v, G.Walk q v G.sink ∧ Fits x v ∧ v.length ≤ a.sum := by
  induction a generalizing q ts with
  | nil =>
    rw [reads] at walk
    rw [walk.2]
    exact ⟨[],.empty _,by simp [Fits],by simp⟩
  | cons n a ih =>
    cases ts with
    | nil => exact False.elim walk
    | cons u ts =>
      rw [reads] at walk
      obtain ⟨v,hv,fit⟩ := ok a.length (by simp)
      simp only [language,↓reduceIte] at hv
      obtain ⟨e,he,fe,le⟩ := ih walk.2.2 (fun i hi ↦ by
        simpa [language,hi.ne] using ok i (by simp;omega))
      exact ⟨v++e,hv.1.join he,fits_append.mpr ⟨fit,fe⟩,
        by rw [List.length_append,List.sum_cons]; exact Nat.add_le_add hv.2 le⟩

/-- The three components may be any names admitting mixed reachability at the slot endpoints. -/
def permitsMixing (l : W N → Record U) :=
  ∀ a < p, ∀ x : W N, ∀ y ∈ P.domain, ∀ z ∈ P.domain,
    ∀ i j : Fin 3, i ≠ j →
    (∀ v, (∀ r, threePools N i r ≠ v) → y v = x v) →
    (∀ v, (∀ r, threePools N j r ≠ v) → z v = x v) →
    colour (l y) (c a) = colour (l z) (c a) → passage P a x

/-- Neither the center nor the mixed inputs are required to lie in the chosen class. -/
theorem mixed_sufficient (sub : B ⊆ P.domain)
    (A : Trial B (Directions N t)) (l : W N → Record U) (ok : permitsMixing P c l) :
    sufficient A (fun x _ ↦ l x) G T := by
  intro x d r hit
  obtain ⟨y,hy⟩ := P.nonempty
  rw [← P.budget]
  apply concatenate (P.valid y hy)
  rw [P.length]
  intro a ha
  obtain ⟨u,hu,e,_,eu,lh⟩ := hit (leftIndex (c a))
  obtain ⟨v,hv,f,_,ev,rh⟩ := hit (rightIndex (c a))
  have dl : ∀ i, leftIndex i ≠ i := by decide
  have dr : ∀ i, rightIndex i ≠ i := by decide
  have diff : ∀ i, leftIndex i ≠ rightIndex i := by decide
  exact ok a ha x u (sub hu) v (sub hv) _ _ (diff (c a)) (same_exterior eu)
    (same_exterior ev) ((share (dl _) lh).trans (share (dr _) rh).symm)

/-- Each color uses a representative input as a name for its tuple of selected words. -/
def wordTriple (x : W N) : Record (W N) :=
  (wordName P c 0 x,wordName P c 1 x,wordName P c 2 x)

/-- A name determines every selected word of its color. -/
theorem triple_word {a : ℕ} (ha : a < p) (x : W N) :
    P.word (colour (wordTriple P c x) (c a)) a = P.word x a := by
  have e (i) : colour (wordTriple P c x) i = wordName P c i x := by fin_cases i <;> rfl
  rw [e]
  have h : colorWords P c (c a) (wordName P c (c a) x) = colorWords P c (c a) x :=
    Classical.choose_spec (show ∃ z, colorWords P c (c a) z = colorWords P c (c a) x from ⟨x,rfl⟩)
  simpa [colorWords,ha] using congrFun h a

/-- Either representative agrees with the mixed input at each position of the common word. -/
theorem words_mix : permitsMixing P c (wordTriple P c) := by
  intro a ha x y hy z hz i j ij ey ez eq
  have e : P.word y a = P.word z a := (triple_word P c ha y).symm.trans
    ((congrArg (fun v ↦ P.word v a) eq).trans (triple_word P c ha z))
  refine ⟨P.word y a,in_language (P.valid y hy) a (ha.trans_eq P.length.symm),?_⟩
  intro u hu
  by_cases r : ∀ l, threePools N i l ≠ u.1
  · exact (ey _ r).symm.trans (P.fit y hy a ha _ hu)
  push Not at r
  obtain ⟨l,el⟩ := r
  refine (ez _ (fun v h ↦ (table N).pools.apart i j ij l v (el.trans h.symm))).symm.trans ?_
  exact P.fit z hz a ha _ (e ▸ hu)

end

/-! ## Certificates from ordered words -/

section

variable (P : Partition G L T p) (c : ℕ → Fin 3) (R : Finset (Fin p))

/-- Even a site drawn twice is unused by every word visible from that pool. -/
theorem unused_avoids {x : W N} {d : Directions N t} (hd : d ∈ freeStrings P c t x) :
    avoids (visibleSites P R c x) d := by
  have away {i : Fin 3} {a : Fin (N/5)} (ha : a ∈ unused P.word c p (x,x,x) i) :
      threePools N i a ∉ visibleSites P R c x := by
    intro read
    obtain ⟨l,_,hl⟩ := mem_biUnion.mp read
    obtain ⟨test,seen⟩ := mem_inter.mp hl
    obtain ⟨j,ne,b,e⟩ := (mem_filter.mp seen).2
    have same : j = i := by
      by_contra u
      exact (table N).pools.apart j i u b a e
    have miss := (mem_filter.mp ha).2 l l.isLt (same ▸ ne)
    have eq : recordWord P.word c (x,x,x) l = P.word x l := by
      unfold recordWord
      generalize c l = u
      fin_cases u <;> rfl
    rw [eq] at miss
    exact miss (List.mem_toFinset.mp test)
  obtain ⟨a,h⟩ := mem_product.mp hd
  obtain ⟨b,e⟩ := mem_product.mp h
  exact ⟨fun i ↦ away (Fintype.mem_piFinset.mp a i),fun i ↦ away (Fintype.mem_piFinset.mp b i),
    fun i ↦ away (Fintype.mem_piFinset.mp e i)⟩

/-- Each observer is told the selected words in the visible slots of a specified set.
The positions of those words need not be given beforehand. -/
def revealed (i : Fin 3) (x : W N) (a : Fin p) :=
  if a ∈ R ∧ i ≠ c a then P.word x a else []

/-- A visible word fits the other endpoint when its tests in the relevant pool agree. -/
theorem opposite_fit {i : Fin 3} {x y : W N} {d e : Directions N t}
    (same : missing i x d = missing i y e)
    (hx : x ∈ P.domain) (eq : ∀ v ∈ visibleSites P R c x, x v = y v)
    (a : Fin p) (ha : a ∈ R) (vis : i ≠ c a) : Fits y (P.word x a) := by
  intro u hu
  refine Eq.trans ?_ (P.fit x hx a a.isLt u hu)
  symm
  by_cases r : ∀ l, threePools N i l ≠ u.1
  · exact same_exterior same _ r
  push Not at r
  refine eq _ (mem_biUnion.mpr ⟨a,ha,mem_inter.mpr ⟨?_,?_⟩⟩)
  · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,rfl⟩)
  exact mem_filter.mpr ⟨mem_univ _,i,vis,r⟩

/-- The order excludes either strict rank comparison. No single word need force its own name. -/
theorem mutual_report {i : Fin 3} {x y : W N} {d e : Directions N t}
    (same : missing i x d = missing i y e) (hx : x ∈ P.domain) (hy : y ∈ P.domain)
    (eq : ∀ v ∈ visibleSites P R c x ∪ visibleSites P R c y, x v = y v) :
    revealed P c R i x = revealed P c R i y := by
  funext a
  unfold revealed
  split
  · next ok =>
    apply (P.order.faithful a x hx y hy).mp
    apply le_antisymm
    · exact le_of_not_gt fun gt ↦ P.order.earlier a y hy x hx gt
        (opposite_fit P c R same.symm hy (fun _ r ↦ (eq _ (mem_union_right _ r)).symm)
          a ok.1 ok.2)
    exact le_of_not_gt fun gt ↦ P.order.earlier a x hx y hy gt
      (opposite_fit P c R same hx (fun _ r ↦ eq _ (mem_union_left _ r)) a ok.1 ok.2)
  rfl

end

/-! ## A fixed disclosure and an adaptive choice -/

section

variable (P : Partition G L T p) (c : ℕ → Fin 3)
variable (mp : 0 < m) (valid : ∀ x ∈ B, eligible P P.word c m x (x,x,x))

/-- A set of slots that can be disclosed on the whole class. -/
def affordableSet (R : Finset (Fin p)) (K j : ℝ) :=
  (R.card:ℝ) ≤ p * exp (-j) / (36*(K+1))

/-- The visible positions of a small family give mutual certificates of its word tuple. -/
theorem words_local {K : ℝ} (kp : 1 ≤ K) (time : (T:ℝ) ≤ K*N) (hn : 5 ≤ N)
    (pp : 0 < p) (pn : p ≤ N) (jp : 0 ≤ j) (sub : B ⊆ P.domain)
    {R : Finset (Fin p)} (few : affordableSet R K j) :
    localInfo (fromFree P c t mp valid) (fun i x _ ↦ revealed P c R i x)
      (fun x _ ↦ visibleSites P R c x) ⌈exp j⌉₊ := by
  constructor
  · intro x hx d hit
    have hd : d ∈ freeStrings P c t x := by
      by_contra h
      simp [fromFree,h] at hit
    exact ⟨rounding jp (few_visible P c hn pp pn kp time R (sub hx) few),
      unused_avoids P c R hd⟩
  intro i x hx y hy d e _ _ same eq
  exact mutual_report P c R same (sub hx) (sub hy) eq

variable {K : ℝ} {h : ℕ}
    (kp : 1 ≤ K) (time : (T:ℝ) ≤ K*N)
    (pp : 0 < p) (pn : p ≤ N) (pt : p ≤ t) (hp : 0 < h) (hj : 640*(h:ℝ) ≤ j)
    (sub : B ⊆ P.domain) (small : log (((N/5:ℕ):ℝ)/m) ≤ 5*h)
    (hn : 5 ≤ N) (hd : D ≤ N)
    (js : (t:ℝ) * exp j ≤ 2*D) (ne : B.Nonempty) (cap : deficit N B.card ≤ t)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D))
variable {U H : Type} [Fintype U] (l : W N → Record U)

include hp hj sub small hn hd js ne cap err in
/-- A uniform rate for mixed labels on the same starts, with any mutually certified information. -/
theorem certified_rate (ok : permitsMixing P c l)
    (y : Fin 3 → W N → Directions N t → H)
    (V : W N → Directions N t → Finset (Fin N))
    (good : localInfo (fromFree P c t mp valid) y V ⌈exp j⌉₊) (ht : 0 < t) :
    let A := fromFree P c t mp valid
    let obs := disclosed (fun x _ ↦ l x) y
    t*j/2 ≤ A.sideEntropy obs ∧
    ∀ u : ℝ, conditional B (freeStrings P c t)
      (fun x d ↦ exp (-u) ≤ A.overlap obs x d) ≤ exp (u-t*j/2) := by
  intro A obs
  have one : (1:ℝ) ≤ h := by exact_mod_cast hp
  have jp : 8 ≤ j := by linarith
  have legal := mixed_sufficient P c sub A l ok
  have reserve : j/2 ≤ j-220-14*log (((N/5:ℕ):ℝ)/m) := by linarith
  have room := mul_le_mul_of_nonneg_left reserve (Nat.cast_nonneg (α:=ℝ) t)
  constructor
  · have e := conditional_entropy A _ _ _ good legal hn hd ht jp (Nat.le_ceil _) js ne cap err
    have np : 0 < N/5 := by omega
    rw [log_div (by positivity) (by positivity)] at room
    unfold obs A at *
    linarith only [room,e,free_entropy P c mp valid t ne]
  intro u
  refine (actual_tail P c mp valid _ _ _ good legal hn hd ht jp (Nat.le_ceil _)
    js ne cap err u).trans ?_
  rw [exp_le_exp]
  linarith only [room]

/-- A high posterior score after disclosing a selected subset of the visible words. -/
def predicted (R : Finset (Fin p)) (u : ℝ) (x : W N) (d : Directions N t) :=
  exp (-u) ≤ (fromFree P c t mp valid).overlap
    (disclosed (fun x _ ↦ l x) (fun i x _ ↦ revealed P c R i x)) x d

/-- Entropy for each fixed disclosure, and a simultaneous tail for a data-dependent choice. -/
def resilient (K j : ℝ) (t : ℕ) :=
  let A := fromFree P c t mp valid
  (∀ R, affordableSet R K j → t*j/2 ≤ A.sideEntropy
    (disclosed (fun x _ ↦ l x) (fun i x _ ↦ revealed P c R i x))) ∧
  ∀ u : ℝ, conditional B (freeStrings P c t) (fun x d ↦
    ∃ R, affordableSet R K j ∧ predicted P c mp valid l R u x d) ≤
      2^p * exp (u-t*j/2)

include kp time pp pn pt hp hj sub small hn hd js ne cap err in
/-- The posterior for each subset uses its own conditioning, always under the original law. -/
theorem after_disclosure (ok : permitsMixing P c l) : resilient P c mp valid l K j t := by
  have jp : 0 ≤ j := by linarith only [hj, Nat.cast_nonneg (α:=ℝ) h]
  have fixed := fun R (few : affordableSet (p:=p) R K j) ↦
    certified_rate P c mp valid hp hj sub small hn hd js ne cap err l ok _ _
      (words_local P c mp valid kp time hn pp pn jp sub few) (pp.trans_le pt)
  refine ⟨fun R few ↦ (fixed R few).1,?_⟩
  intro u
  let S := univ.filter fun R : Finset (Fin p) ↦ affordableSet R K j
  refine (conditional_union (H:=fun R ↦ predicted P c mp valid l R u) _ S ?_).trans ?_
  · rintro x hx d hd ⟨R,few,hit⟩
    exact ⟨R,mem_filter.mpr ⟨mem_univ _,few⟩,hit⟩
  refine (sum_le_sum fun R hr ↦ (fixed R (mem_filter.mp hr).2).2 u).trans ?_
  rw [sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  have sc : S.card ≤ 2^p := by simpa using card_le_univ S
  exact_mod_cast sc

end

/-! ## Consequences at a common deadline -/

section

variable (P : Partition G L T p)

/-- All assertions refer to the same coloring, starting points and conditional sampling law. -/
def spreadInformation (D h t : ℕ) (K j : ℝ) :=
  ∃ (m : ℕ) (c : ℕ → Fin 3) (B : Finset (W N)) (mp : 0 < m)
    (ok : ∀ x ∈ B, eligible P P.word c m x (x,x,x)),
    log (((N/5:ℕ):ℝ)/m) ≤ 5*h ∧ B ⊆ P.domain ∧ B.Nonempty ∧
    P.domain.card ≤ 4*B.card ∧ deficit N B.card ≤ t ∧ (t:ℝ)*exp j ≤ 2*D ∧
    conditional B (freeStrings P c t) (sparse P c (t*j/(4*p)) K j) ≤ exp (-(t:ℝ)*j/8) ∧
    resilient P c mp ok (wordTriple P c) K j t ∧
    ∀ (U : Type) [Fintype U] (l : W N → Record U), permitsMixing P c l →
      resilient P c mp ok l K j t ∧
      ∀ (H : Type) (y : Fin 3 → W N → Directions N t → H)
        (V : W N → Directions N t → Finset (Fin N)),
      let A := fromFree P c t mp ok
      let obs := disclosed (fun x _ ↦ l x) y
      localInfo A y V ⌈exp j⌉₊ → t*j/2 ≤ A.sideEntropy obs ∧
        ∀ u : ℝ, conditional B (freeStrings P c t)
          (fun x d ↦ exp (-u) ≤ A.overlap obs x d) ≤ exp (u-t*j/2)

/-- The statements about words and about arbitrary mixed labels apply to any such class. -/
theorem class_information {h : ℕ} {K : ℝ} (hn : 5 ≤ N) (hd : D ≤ N)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D))
    (data : widespread P D h t K j) :
    spreadInformation P D h t K j := by
  obtain ⟨pp,pn,pt,js,hp,hj,kp,time,m,c,B,mp,small,sub,ne,big,cap,ok,hit,prob⟩ := data
  have all := fun {U : Type} [Fintype U] (l : W N → Record U) (legal : permitsMixing P c l) ↦
    after_disclosure P c mp ok kp time pp pn pt hp hj sub small hn hd js ne cap err l legal
  refine ⟨m,c,B,mp,ok,small,sub,ne,big,cap,js,prob,all _ (words_mix P c),?_⟩
  intro U _ l legal
  refine ⟨all l legal,?_⟩
  intro H y V A obs good
  exact certified_rate P c mp ok hp hj sub small hn hd js ne cap err l legal y V good
    (pp.trans_le pt)

/-- From graph size, short errors and a common deadline to prediction after disclosure. -/
theorem graph_information [Fintype Q] (hn : 5 ≤ N) (hd : D ≤ N)
    (ne : L.Nonempty) (ok : ∀ x ∈ L, quartic N x = b ∧ G.Short T x)
    (space : (Fintype.card Q:ℝ) ≤ (2:ℝ)^S)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D))
    (hj : 10^7 * (max 1 ⌈(T:ℝ)/N⌉₊ : ℕ) ≤ j)
    (big : exp j ≤ p) (room : p * exp j ≤ budgetRatio N D S L.card) :
    let h := ⌈1024*(T:ℝ)/((N/5:ℕ):ℝ)⌉₊+1
    let K := max 1 ⌈(T:ℝ)/N⌉₊
    let t := ⌈D*exp (-j)⌉₊
    ∃ P : Partition G L T p, L.card ≤ Fintype.card Q ^ p * P.domain.card ∧
      spreadInformation P D h t K j ∧
      P.domain.card * (1-exp (-(t:ℝ)*j/8)) ≤
        12 * exp (70*h*t) * (manyWords P t K j).card := by
  intro h K t
  obtain ⟨P,size,spread,many⟩ := graph_spread hn hd ne ok space err hj big room
  exact ⟨P,size,class_information P hn hd err spread,many⟩

end

end PublicLists
end Branching.Program.SuperlinearTime
end
