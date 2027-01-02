import RandomWitnesses

/-!
# Predicting pairs of witness records

The three observers see different perturbed inputs. Each chooses a score
for the other two colors. Joint success with small lists is rare, even
when the central witness is chosen at random.
-/

noncomputable section
namespace Branching.Program.SuperlinearTime
open Finset Real TraceBias ThreeReturns ThreeReturns.Walk Family.Canonical
open Witness Witness.Graph ClockEntropy ThreeReturns.Mixture
open scoped Classical
variable {N p t T D m : ℕ} {Q : Type} {G : Graph (Fin N) Q}
  {B L : Finset (Bits (Fin N))} {b : Bool} {S j : ℝ}
  {U : Type} [Fintype U]
  {P : Partition G L T p} {w : U → ℕ → Word (Fin N)} {c : ℕ → Fin 3}

/-- At each observation a predictor assigns nonnegative scores of total
squared mass at most one to the visible pairs. -/
structure Forecast (N : ℕ) (U : Type) [Fintype U] where
  score : Fin 3 → W N → U × U → ℝ
  nonneg : ∀ i y u, 0 ≤ score i y u
  unit : ∀ i y, energy (score i y) ≤ 1

namespace Forecast
variable (F : Forecast N U)

/-- The three scores of a record on one draw. -/
def product (x : W N) (r : Record U) (d : Directions N t) :=
  ∏ i, F.score i (observations x d i) (side r i)

variable (P w c)

/-- Only pairs that can occur at the observation contribute to the contraction. -/
def allowed (i : Fin 3) (y : W N) (u : U × U) :=
  if G.authentic G.source P.lengths P.endpoints w c i y u then F.score i y u else 0

/-- Removing invalid pairs preserves nonnegativity. -/
theorem allowed_nonneg (i : Fin 3) (y : W N) (u : U × U) :
    0 ≤ F.allowed P w c i y u := by
  unfold allowed
  split
  · exact F.nonneg ..
  · exact le_rfl

/-- Suppressing impossible records cannot increase the squared mass. -/
theorem allowed_unit (i : Fin 3) (y : W N) : energy (F.allowed P w c i y) ≤ 1 := by
  refine le_trans ?_ (F.unit i y)
  unfold energy
  refine sum_le_sum fun u _ ↦ ?_
  unfold allowed
  split
  · exact le_rfl
  · rw [zero_pow (by decide : 2 ≠ 0)]
    exact _root_.sq_nonneg _

/-- This sum is taken over all triples, including those of probability zero. -/
def mass (x : W N) (d : Directions N t) :=
  ∑ r : Record U, ∏ i, F.allowed P w c i (observations x d i) (side r i)

/-- At a fixed center the score sum is the contraction of three matrices. -/
theorem as_network (x : W N) (d : Directions N t) :
    F.mass P w c x d = network (F.allowed P w c 0 (observations x d 0))
      (F.allowed P w c 1 (observations x d 1)) (F.allowed P w c 2 (observations x d 2)) := by
  simp only [mass,network_sum,Fin.prod_univ_three]

/-- No center and no choice of directions contribute more than one. -/
theorem mass_unit (x : W N) (d : Directions N t) :
    0 ≤ F.mass P w c x d ∧ F.mass P w c x d ≤ 1 := by
  constructor
  · exact sum_nonneg fun r _ ↦ prod_nonneg fun i _ ↦ F.allowed_nonneg ..
  rw [F.as_network]
  exact network_le (F.allowed_unit ..) (F.allowed_unit ..) (F.allowed_unit ..)

/-- Each possible claim by the predictors certifies a timely walk on the center. -/
theorem timely (x : W N) (d : Directions N t) (pay : 0 < F.mass P w c x d) :
    G.Short T x := by
  obtain ⟨r,hr⟩ : ∃ r : Record U,
      0 < ∏ i, F.allowed P w c i (observations x d i) (side r i) := by
    by_contra! no
    exact (not_le.mpr pay) (sum_nonpos fun i _ ↦ no i)
  rw [← P.budget]
  refine record_walk (G:=G) (ts:=P.endpoints) (r:=r) (w:=w) (c:=c)
    (separated_observations x d) ?_
  intro i
  by_contra bad
  exact hr.ne' (prod_eq_zero (mem_univ i) (ite_eq_right bad))

/-- The signed contraction with arbitrary forecasts satisfies the same cancellation bound. -/
theorem signed_mass (hn : 5 ≤ N) (ht : 0 < t) (tn : 4*t ≤ N/5) (v : Bool) :
    (avg fun x ↦ avg fun d : Directions N t ↦ F.mass P w c x d *
      (if quartic N x = v then 1 else -1)) ≤ 2 * scaleLoss (N/5) t := by
  simp_rw [avg_pair,F.as_network]
  exact weighted_lengths hn ht tn v (F.allowed P w c 0) (F.allowed P w c 1)
    (F.allowed P w c 2) (F.allowed_unit P w c 0) (F.allowed_unit P w c 1)
    (F.allowed_unit P w c 2)

/-- Mean total score per input and per direction triple. -/
theorem small_mass (hn : 5 ≤ N) (hd : D ≤ N) (ht : 0 < t) (hj : 8 ≤ j)
    (js : (t:ℝ) * exp j ≤ 2*D) (ne : B.Nonempty) (cap : deficit N B.card ≤ t)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D)) :
    (∑ x ∈ B, avg (F.mass (t:=t) P w c x)) ≤ B.card * exp (-(t:ℝ) * (j-201)) := by
  have : Nonempty (Fin (N/5)) := ⟨⟨0,by omega⟩⟩
  obtain ⟨tn,bd⟩ := joint_scale hn hd ht hj js
  have raw := mean_signed B (F.mass (t:=t) P w c) (F.mass_unit P w c)
    (fun x ↦ quartic N x = b) (fun x ↦ G.Short T x ∧ quartic N x ≠ b)
    (fun x d pos bad ↦ ⟨F.timely P w c x d pos,bad⟩)
  have est : (∑ x ∈ B, avg (F.mass (t:=t) P w c x)) / (Fintype.card (W N):ℝ) ≤
      2 * scaleLoss (N/5) t + 2 * exp (-((D:ℝ)*log 2)) := by
    refine raw.trans (add_le_add ?_ ?_)
    · convert! F.signed_mass P w c hn ht tn b using 1
      congr!
    · exact mul_le_mul_of_nonneg_left (deadline_error _ err) (by norm_num)
  have pos : (0:ℝ) < B.card := by exact_mod_cast ne.card_pos
  apply (div_le_div_iff_of_pos_right (show 0 < (Fintype.card (W N):ℝ) by positivity)).mp
  have upper : 2 * scaleLoss (N/5) t + 2 * exp (-((D:ℝ)*log 2)) ≤
      exp (log 6 + -(t:ℝ)*(j-195)) := by
    rw [exp_add,exp_log (by norm_num)]
    unfold scaleLoss at *
    linarith only [bd,exp_pos (-(t:ℝ)*(log (((N/5:ℕ):ℝ)/t) - 190))]
  refine (est.trans upper).trans ?_
  rw [← div_mul_eq_mul_div, ← exp_log (div_pos pos (by positivity)),← exp_add,exp_le_exp,
    log_div pos.ne' (by positivity)]
  have d := mul_le_mul_of_nonneg_right cap (show (0:ℝ) ≤ log 2 by linarith [half_log_two])
  rw [deficit_nat] at d
  have l := mul_le_mul_of_nonneg_left
    (show log 2 ≤ 1 by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
    (Nat.cast_nonneg (α:=ℝ) t)
  linarith only [d,l,show (1:ℝ) ≤ t by exact_mod_cast ht,
    log_le_sub_one_of_pos (by norm_num : (0:ℝ)<6)]

variable (E : Trial B (Record U × Directions N t))

/-- The sum can be restricted to the claim of interest without assuming that
a pair chosen by one observer occurs together with the other two claims. -/
theorem event_mass (ok : G.lawful P.lengths P.endpoints w c E observations)
    (event : W N → Record U × Directions N t → Prop) (a : ℝ)
    (bound : ∀ x ∈ B, ∀ s, 0 < E.q x s → event x s →
      E.q x s * a ≤ F.product x s.1 s.2) :
    E.weight event * a ≤ (∑ x ∈ B, avg (F.mass (t:=t) P w c x)) *
      Fintype.card (Directions N t) := by
  have point (x : W N) (hx : x ∈ B) (r : Record U) (d : Directions N t) :
      (if event x (r,d) then E.q x (r,d) else 0) * a ≤
      ∏ i, F.allowed P w c i (observations x d i) (side r i) := by
    have nn := prod_nonneg (s:=univ) fun i _ ↦
      F.allowed_nonneg P w c i (observations x d i) (side r i)
    by_cases win : event x (r,d)
    · rw [ite_eq_left win]
      rcases (E.nonneg x hx (r,d)).eq_or_lt with z|z
      · rwa [← z,zero_mul]
      have law := ok x hx (r,d) z
      apply le_trans (bound x hx _ z win)
      unfold product
      refine le_of_eq (prod_congr rfl fun i _ ↦ ?_)
      exact (ite_eq_left (show G.authentic G.source P.lengths P.endpoints w c i
        (observations x d i) (side r i) from ⟨r,x,rfl,law.1,law.2 i⟩)).symm
    rwa [ite_eq_right win,zero_mul]
  unfold Trial.weight
  rw [sum_mul,sum_mul]
  refine sum_le_sum fun x hx ↦ ?_
  rw [Fintype.sum_prod_type,sum_comm,avg_eq,div_mul_cancel₀]
  · rw [sum_mul]
    refine sum_le_sum fun d _ ↦ ?_
    rw [sum_mul]
    exact sum_le_sum fun r _ ↦ point x hx r d
  · have ne : Nonempty (Directions N t) := by
      by_contra empty
      have : IsEmpty (Record U × Directions N t) := by
        exact ⟨fun s ↦ empty ⟨s.2⟩⟩
      simpa using E.norm x hx
    positivity

variable {P w c}

/-- Any event on which all three scores jointly dominate the local sampling
density has small probability. The strings can depend on each other and on the record. -/
theorem rarity (hn : 5 ≤ N) (hd : D ≤ N) (ht : 0 < t) (hj : 8 ≤ j)
    (js : (t:ℝ) * exp j ≤ 2*D) (ne : B.Nonempty) (cap : deficit N B.card ≤ t)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D))
    (E : Trial B (Record U × Directions N t))
    (ok : G.lawful P.lengths P.endpoints w c E observations)
    (event : W N → Record U × Directions N t → Prop) (u : ℝ)
    (bound : ∀ x ∈ B, ∀ s, 0 < E.q x s → event x s →
      E.q x s * (Fintype.card (Directions N t) : ℝ) ≤ exp u * F.product x s.1 s.2) :
    E.weight event / B.card ≤ exp (u - t * (j-201)) := by
  have : Nonempty (Fin (N/5)) := ⟨⟨0,by omega⟩⟩
  have hp : (0:ℝ) < Fintype.card (Directions N t) := by positivity
  have hB : (0:ℝ) < B.card := by exact_mod_cast ne.card_pos
  have v := F.event_mass P w c E ok event (Fintype.card (Directions N t) / exp u)
    fun x hx s pos win ↦ by
      rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm _ (exp u)]
      exact bound x hx s pos win
  have upper := v.trans (mul_le_mul_of_nonneg_right
    (F.small_mass P w c hn hd ht hj js ne cap err) hp.le)
  rw [mul_div_left_comm,mul_comm (Fintype.card (Directions N t) : ℝ),
    mul_le_mul_iff_left₀ hp,div_le_iff₀ (exp_pos _)] at upper
  rw [div_le_iff₀ hB,sub_eq_add_neg,exp_add,← neg_mul]
  exact upper.trans_eq (by ring)

/-- The number of ordered strings depends only on the common pool size. -/
theorem card_directions (N t : ℕ) : Fintype.card (Directions N t) = (N/5)^(14*t) := by
  simp only [Directions,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,← pow_add]
  ring_nf

/-- With directions chosen uniformly in the unused sets, the record density
suffices. The cost of choosing the directions depends only on the number of free sites. -/
theorem likelihood (hn : 5 ≤ N) (hd : D ≤ N) (ht : 0 < t) (hj : 8 ≤ j)
    (js : (t:ℝ) * exp j ≤ 2*D) (ne : B.Nonempty) (cap : deficit N B.card ≤ t)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D))
    (R : Trial B (Record U)) (mp : 0 < m)
    (valid : ∀ x ∈ B, ∀ r, 0 < R.q x r → eligible P w c m x r)
    (event : W N → Record U × Directions N t → Prop) (u : ℝ)
    (bound : ∀ x ∈ B, ∀ s, 0 < (followRecord t R mp valid).q x s → event x s →
      R.q x s.1 ≤ exp u * F.product x s.1 s.2) :
    (followRecord t R mp valid).weight event / B.card ≤
      exp (u - t * (j-201-14*log (((N/5:ℕ):ℝ)/m))) := by
  let v := u + ((14*t:ℕ):ℝ) * log (((N/5:ℕ):ℝ)/m)
  have e : u - t * (j-201-14*log (((N/5:ℕ):ℝ)/m)) = v - t * (j-201) := by
    unfold v
    push_cast
    ring
  rw [e]
  apply F.rarity hn hd ht hj js ne cap err _ (lawful_record R mp valid)
  rintro x hx ⟨r,d⟩ hit win
  obtain ⟨pos,inside⟩ := R.follow_used (sequences w c p t) (pow_pos mp (14*t))
    (fun y hy s p ↦ sequences_card (valid y hy s p)) hx hit
  have size : (m:ℝ)^(14*t) ≤ (sequences w c p t x r).card := by
    exact_mod_cast (sequences_card (t:=t) (valid x hx r pos))
  have np : 0 < N/5 := by omega
  have bd : R.q x r ≤ exp u * F.product x r d := bound x hx (r,d) hit win
  rw [card_directions,Nat.cast_pow]
  simp only [followRecord,Trial.follow,ite_eq_left inside]
  have denomin := (div_le_div_of_nonneg_left pos.le (by positivity) size).trans
    (div_le_div_of_nonneg_right bd (by positivity))
  refine (mul_le_mul_of_nonneg_right denomin (by positivity)).trans_eq ?_
  unfold v
  rw [exp_add,exp_nat_mul,exp_log (by positivity),div_pow]
  ring

end Forecast

end Branching.Program.SuperlinearTime
end

noncomputable section
namespace Branching.Program.SuperlinearTime
open Finset Real TraceBias ThreeReturns ThreeReturns.Walk Family.Canonical
open Witness Witness.Graph ClockEntropy ThreeReturns.Mixture
open scoped Classical
variable {N p t T D m : ℕ} {Q : Type} {G : Graph (Fin N) Q}
  {B L : Finset (Bits (Fin N))} {b : Bool} {S j : ℝ}
  {U : Type} [Fintype U]
  {P : Partition G L T p} {w : U → ℕ → Word (Fin N)} {c : ℕ → Fin 3}

namespace Forecast
variable (F : Forecast N U)

variable (V : Fin 3 → W N → Finset (U × U))

/-- A nonempty list gives all its members the same score. -/
def ofLists (V : Fin 3 → W N → Finset (U × U)) : Forecast N U where
  score i y u := if u ∈ V i y then (√((V i y).card:ℝ))⁻¹ else 0
  nonneg _ _ _ := by split <;> positivity
  unit i y := by
    unfold energy
    simp only [ite_pow,zero_pow (by decide : 2 ≠ 0),inv_pow,sq_sqrt (Nat.cast_nonneg _)]
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
    rcases eq_or_ne (V i y).card 0 with h|h
    · simp [h]
    exact (mul_inv_cancel₀ (by exact_mod_cast h)).le

/-- Success is charged only if the three correct lists have small product
relative to the reciprocal square of the record probability. -/
def listed (R : Trial B (Record U)) (u : ℝ) (x : W N)
    (s : Record U × Directions N t) : Prop :=
  (∀ i, side s.1 i ∈ V i (observations x s.2 i)) ∧
  (R.q x s.1)^2 * (∏ i, ((V i (observations x s.2 i)).card:ℝ)) ≤ exp (2*u)

/-- The product of the three list scores pays for the record on each success. -/
theorem listed_score {R : Trial B (Record U)} {u : ℝ} {x : W N}
    {s : Record U × Directions N t} (win : listed V R u x s) :
    R.q x s.1 ≤ exp u * (ofLists V).product x s.1 s.2 := by
  let z (i : Fin 3) := ((V i (observations x s.2 i)).card:ℝ)
  have pos (i : Fin 3) : 0 < z i := by
    unfold z
    exact_mod_cast (card_pos.mpr ⟨_,win.1 i⟩)
  have h : 0 < ∏ i, √(z i) := prod_pos fun i _ ↦ sqrt_pos.mpr (pos i)
  have val : (ofLists V).product x s.1 s.2 = (∏ i, √(z i))⁻¹ := by
    rw [← prod_inv_distrib]
    exact prod_congr rfl fun i _ ↦ ite_eq_left (win.1 i)
  rw [val,← div_eq_mul_inv,le_div_iff₀ h]
  apply le_of_sq_le_sq _ (exp_pos u).le
  rw [mul_pow,← prod_pow,← exp_nat_mul,show ((2:ℕ):ℝ) = 2 by norm_num]
  simp_rw [sq_sqrt (pos _).le]
  exact win.2

/-- No three lists can predict the visible pairs cheaply, even when a new
record is drawn for each start. -/
theorem list_bound (hn : 5 ≤ N) (hd : D ≤ N) (ht : 0 < t) (hj : 8 ≤ j)
    (js : (t:ℝ) * exp j ≤ 2*D) (ne : B.Nonempty) (cap : deficit N B.card ≤ t)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D))
    (R : Trial B (Record U)) (mp : 0 < m)
    (valid : ∀ x ∈ B, ∀ r, 0 < R.q x r → eligible P w c m x r) (u : ℝ) :
    (followRecord t R mp valid).weight (listed V R u) / B.card ≤
      exp (u - t * (j-201-14*log (((N/5:ℕ):ℝ)/m))) := by
  exact (ofLists V).likelihood hn hd ht hj js ne cap err R mp valid _ u
    fun _ _ _ _ hit ↦ listed_score V hit

end Forecast

end Branching.Program.SuperlinearTime
end

noncomputable section
namespace Branching.Program.SuperlinearTime
open Finset Real TraceBias ThreeReturns ThreeReturns.Walk Family.Canonical
open Witness Witness.Graph ClockEntropy ThreeReturns.Mixture
open scoped Classical
variable {N p t T D m : ℕ} {Q : Type} {G : Graph (Fin N) Q}
  {B L : Finset (Bits (Fin N))} {b : Bool} {S j : ℝ}
  {U : Type} [Fintype U]
  {P : Partition G L T p} {w : U → ℕ → Word (Fin N)} {c : ℕ → Fin 3}

variable {d : ℕ}

/-- The entropy estimate, the likelihood estimate and the simultaneous
list estimate all hold on the very same set of starts. -/
def predictionCosts (P : Partition G L T p) (m t : ℕ) (j : ℝ) : Prop :=
  ∃ (c : ℕ → Fin 3) (B : Finset (W N)), B ⊆ P.domain ∧ B.Nonempty ∧
    P.domain.card ≤ 4*B.card ∧ (∀ x ∈ B, eligible P P.word c m x (x,x,x)) ∧
    ∀ (U : Type) [Fintype U] (w : U → ℕ → Word (Fin N)) (R : Trial B (Record U)) (mp : 0 < m)
      (valid : ∀ x ∈ B, ∀ r, 0 < R.q x r → eligible P w c m x r),
      t * (j-201-14*log (((N/5:ℕ):ℝ)/m)) + R.choiceEntropy ≤
        (followRecord t R mp valid).sideEntropy (views observations) ∧
      (∀ (F : Forecast N U) (u : ℝ),
        (followRecord t R mp valid).weight (fun x s ↦
            R.q x s.1 ≤ exp u * F.product x s.1 s.2) / B.card ≤
          exp (u - t * (j-201-14*log (((N/5:ℕ):ℝ)/m)))) ∧
      (∀ (V : Fin 3 → W N → Finset (U × U)) (u : ℝ),
        (followRecord t R mp valid).weight (Forecast.listed V R u) / B.card ≤
          exp (u - t * (j-201-14*log (((N/5:ℕ):ℝ)/m))))

/-- At the chosen deadline all observers and all list sizes obey a common bound. -/
theorem forecast_bounds [Fintype Q] {j : ℝ} (hn : 5 ≤ N) (hd : D ≤ N)
    (ne : L.Nonempty) (ok : ∀ x ∈ L, quartic N x = b ∧ G.Short T x)
    (space : (Fintype.card Q:ℝ) ≤ (2:ℝ)^S)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D))
    (dp : 0 < d) (time : 128 * (T:ℝ) ≤ d * ((N/5:ℕ):ℝ))
    (big : exp (16*d) ≤ (p:ℝ)) (hj : 8 ≤ j) (room : p * exp j ≤ budgetRatio N D S L.card)
    (P : Partition G L T p) (size : L.card ≤ Fintype.card Q ^ p * P.domain.card) :
    ∃ m : ℕ, 0 < m ∧ log (((N/5:ℕ):ℝ)/m) ≤ 5*d ∧
       predictionCosts P m ⌈p * (S + deficit N L.card + 2)⌉₊ j := by
  obtain ⟨m,mp,small,c,B,sub,nb,bigB,okB,ht,js,cap⟩ :=
    record_selection hn hd ne ok space err dp time big hj room P size
  refine ⟨m,mp,small,c,B,sub,nb,bigB,okB,?_⟩
  intro U _ w R pos valid
  exact ⟨excess_cost R pos valid hn hd ht hj js nb cap err,
    fun F u ↦ F.likelihood hn hd ht hj js nb cap err R pos valid _ u fun _ _ _ _ h ↦ h,
    fun V u ↦ Forecast.list_bound V hn hd ht hj js nb cap err R pos valid u⟩

/-- The original graph hypotheses supply the class and both tail bounds. -/
theorem graph_forecasts [Fintype Q] {j : ℝ} (hn : 5 ≤ N) (hd : D ≤ N)
    (ne : L.Nonempty) (ok : ∀ x ∈ L, quartic N x = b ∧ G.Short T x)
    (space : (Fintype.card Q:ℝ) ≤ (2:ℝ)^S)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D))
    (dp : 0 < d) (time : 128 * (T:ℝ) ≤ d * ((N/5:ℕ):ℝ))
    (big : exp (16*d) ≤ (p:ℝ)) (hj : 8 ≤ j) (room : p * exp j ≤ budgetRatio N D S L.card) :
    ∃ P : Partition G L T p, L.card ≤ Fintype.card Q ^ p * P.domain.card ∧
    ∃ m : ℕ, 0 < m ∧ log (((N/5:ℕ):ℝ)/m) ≤ 5*d ∧
       predictionCosts P m ⌈p * (S + deficit N L.card + 2)⌉₊ j := by
  have pp : 0 < p := by exact_mod_cast ((exp_pos _).trans_le big)
  obtain ⟨P,size⟩ := partition_size ne (fun x hx ↦ (ok x hx).2) pp
  exact ⟨P,size,forecast_bounds hn hd ne ok space err dp time big hj room P size⟩

end Branching.Program.SuperlinearTime
end
