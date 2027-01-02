import SampledRows
import WitnessIntersections

/-!
# Predicting part of a witness

At a center obtained by two independent shifts, a rule proposes a tuple
of words for the retained slots. A short certificate covers the omitted slots
on the row slice at the original input. We bound the probability that the
proposal works at both inputs. Applications include a change of base point
and the number of distinct tuples with a common origin.
-/

noncomputable section
namespace Branching.Program.SuperlinearTime
open Finset Real TraceBias ThreeReturns ThreeReturns.Walk Family.Canonical
open Witness Witness.Graph ClockEntropy ThreeReturns.Mixture
open scoped Classical
variable {N p t T D m : ℕ} {Q : Type} {G : Graph (Fin N) Q}
  {B L : Finset (Bits (Fin N))} {b : Bool} {S j : ℝ}

namespace TwoShifts
open Rectangles Rectangles.Slots
variable {J : Type} [Fintype J] {h : ℕ}

/-- The two disjoint column pools can be chosen arbitrarily.
The third pool enumerates the row block of the same evaluation table.
For example, one can take `⟨(table N).pools⟩`. -/
class SamplingPools (N : ℕ) where
  pools : Family.Pools (table N) (N/5)

variable [choice : SamplingPools N]

/-! ## Paying for the sample and the errors -/

omit choice in
/-- Four powers pay for the two contractions. The sample exponent
compensates for arbitrary behavior at the remaining row assignments. -/
theorem fourth_cost {a : ℝ} (hn : 5 ≤ N) (hd : D ≤ N) (ht : 0 < t)
    (hj : 4096 ≤ j) (js : (t:ℝ) * exp j ≤ 2 * D)
    (depth : 4 * (t:ℝ) * j ≤ h)
    (est : a^4 ≤ (3/4)^h + 2^(4*t) * (3 * momentBound (N/5) t)) :
    a + 2 * exp (-((D:ℝ) * log 2)) ≤ exp (-(3/16)*(t:ℝ)*j) := by
  obtain ⟨tt,sm⟩ := joint_scale hn hd ht (show 8 ≤ j by linarith) js
  have tp : (1:ℝ) ≤ t := by exact_mod_cast ht
  have tj : 4096 ≤ (t:ℝ) * j := by nlinarith
  have nm : 0 < N/5 := by omega
  -- Reserve exponents 7/8 for the fourth-power loss and 1/5 for the errors.
  have s : scaleLoss (N/5) t ≤ exp (-7/8*t*j) := by
    have v : scaleLoss (N/5) t ≤ exp (-t * (j-195) + 3) := by
      rw [exp_add]
      linarith only [sm,exp_pos (-((D:ℝ)*log 2)), exp_pos (-(t:ℝ)*(j-195)),
        mul_le_mul_of_nonneg_left (add_one_le_exp 3) (exp_pos (-(t:ℝ)*(j-195))).le]
    exact v.trans (exp_le_exp.mpr (by nlinarith))
  have e : 2 * exp (-((D:ℝ) * log 2)) ≤ exp (-1/5*t*j) := by
    refine le_trans (b:=exp (-(t:ℝ)*(j-195) + 6)) ?_ (exp_le_exp.mpr (by nlinarith))
    rw [exp_add]
    have z : 0 < scaleLoss (N/5) t := exp_pos _
    linarith only [sm,z,exp_pos (-(t:ℝ)*(j-195)),
      mul_le_mul_of_nonneg_left (add_one_le_exp 6) (exp_pos (-(t:ℝ)*(j-195))).le]
  have first : (3/4:ℝ)^h ≤ exp (-(t:ℝ)*j) := by
    refine le_trans (b:=exp (h * (-(1/4):ℝ))) ?_ (exp_le_exp.mpr (by linarith))
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (-(1/4))]) _
  have second : (2:ℝ)^(4*t) * (3 * momentBound (N/5) t) ≤ exp (-(t:ℝ)*j) := by
    have m := scaled_moment nm ht (show 0 < 1 by decide) (by decide)
    rw [one_mul,pow_one] at m
    have p : (2:ℝ)^(4*t) ≤ exp ((4*t:ℕ) * (1:ℝ)) := by
      rw [exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp 1]) _
    refine le_trans (mul_le_mul p (mul_le_mul (show (3:ℝ) ≤ exp 2 by
      linarith [add_one_le_exp 2]) (m.trans (pow_le_pow_left₀ (exp_pos _).le s _))
      (by unfold momentBound; positivity) (exp_pos _).le)
      (by unfold momentBound; positivity) (exp_pos _).le) ?_
    rw [← exp_nat_mul,← exp_add,← exp_add,exp_le_exp]
    push_cast
    nlinarith
  have aa : a ≤ exp (-1/5*t*j) := by
    by_contra! h1
    have h2 := pow_lt_pow_left₀ h1 (exp_pos _).le (show 4 ≠ 0 by decide)
    rw [← exp_nat_mul] at h2
    push_cast at h2
    have bound : exp (-(t:ℝ)*j + 1) ≤ exp (4*(-1/5*t*j)) :=
      exp_le_exp.mpr (by linarith)
    rw [exp_add] at bound
    linarith only [h2,bound,est,first,second,
      mul_le_mul_of_nonneg_left (add_one_le_exp 1) (exp_pos (-(t:ℝ)*j)).le]
  refine le_trans (b:=exp (-1/5*t*j + 1)) ?_ (exp_le_exp.mpr (by linarith))
  rw [exp_add]
  linarith only [aa,e,mul_le_mul_of_nonneg_left (add_one_le_exp 1) (exp_pos (-1/5*t*j)).le]

/-- An address string with the prescribed number of independent draws. -/
abbrev Draw (N t : ℕ) := Fin (2*t) → Fin (N/5)

/-- The arguments of the two messages are the same center and opposite strings. -/
def agreementWeight (f g : W N → Draw N t → J → ℝ) (x : W N) (a b : Draw N t) :=
  let v := slide (choice.pools.w) x a b
  pairing (g v b) (f v a)

/-- Average over the full pools, with the starting point still fixed. -/
def joint (f g : W N → Draw N t → J → ℝ) (x : W N) :=
  avg fun a ↦ avg fun b ↦ agreementWeight f g x a b

/-- The success probability need only be guarded where the two messages agree. -/
theorem tested_mean (hn : 5 ≤ N) (hd : D ≤ N) (ht : 0 < t)
    (hj : 4096 ≤ j) (js : (t:ℝ) * exp j ≤ 2*D) (depth : 4 * (t:ℝ)*j ≤ h)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D))
    (B : Finset (W N)) (C : (Fin h → Fin (N/5)) → W N → ℝ)
    (st : ∀ z i y, C z (Cube.flip (choice.pools.w 2 (z i)) y) = C z y)
    (cap : ∀ z y, 0 ≤ C z y ∧ C z y ≤ 1)
    (f g : W N → Draw N t → J → ℝ)
    (hf : ∀ v a, energy (f v a) ≤ 1) (hg : ∀ v w, energy (g v w) ≤ 1)
    (pos : ∀ x a d, 0 ≤ agreementWeight f g x a d)
    (guard : ∀ z x a d, 0 < C z x → 0 < agreementWeight f g x a d → G.Short T x) :
    (∑ x ∈ B, joint f g x * avg (fun z ↦ C z x)) / (Fintype.card (W N):ℝ) ≤
      exp (-(3/16)*(t:ℝ)*j) := by
  have : Nonempty (Fin (N/5)) := ⟨⟨0,by omega⟩⟩
  let L (x) (z) := joint f g x * C z x
  have cu (x a d) : agreementWeight f g x a d ≤ 1 := by
    exact le_of_not_gt fun gt ↦ (not_lt_of_ge (pairing_unit (hg _ d) (hf _ a)))
      (one_lt_pow₀ gt (by decide))
  have jp (x) : 0 ≤ joint f g x := av_nonneg _ _ (fun a _ ↦
    av_nonneg _ _ (fun d _ ↦ pos x a d))
  have ju (x) : joint f g x ≤ 1 := avg_bound fun a ↦ avg_bound (cu x a)
  have h1 (x z) : 0 ≤ L x z ∧ L x z ≤ 1 :=
    ⟨mul_nonneg (jp x) (cap z x).1,(mul_le_of_le_one_right (jp x) (cap z x).2).trans (ju x)⟩
  have h2 (x z) (p : 0 < L x z) (bad : ¬ quartic N x = b) :
      G.Short T x ∧ quartic N x ≠ b := by
    refine ⟨?_,bad⟩
    by_contra q
    have zp : 0 < C z x := pos_of_mul_pos_right p (jp x)
    have nn : joint f g x ≤ 0 := avg_bound fun a ↦ avg_bound fun d ↦
      le_of_not_gt (fun hx ↦ q (guard z x a d zp hx))
    exact p.not_ge (mul_nonpos_of_nonpos_of_nonneg nn (cap z x).1)
  have hi := mean_signed B L h1 (fun x ↦ quartic N x = b)
    (fun x ↦ G.Short T x ∧ quartic N x ≠ b) h2
  simp only [L,avg_factor,avg_mul] at hi
  refine hi.trans ((add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (deadline_error _ err) (by norm_num))).trans
    (fourth_cost hn hd ht hj js depth ?_))
  have tn := (joint_scale hn hd ht (show 8 ≤ j by linarith) js).1
  have t1 : ∀ z y, C z y ^ 2 ≤ 1 := fun z y ↦ pow_le_one₀ (cap z y).1 (cap z y).2
  let _ := irr N
  let _ := charTwo N
  have h3 := choice.pools.sampled_cancellation (UnitRow.periodic N) hn ht
    (show t ≤ N/5 by omega) b C st t1 f g hf hg
  rw [formula hn]
  refine le_trans (le_of_eq (congrArg (fun r : ℝ ↦ r^4) (Family.Pools.avg_ext fun x ↦ ?_))) h3
  rw [mul_assoc,mul_comm (avg _)]
  exact congrArg₂ (· * ·) (Family.Pools.avg_ext fun a ↦ Family.Pools.avg_ext fun d ↦ rfl)
    (congrArg₂ (· * ·) (by unfold Family.Pools.targetSign; split_ifs <;> rfl)
      (Family.Pools.avg_ext fun z ↦ rfl))

/-! ## Certificates on the row slice -/

/-- A certificate for a predicate on the slice in which only the row bits vary. -/
def sparse (P : W N → Prop) (x : W N) :=
  ∃ S : Finset (Fin (N/5)), 128 * S.card ≤ N/5 ∧
    complete P ((Sᶜ).image (choice.pools.w 2)) x

/-- Stronger than checking the point itself: all assignments on a fresh sample work. -/
def probe (P : W N → Prop) (z : Fin h → Fin (N/5)) (x : W N) : ℝ :=
  if complete P (univ.image (fun j ↦ choice.pools.w 2 (z j))) x then 1 else 0

/-- Repetitions in the sample have no effect on the completion test. -/
theorem probe_flip (P : W N → Prop) (z : Fin h → Fin (N/5)) (i : Fin h) (x : W N) :
    probe P z (Cube.flip (choice.pools.w 2 (z i)) x) = probe P z x := by
  let S := univ.image (fun j ↦ choice.pools.w 2 (z j))
  have ex : exterior S (Cube.flip (choice.pools.w 2 (z i)) x) = exterior S x := by
    apply (exterior_eq _ _ _).mpr
    intro v hv
    have ne : v ≠ choice.pools.w 2 (z i) :=
      fun eq ↦ hv (mem_image.mpr ⟨i,mem_univ _,eq.symm⟩)
    simp [Cube.flip,ne]
  unfold probe complete
  simp only [show univ.image (fun j ↦ choice.pools.w 2 (z j)) = S from rfl,ex]

/-- Uniform sampling from a pool with at least a 127/128 fraction of free positions. -/
theorem probe_mean (hn : 5 ≤ N) {P : W N → Prop} {x : W N} (good : sparse P x) :
    (127/128:ℝ)^h ≤ avg (fun z : Fin h → Fin (N/5) ↦ probe P z x) := by
  obtain ⟨S,sz,all⟩ := good
  let v (i : Fin (N/5)) : ℝ := if i ∉ S then 1 else 0
  have large : 127/128 ≤ avg v := by
    have np : (0:ℝ) < (N/5:ℕ) := by exact_mod_cast (show 0 < N/5 by omega)
    rw [avg_eq,Fintype.card_fin,le_div_iff₀ np]
    simp only [v,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    have n := card_filter_add_card_filter_not (s:=univ) (fun i ↦ i ∈ S)
    rw [card_univ,Fintype.card_fin] at n
    simp only [filter_mem_eq_inter,univ_inter] at n
    have aux : 127 * (N/5) ≤ 128 * (univ.filter fun i ↦ i ∉ S).card := by omega
    linarith only [show 127 * ((N/5:ℕ):ℝ) ≤
      128 * (↑(univ.filter fun i ↦ i ∉ S).card:ℝ) by exact_mod_cast aux]
  refine (pow_le_pow_left₀ (by norm_num) large h).trans ?_
  rw [← product_draws]
  refine avg_mono fun z ↦ ?_
  by_cases sub : ∀ i, z i ∉ S
  · have p : complete P (univ.image (fun j ↦ choice.pools.w 2 (z j))) x :=
      complete_mono (by
        intro u hu
        obtain ⟨i,_,rfl⟩ := mem_image.mp hu
        exact mem_image.mpr ⟨z i,mem_compl.mpr (sub i),rfl⟩) all
    simp [probe,p,v,sub]
  push Not at sub
  obtain ⟨i,hi⟩ := sub
  rw [prod_eq_zero (mem_univ i) (show v (z i) = 0 by simp [v,hi])]
  unfold probe
  split <;> norm_num

/-- The omitted predicate may depend on the graph. On the set under
consideration it can be certified by inspecting few row bits. -/
theorem sparse_bound (hn : 5 ≤ N) (hd : D ≤ N) (ht : 0 < t)
    (hj : 4096 ≤ j) (js : (t:ℝ) * exp j ≤ 2*D)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D))
    (P : W N → Prop) (B : Finset (W N)) (sp : ∀ x ∈ B, sparse P x)
    (f g : W N → Draw N t → J → ℝ)
    (hf : ∀ v a, energy (f v a) ≤ 1) (hg : ∀ v w, energy (g v w) ≤ 1)
    (pos : ∀ x a d, 0 ≤ agreementWeight f g x a d)
    (guard : ∀ x a d, P x → 0 < agreementWeight f g x a d → G.Short T x) :
    (∑ x ∈ B, joint f g x) / (Fintype.card (W N):ℝ) ≤ exp (-(t:ℝ)*j/7) := by
  let h := ⌈4*(t:ℝ)*j⌉₊
  have depth : 4 * (t:ℝ)*j ≤ h := Nat.le_ceil _
  have a := tested_mean hn hd ht hj js depth err B (probe P) (probe_flip P)
    (by intro z x; unfold probe; split <;> norm_num) f g hf hg pos
    (by
      intro z x v d hx hi
      unfold probe at hx
      split at hx
      · next p => exact guard x v d (p x rfl) hi
      exact (lt_irrefl _ hx).elim)
  have pay : exp (-(h:ℝ)/127) ≤ (127/128:ℝ)^h := by
    have z := add_one_le_exp ((1:ℝ)/127)
    have u : exp (-(1:ℝ)/127) ≤ 127/128 := by
      rw [neg_div,exp_neg,inv_eq_one_div,div_le_iff₀ (exp_pos _)]
      linarith
    rw [show -(h:ℝ)/127 = (h:ℝ)*(-1/127) by ring,exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le u _
  apply le_of_mul_le_mul_right _ (exp_pos (-(h:ℝ)/127))
  rw [div_mul_eq_mul_div,sum_mul,← exp_add]
  refine le_trans ?_ (a.trans (exp_le_exp.mpr ?_))
  · refine div_le_div_of_nonneg_right (sum_le_sum fun x hx ↦
      mul_le_mul_of_nonneg_left (pay.trans (probe_mean hn (sp x hx))) ?_) (by positivity)
    exact av_nonneg _ _ fun v _ ↦ av_nonneg _ _ fun d _ ↦ pos x v d
  have hh : (h:ℝ) < 4*t*j + 1 := Nat.ceil_lt_add_one (by
    have := show 0 ≤ j by linarith
    positivity)
  have tp : (1:ℝ) ≤ t := by exact_mod_cast ht
  nlinarith

/-! ## Assembling the pieces of a walk -/

omit choice in
/-- Local choices can replace the original walk simultaneously, including
when some capacities are zero. -/
theorem concatenate {q : Q} {l : List ℕ} {ts : List Q} {x y : W N}
    {u : ℕ → Word (Fin N)} (r : G.reads x u q l ts)
    (h : ∀ k < l.length, ∃ w, language G q l ts k w ∧ Fits y w) :
    ∃ w, G.Walk q w G.sink ∧ Fits y w ∧ w.length ≤ l.sum := by
  induction l generalizing q ts with
  | nil =>
    rw [reads] at r
    rw [r.2]
    exact ⟨[],.empty _,by simp [Fits],by simp⟩
  | cons a l ih =>
    cases ts with
    | nil => exact False.elim r
    | cons v ts =>
      rw [reads] at r
      obtain ⟨w,yes,ok⟩ := h l.length (by simp)
      simp only [language,↓reduceIte] at yes
      obtain ⟨z,wz,fz,bz⟩ := ih r.2.2 (fun k hk ↦ by
        simpa [language,hk.ne] using h k (by simp;omega))
      exact ⟨w++z,yes.1.join wz,fits_append.mpr ⟨ok,fz⟩,
        by rw [List.length_append,List.sum_cons]; exact Nat.add_le_add yes.2 bz⟩

variable (P : Partition G L T p) (R : Finset (Fin p))

/-- Required passages on a specified set of slots. -/
def passes (y : W N) := ∀ k ∈ R, passage P k y

omit choice in
/-- The two sets of slots use the very same deadline as the original paths. -/
theorem together {x : W N} (h₁ : passes P R x) (h₂ : passes P Rᶜ x) :
    G.Short T x := by
  obtain ⟨y,hy⟩ := P.nonempty
  unfold Graph.Short
  rw [← P.budget]
  refine concatenate (P.valid y hy) ?_
  intro k hk
  let i : Fin p := ⟨k,hk.trans_eq P.length⟩
  by_cases yes : i ∈ R
  · exact h₁ i yes
  exact h₂ i (mem_compl.mpr yes)

/-- A sufficient, directly observable certificate size counts only distinct row sites. -/
def testedRows (x : W N) := univ.filter fun i ↦ choice.pools.w 2 i ∈ sites P R x

/-- The certificate may be smaller than the union: here we use the union as an upper bound. -/
theorem test_rows {x : W N} (hx : x ∈ P.domain) :
    complete (passes P R) ((testedRows P R x)ᶜ.image (choice.pools.w 2)) x := by
  intro y eq k hk
  have l : (k:ℕ) < P.lengths.length := k.isLt.trans_eq P.length.symm
  have r := P.valid x hx
  refine ⟨P.word x k, in_language r k l,?_⟩
  intro a ha
  have mem : a.1 ∈ sites P R x := mem_biUnion.mpr
    ⟨k,hk,List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,ha,rfl⟩)⟩
  have out : a.1 ∉ (testedRows P R x)ᶜ.image (choice.pools.w 2) := by
    intro m
    obtain ⟨i,hi,ei⟩ := mem_image.mp m
    exact mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _,ei.symm ▸ mem⟩)
  exact ((exterior_eq _ y x).mp eq a.1 out).trans ((slot_spec r k l).1 a ha)

/-! ## Predicting words at both endpoints -/

/-- Holding one string fixed leaves one pool unchanged. The two partial
inputs exhaust the values of the center and of the final point at each site. -/
theorem split_value (v : W N) (a d : Draw N t) (i : Fin N) :
    let w := choice.pools.w
    let x := slide w v a d
    let y := move (w 0) a v
    let z := move (w 1) d v
    (y i = v i ∧ z i = x i) ∨ (y i = x i ∧ z i = v i) := by
  intro w x y z
  by_cases r : ∃ q, w 0 q = i
  · obtain ⟨q,hq⟩ := r
    have hs (u : W N) : move (w 1) d u i = u i := by
      by_contra nc
      obtain ⟨l,el⟩ := visited _ _ nc
      exact choice.pools.apart 0 1 (by decide) q (d l) (hq.trans el.symm)
    exact Or.inr ⟨(hs y).symm,hs v⟩
  have hs (u : W N) : move (w 0) a u i = u i := by
    by_contra nc
    obtain ⟨l,el⟩ := visited _ _ nc
    exact r ⟨a l,el⟩
  refine Or.inl ⟨hs v,?_⟩
  unfold z x slide
  rw [move_comm,hs]

/-- A word fits both partial inputs exactly when it fits the two opposite corners. -/
theorem fits_pair (v : W N) (a d : Draw N t) (u : Word (Fin N)) :
    Fits (move (choice.pools.w 0) a v) u ∧ Fits (move (choice.pools.w 1) d v) u ↔
      Fits v u ∧ Fits (slide (choice.pools.w) v a d) u := by
  have e (i : Fin N) (k : Bool) :
      move (choice.pools.w 0) a v i = k ∧ move (choice.pools.w 1) d v i = k ↔
        v i = k ∧ slide (choice.pools.w) v a d i = k := by
    rcases split_value v a d i with h|h
    · rw [h.1,h.2]
    rw [h.1,h.2,and_comm]
  simp only [Fits,← forall_and,e]

section
variable (P : Partition G L T p) (R : Finset (Fin p))

/-- A proposed tuple of words passes the slots retained outside R. -/
def valid (u : Fin p → Word (Fin N)) (x : W N) :=
  ∀ k ∈ Rᶜ, language G G.source P.lengths P.endpoints k (u k) ∧ Fits x (u k)

variable (w : W N → J → Fin p → Word (Fin N)) (r : W N → J → ℝ)

/-- Both observers see the same menu, but test the proposed literals on
different partial inputs. -/
def message (i : Fin 3) (v : W N) (a : Draw N t) (l : J) : ℝ :=
  if valid P R (w v l) (move (choice.pools.w i) a v) then r v l else 0

/-- Discarding entries is contractive. -/
theorem message_energy (norm : ∀ v, energy (r v) ≤ 1)
    (i : Fin 3) (v : W N) (a : Draw N t) : energy (message P R w r i v a) ≤ 1 :=
  (sum_le_sum (s:=univ) (fun l _ ↦ show message P R w r i v a l ^ 2 ≤ r v l ^ 2 from by
    unfold message
    split
    · exact le_rfl
    rw [zero_pow (by decide : 2 ≠ 0)]
    exact _root_.sq_nonneg _)).trans (norm v)

/-- For a common center, sum the weights of the proposals valid at both inputs. -/
def share (x v : W N) :=
  ∑ l, if valid P R (w v l) x ∧ valid P R (w v l) v then r v l ^ 2 else 0

/-- A shared name is exactly the event measured by the two messages. -/
theorem share_identity (x : W N) (a d : Draw N t) :
    agreementWeight (message P R w r 0) (message P R w r 1) x a d =
      share P R w r x (slide (choice.pools.w) x a d) := by
  let v := slide (choice.pools.w) x a d
  refine sum_congr rfl fun l _ ↦ ?_
  have pair (u : Fin p → Word (Fin N)) :
      valid P R u (move (choice.pools.w 1) d v) ∧ valid P R u (move (choice.pools.w 0) a v) ↔
      valid P R u x ∧ valid P R u v := by
    have eq (u : Word (Fin N)) :
        Fits (move (choice.pools.w 1) d v) u ∧ Fits (move (choice.pools.w 0) a v) u ↔
        Fits x u ∧ Fits v u := by
      rw [and_comm,fits_pair,show slide (choice.pools.w) v a d = x from slide_inv _ _ _ _,and_comm]
    unfold valid
    simp only [← forall_and]
    refine forall_congr' fun k ↦ forall_congr' fun _ ↦ ?_
    rw [and_and_and_comm,and_and_and_comm (d:=Fits v (u k)),eq]
  change message P R w r 1 v d l * message P R w r 0 v a l =
    if valid P R (w v l) x ∧ valid P R (w v l) v then r v l ^ 2 else 0
  by_cases a₀ : valid P R (w v l) (move (choice.pools.w 0) a v) <;>
    by_cases d₀ : valid P R (w v l) (move (choice.pools.w 1) d v) <;>
      simp [message,← pair,a₀,d₀,pow_two]

end

/-- A small set of row bits can certify the omitted slots. -/
def easy (P : Partition G L T p) (R : Finset (Fin p)) (x : W N) :=
  sparse (passes P R) x

/-- Failure to predict partial witnesses, for every rule at the common center.
The squared weights form any subprobability distribution on the proposed tuples. -/
theorem prediction (hn : 5 ≤ N) (hd : D ≤ N) (ht : 0 < t)
    (hj : 4096 ≤ j) (js : (t:ℝ) * exp j ≤ 2*D)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D))
    (P : Partition G L T p) (R : Finset (Fin p))
    (w : W N → J → Fin p → Word (Fin N)) (r : W N → J → ℝ)
    (norm : ∀ v, energy (r v) ≤ 1) :
    (∑ x ∈ B.filter (easy P R), avg fun a : Draw N t ↦ avg fun d ↦
      share P R w r x (slide (choice.pools.w) x a d)) / (Fintype.card (W N):ℝ) ≤
      exp (-(t:ℝ)*j/7) := by
  simp_rw [← share_identity]
  refine sparse_bound hn hd ht hj js err (passes P R) (B.filter (easy P R))
    (fun _ hx ↦ (mem_filter.mp hx).2)
    (message P R w r 0) (message P R w r 1)
    (message_energy P R w r norm 0) (message_energy P R w r norm 1) ?_ ?_
  · intro x a d
    rw [share_identity]
    exact sum_nonneg fun l _ ↦ by split <;> positivity
  intro x a d h₁ hit
  rw [share_identity] at hit
  by_contra bad
  refine hit.not_ge (sum_nonpos fun l _ ↦ ?_)
  split
  · next h => exact (bad (together P R h₁ fun k hk ↦ ⟨_,h.1 k hk⟩)).elim
  exact le_rfl

/-! ## Joint menus and their sizes -/

section
variable (P : Partition G L T p) (R : Finset (Fin p))

/-- The all-zero key in each omitted slot carries no information. -/
def names (x : W N) (k : Fin p) :=
  if k ∈ R then (fun _ : Fin N ↦ false) else key P.word k x

/-- A tuple of names specifies a proposal independently of the center. -/
def words (_ : W N) (l : Fin p → W N) (k : Fin p) := P.word (l k) k

/-- The selected words outside the omitted slots still fit the new input. -/
def live (x v : W N) := ∀ k ∈ Rᶜ, Fits v (P.word x k)

/-- The menu includes each joint tuple just once and requires one common origin. -/
def menu (v : W N) := (P.domain.filter (fun x ↦ live P R x v)).image (names P R)

omit choice in
/-- A menu can be much smaller than the product of the individual counts. -/
theorem menu_bound (v : W N) :
    (menu P R v).card ≤ ∏ k : Fin p, if k ∈ R then 1 else
      (catalogue P.domain P.word k v).card := by
  let A (k : Fin p) := if k ∈ R then ({fun _ : Fin N ↦ false} : Finset (W N))
    else catalogue P.domain P.word k v
  have sub : menu P R v ⊆ Fintype.piFinset A := by
    intro l hl
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hl
    obtain ⟨hx,q⟩ := mem_filter.mp hx
    refine Fintype.mem_piFinset.mpr fun k ↦ ?_
    by_cases e : k ∈ R
    · simp [A,names,e]
    simp only [A,names,e,↓reduceIte]
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,q k (mem_compl.mpr e)⟩,rfl⟩
  refine (card_le_card sub).trans_eq ?_
  rw [Fintype.card_piFinset]
  refine prod_congr rfl fun k _ ↦ ?_
  by_cases e : k ∈ R <;> simp [A,e]

/-- A uniform prediction among the distinct partial tuples. -/
def weight (v : W N) (l : Fin p → W N) :=
  if l ∈ menu P R v then (√((menu P R v).card:ℝ))⁻¹ else 0

omit choice in
/-- At an empty menu the predictor makes no proposal. -/
theorem menu_energy (v : W N) : energy (weight P R v) ≤ 1 := by
  unfold energy weight
  simp only [ite_pow,zero_pow (by decide : 2 ≠ 0),inv_pow,sq_sqrt (Nat.cast_nonneg _)]
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  rcases eq_or_ne (menu P R v).card 0 with h|h
  · simp [h]
  exact (mul_inv_cancel₀ (by exact_mod_cast h)).le

end

omit choice in
/-- A genuine starting tuple that fits both endpoints contributes its entire weight. -/
theorem share_lower (P : Partition G L T p) (R : Finset (Fin p)) {x v : W N}
    (hx : x ∈ P.domain) (lv : live P R x v) :
    ((menu P R v).card:ℝ)⁻¹ ≤ share P R (words P) (weight P R) x v := by
  let l := names P R x
  have same (k : Fin p) (hk : k ∈ Rᶜ) : words P v l k = P.word x k := by
    simp only [words,l,names,mem_compl.mp hk,↓reduceIte,key_word]
  have ok (y) (fit : live P R x y) : valid P R (words P v l) y := by
    intro k hk
    rw [same k hk]
    exact ⟨in_language (P.valid x hx) _ (k.isLt.trans_eq P.length.symm),fit k hk⟩
  have orig : live P R x x := fun k _ ↦
    (slot_spec (P.valid x hx) _ (k.isLt.trans_eq P.length.symm)).1
  have mem : l ∈ menu P R v := mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,lv⟩,rfl⟩
  unfold share
  refine le_trans ?_ (single_le_sum (fun i _ ↦ ?_) (mem_univ l))
  · rw [ite_eq_left ⟨ok x orig,ok v lv⟩,weight,ite_eq_left mem,inv_pow,sq_sqrt (Nat.cast_nonneg _)]
  · split <;> positivity

/-- The omitted set can depend both on the original input and on its two shifts. -/
def smallMenu (P : Partition G L T p) (R : Finset (Fin p)) (u : ℝ) (x v : W N) :=
  easy P R x ∧ live P R x v ∧ ((menu P R v).card:ℝ) ≤ exp u

/-- The mass measured under uniform original points and two full address strings. -/
def prevalence (B : Finset (W N)) (t : ℕ) (H : W N → W N → Prop) :=
  (∑ x ∈ B, avg fun a : Draw N t ↦ avg fun d ↦
    if H x (slide (choice.pools.w) x a d) then (1:ℝ) else 0) / (Fintype.card (W N):ℝ)

/-- The loss for insisting on a small menu is paid once, even for repeated words. -/
theorem fixed_menu (hn : 5 ≤ N) (hd : D ≤ N) (ht : 0 < t)
    (hj : 4096 ≤ j) (js : (t:ℝ) * exp j ≤ 2*D)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D))
    (P : Partition G L T p) (sub : B ⊆ P.domain) (R : Finset (Fin p)) (u : ℝ) :
    prevalence B t (smallMenu P R u) ≤ exp (u-(t:ℝ)*j/7) := by
  have h := prediction (B:=B) hn hd ht hj js err P R (words P) (weight P R) (menu_energy P R)
  rw [sub_eq_add_neg,← neg_div,← neg_mul,exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (exp_pos _).le)
  unfold prevalence
  rw [← mul_div_assoc,sum_filter,mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun x hx ↦ ?_) (by positivity)
  by_cases e : easy P R x
  · rw [ite_eq_left e,← avg_mul]
    refine avg_mono fun a ↦ ?_
    rw [← avg_mul]
    refine avg_mono fun d ↦ ?_
    split
    · next hit =>
      obtain ⟨_,hv,sz⟩ := hit
      have m := (one_div_le_one_div_of_le (show (0:ℝ) < (menu P R _).card by
        exact_mod_cast card_pos.mpr ⟨_,mem_image.mpr ⟨x,mem_filter.mpr ⟨sub hx,hv⟩,rfl⟩⟩) sz)
      rw [one_div,one_div] at m
      rw [mul_comm]
      exact (inv_le_iff_one_le_mul₀ (exp_pos u)).mp (m.trans (share_lower P R (sub hx) hv))
    exact mul_nonneg (exp_pos _).le (sum_nonneg fun l _ ↦ by split <;> positivity)
  have : Nonempty (Fin (N/5)) := ⟨⟨0,by omega⟩⟩
  rw [ite_eq_right e,mul_zero]
  exact avg_bound fun a ↦ avg_bound fun d ↦ by simp [smallMenu,e]

/-- Choosing the deleted slots after the shift costs only the number of subsets. -/
theorem adaptive_menu (hn : 5 ≤ N) (hd : D ≤ N) (ht : 0 < t)
    (hj : 4096 ≤ j) (js : (t:ℝ) * exp j ≤ 2*D)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D))
    (P : Partition G L T p) (sub : B ⊆ P.domain) (u : ℝ) :
    prevalence B t (fun x v ↦ ∃ R, smallMenu P R u x v) ≤
      2^p * exp (u-(t:ℝ)*j/7) := by
  have raw := sum_le_sum (s:=univ) (fun R _ ↦ fixed_menu hn hd ht hj js err P sub R u)
  rw [sum_const,card_univ,Fintype.card_finset,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_pow,Nat.cast_ofNat] at raw
  refine le_trans ?_ raw
  simp only [prevalence,← sum_div]
  rw [sum_comm (s:=univ)]
  refine div_le_div_of_nonneg_right (sum_le_sum fun x _ ↦ ?_) (by positivity)
  simp_rw [← avg_total]
  refine avg_mono fun a ↦ avg_mono fun d ↦ ?_
  split
  · next q =>
    obtain ⟨R,hR⟩ := q
    refine le_trans ?_ (single_le_sum (fun i _ ↦ ?_) (mem_univ R))
    · rw [ite_eq_left hR]
    · split <;> norm_num
  exact sum_nonneg fun _ _ ↦ by split <;> norm_num

/-! ## Only the source words need to survive -/

/-- A one-sided condition at the source: no destination word is specified. -/
def avoids (P : Partition G L T p) (R : Finset (Fin p)) (x v : W N) :=
  v ∈ P.domain ∧ live P R x v ∧ easy P R v

/-- The involution on the center permits counting the starts in either order. -/
theorem prevalence_swap (S : Finset (W N)) (t : ℕ)
    (H : W N → W N → Prop) (dest : ∀ x v, H x v → v ∈ S) :
    prevalence S t H =
      prevalence S t (fun x v ↦ v ∈ S ∧ H v x) := by
  let g (x : W N) (a d : Draw N t) :=
    if x ∈ S ∧ H x (slide (choice.pools.w) x a d) then (1:ℝ) else 0
  have tr (a d : Draw N t) :
      avg (fun x ↦ g x a d) =
      avg (fun x ↦ if x ∈ S ∧ slide (choice.pools.w) x a d ∈ S ∧
        H (slide (choice.pools.w) x a d) x then (1:ℝ) else 0) := by
    refine Eq.trans (Family.Pools.avg_ext fun _ ↦ rfl) ((slide_mean (choice.pools.w)
      a d (fun x ↦ g x a d)).trans (Family.Pools.avg_ext fun x ↦ ?_))
    unfold g
    rw [slide_inv]
    by_cases p : H (slide (choice.pools.w) x a d) x
    · simp [p,dest _ _ p]
    simp [p]
  have ind (A : W N → W N → Prop) :
      prevalence S t A = avg (fun x ↦ avg fun a : Draw N t ↦ avg fun d ↦
        if x ∈ S ∧ A x (slide (choice.pools.w) x a d) then (1:ℝ) else 0) := by
    rw [prevalence,avg_eq]
    congr 1
    rw [← univ_inter S,← filter_mem_eq_inter,sum_filter]
    refine sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x ∈ S
    · simp [hx]
    simp [hx,avg_eq]
  rw [ind,ind,← avg_two (J:=W N),← avg_two (J:=W N)]
  refine avg_congr fun a ↦ avg_congr fun d ↦ (tr a d).trans ?_
  refine avg_congr fun x ↦ ?_
  split_ifs <;> rfl

/-- A short row certificate at the destination suffices. The retained
slots need only be untouched at the start, even for arbitrary ordered words. -/
theorem one_sided (hn : 5 ≤ N) (hd : D ≤ N) (ht : 0 < t)
    (hj : 4096 ≤ j) (js : (t:ℝ) * exp j ≤ 2*D)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D))
    (P : Partition G L T p) (R : Finset (Fin p)) :
    prevalence P.domain t (avoids P R) ≤ exp (-(t:ℝ)*j/7) := by
  let w (v : W N) (_ : Unit) (k : Fin p) := P.word v k
  let r (_ : W N) (_ : Unit) : ℝ := 1
  have est := prediction (B:=P.domain) hn hd ht hj js err P R w r (by simp [r,energy])
  rw [prevalence_swap _ _ _ (fun _ _ h ↦ h.1),prevalence]
  refine le_trans ?_ est
  rw [sum_filter]
  refine div_le_div_of_nonneg_right (sum_le_sum fun x hx ↦ ?_) (by positivity)
  by_cases e : easy P R x
  · rw [ite_eq_left e]
    refine avg_mono fun a ↦ avg_mono fun d ↦ ?_
    split
    · next h =>
      let v := slide (choice.pools.w) x a d
      have good : valid P R (w v ()) x ∧ valid P R (w v ()) v := by
        have read := P.valid _ h.1
        constructor <;> intro k hk
        · exact ⟨in_language read k (k.isLt.trans_eq P.length.symm),h.2.2.1 k hk⟩
        exact ⟨in_language read k (k.isLt.trans_eq P.length.symm),
          (slot_spec read k (k.isLt.trans_eq P.length.symm)).1⟩
      unfold share
      rw [Fintype.sum_unique,ite_eq_left good]
      simp [r]
    exact sum_nonneg fun _ _ ↦ by split <;> positivity
  have : Nonempty (Fin (N/5)) := ⟨⟨0, by omega⟩⟩
  rw [ite_eq_right e]
  exact avg_bound fun a ↦ avg_bound fun d ↦ by simp [avoids,e]

end TwoShifts
end Branching.Program.SuperlinearTime
end
