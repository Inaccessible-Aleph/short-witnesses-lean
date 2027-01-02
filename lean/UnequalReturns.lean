import TensorContraction

/-!
# Eliminating three walks of different lengths

Charging each coincidence before the next squaring puts the losses for
half-lengths t, 2t and 4t on a common scale. This lets us choose the
direction before the midpoint law.
-/

noncomputable section
namespace Branching.Program.Family.Canonical
open TraceBias Finset ThreeReturns ThreeReturns.Walk Witness.Graph Real
open scoped Classical
attribute [local instance] Canonical.irr Canonical.charTwo
variable {N n t s u : ℕ}

open ThreeReturns.Mixture

/-- Scalar specialization, used by the sign test for fixed labels. -/
theorem three_lengths (hn : 5 ≤ N) (ht : 0 < t) (tn : 4*t ≤ N/5) (v : Bool)
    (F G H : Bits (Fin N) → ℝ)
    (hf : ∀ x, F x ^ 2 ≤ 1) (hg : ∀ x, G x ^ 2 ≤ 1) (hh : ∀ x, H x ^ 2 ≤ 1) :
    let w := threePools N
    (avg fun x ↦ avg fun a : Fin (2*t) → Fin (N/5) ↦
      avg fun b : Fin (2*(2*t)) → Fin (N/5) ↦
      avg fun c : Fin (2*(4*t)) → Fin (N/5) ↦
      F (move (w 0) a x) * G (move (w 1) b x) * H (move (w 2) c x) *
        (if quartic N x = v then 1 else -1)) ≤ 2 * scaleLoss (N/5) t := by
  have h := weighted_lengths (L:=Unit) hn ht tn v (fun x _ ↦ F x) (fun x _ ↦ G x)
    (fun x _ ↦ H x) (fun x ↦ by simpa [energy] using hf x)
    (fun x ↦ by simpa [energy] using hg x) (fun x ↦ by simpa [energy] using hh x)
  simpa [network,pairing,join,mul_assoc] using h

end Branching.Program.Family.Canonical
end

noncomputable section
namespace Branching.Program.Family.Canonical
open TraceBias Finset ThreeReturns ThreeReturns.Walk Witness.Graph Real
open scoped Classical
attribute [local instance] Canonical.irr Canonical.charTwo
variable {N n t s u : ℕ}

/-- Three tagged walks of unequal lengths obey the signed moment estimate. -/
theorem tagged_lengths {L : Type} [Fintype L] (hn : 5 ≤ N) (ht : 0 < t) (tn : 4*t ≤ N/5) (v : Bool)
    (s : Finset (Bits (Fin N))) (l : Fin 3 → Bits (Fin N) → L) :
    let w := threePools N
    (avg fun x ↦ avg fun a : Fin (2*t) → Fin (N/5) ↦
      avg fun b : Fin (2*(2*t)) → Fin (N/5) ↦
      avg fun c : Fin (2*(4*t)) → Fin (N/5) ↦
      (if matched s l (move (w 0) a x) (move (w 1) b x) (move (w 2) c x)
        then (1:ℝ) else 0) * (if quartic N x = v then 1 else -1)) ≤ 2 * scaleLoss (N/5) t := by
  intro w
  have : Nonempty (Fin (N/5)) := ⟨⟨0,by omega⟩⟩
  simp_rw [←test_product,← avg_factor]
  simp_rw [avg_out (L:=Tables L)]
  rw [avg_swap]
  exact avg_bound fun h ↦ three_lengths hn ht tn v
    (factor s l 0 h) (factor s l 1 h) (factor s l 2 h)
    (fun _ ↦ factor_bound ..) (fun _ ↦ factor_bound ..) (fun _ ↦ factor_bound ..)

end Branching.Program.Family.Canonical
end

noncomputable section
namespace Branching.Program.Witness.Graph
open Finset TraceBias ThreeReturns ThreeReturns.Walk ClockEntropy Real
open scoped Classical
variable {X I Q : Type} [Fintype X] [Fintype I] {G : Graph X Q}
  {p t T : ℕ} {s B : Finset (Bits X)} {v : Bits X → ℕ → Word X} {c : ℕ → Fin 3}
  {target : Bits X → Prop} {w : Fin 3 → I ↪ X}

variable {A : Finset (Bits X)}

/-- The three half-lengths have ratio one to two to four. -/
def halfLength (t : ℕ) : Fin 3 → ℕ := ![t,2*t,4*t]

omit [Fintype X] [Fintype I] in
/-- The three half-lengths sum to seven times the shortest one. -/
theorem length_sum (t : ℕ) : ∑ i, halfLength t i = 7*t := by
  rw [Fin.sum_univ_three]
  change t+2*t+4*t = _
  omega

/-- This is the probability of a return to the prescribed subset with the same visible tag. -/
def chance (s B : Finset (Bits X)) (v : Bits X → ℕ → Word X)
    (c : ℕ → Fin 3) (p : ℕ) (w : Fin 3 → I ↪ X) (t : ℕ) (x : Bits X) (i : Fin 3) :=
  visits (bitStep (w i)) B (visible s v c p i) (2*t) x /
    (Fintype.card (Fin (2*t) → I):ℝ)

omit [Fintype X] in
/-- A return to the subset also succeeds in the full class. -/
theorem chance_le (sub : B ⊆ s) (x : Bits X) (i : Fin 3) :
    chance s B v c p w t x i ≤ avg fun a ↦
      if a ∈ success s v c p (change (t:=t) w) x i then (1:ℝ) else 0 := by
  unfold chance
  rw [avg_eq,sum_boole]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  simpa using visits_bound sub v c w p t i x

omit [Fintype X] in
/-- The return probability is nonnegative. -/
theorem chance_nn (x : Bits X) (i : Fin 3) :
    0 ≤ chance s B v c p w t x i :=
  div_nonneg (sum_nonneg fun _ _ ↦ by unfold tag; split <;> norm_num) (by positivity)

end Branching.Program.Witness.Graph
end

noncomputable section
namespace Branching.Program.Witness.Graph
open Finset TraceBias ThreeReturns ThreeReturns.Walk ClockEntropy Real
open scoped Classical
variable {X I Q : Type} [Fintype X] [Fintype I] {G : Graph X Q}
  {p t T : ℕ} {s B : Finset (Bits X)} {v : Bits X → ℕ → Word X} {c : ℕ → Fin 3}
  {target : Bits X → Prop} {w : Fin 3 → I ↪ X}

variable {A : Finset (Bits X)}

omit [Fintype X] in
/-- A successful neighbor keeps every word of the visible colors. -/
theorem success_agreement {a : Fin (2*t) → I} {x : Bits X} {i : Fin 3}
    (h : a ∈ success s v c p (change w) x i) :
    move (w i) a x ∈ s ∧ ∀ j < p, i ≠ c j → v (move (w i) a x) j = v x j :=
  (mem_filter.mp h).2

variable {q : Fin 3 → ℕ}

omit [Fintype I] in
/-- Matching records from the three neighbors produce a timely walk at the center. -/
theorem meeting_with_lengths [Nonempty I] (h₀ : q 0 ≤ q 2) (h₁ : q 1 ≤ q 2)
    (ok : G.compatible s T p v c (change (t:=q 2) w))
    (x : Bits X) (a : Fin (2*q 0) → I) (b : Fin (2*q 1) → I) (d : Fin (2*q 2) → I)
    (h : matched s (bundle v c p) (move (w 0) a x) (move (w 1) b x) (move (w 2) d x)) :
    G.Short T x := by
  obtain ⟨a',ha,_⟩ := pad_move (t:=q 2) (w 0) a h₀
  obtain ⟨b',hb,_⟩ := pad_move (t:=q 2) (w 1) b h₁
  apply ok x ![a',b',d]
  rw [splice_match]
  change matched s _ (move (w 0) a' x) (move (w 1) b' x) (move (w 2) d x)
  rw [ha,hb]
  exact h

/-- Three individual successes suffice for a meeting of the corresponding bundles. -/
theorem meeting_average (sub : B ⊆ s) (x : Bits X) :
    (∏ i, chance s B v c p w (q i) x i) ≤
    avg fun a : Fin (2*q 0) → I ↦ avg fun b : Fin (2*q 1) → I ↦
    avg fun d : Fin (2*q 2) → I ↦ (if matched s (bundle v c p) (move (w 0) a x)
      (move (w 1) b x) (move (w 2) d x) then (1:ℝ) else 0) := by
  refine (prod_le_prod₀ (s:=univ) (f:=fun i ↦ chance s B v c p w (q i) x i)
    (fun _ _ ↦ chance_nn ..) (fun i _ ↦ chance_le sub x i)).trans ?_
  rw [Fin.prod_univ_three]
  let f := fun i : Fin 3 ↦ fun a ↦
    if a ∈ success s v c p (change (t:=q i) w) x i then (1:ℝ) else 0
  change avg (f 0) * avg (f 1) * avg (f 2) ≤ _
  rw [← avg_factor,← avg_factor]
  refine avg_mono fun a ↦ ?_
  rw [←avg_mul _ (f 1),←avg_factor]
  refine avg_mono fun b ↦ ?_
  rw [←avg_mul]
  refine avg_mono fun d ↦ ?_
  unfold f
  split_ifs with e0 e1 e2 e3 <;> try norm_num
  exfalso
  apply e3
  let Z : Fin 3 → Bits X := ![move (w 0) a x,move (w 1) b x,move (w 2) d x]
  have use (i : Fin 3) : Z i ∈ s ∧ ∀ j < p, i ≠ c j → v (Z i) j = v x j := by
    fin_cases i
    · exact success_agreement e0
    · exact success_agreement e1
    · exact success_agreement e2
  exact (splice_match s v c p Z).mp ⟨fun i ↦ (use i).1,
    fun j hj i k hi hk ↦ ((use i).2 j hj hi).trans ((use k).2 j hj hk).symm⟩

/-- The signed count pays for the joint success probability up to the timely error fraction. -/
theorem signed_returns [Nonempty I] (h₀ : q 0 ≤ q 2) (h₁ : q 1 ≤ q 2)
    (sub : B ⊆ s) (pos : ∀ x ∈ B, target x)
    (ok : G.compatible s T p v c (change (t:=q 2) w)) :
    (∑ x ∈ B, ∏ i, chance s B v c p w (q i) x i) / (Fintype.card (Bits X):ℝ) ≤
    (avg fun x ↦ avg fun a : Fin (2*q 0) → I ↦ avg fun b : Fin (2*q 1) → I ↦
    avg fun d : Fin (2*q 2) → I ↦
      (if matched s (bundle v c p) (move (w 0) a x)
      (move (w 1) b x) (move (w 2) d x) then (1:ℝ) else 0) * (if target x then 1 else -1)) +
      (univ.filter (fun y ↦ G.Short T y ∧ ¬target y)).card / (Fintype.card (Bits X):ℝ) := by
  let a x := ∏ i, chance s B v c p w (q i) x i
  let h (x : Bits X) (a : Fin (2*q 0) → I) (b : Fin (2*q 1) → I)
      (d : Fin (2*q 2) → I) := (if matched s (bundle v c p) (move (w 0) a x)
      (move (w 1) b x) (move (w 2) d x) then (1:ℝ) else 0)
  have point (x) : (if x ∈ B then a x else 0) ≤
      (avg fun r ↦ avg fun y ↦ avg fun z ↦ h x r y z * (if target x then 1 else -1)) +
      (if G.Short T x ∧ ¬target x then 1 else 0) := by
    by_cases xb : x ∈ B
    · simp only [ite_eq_left xb,ite_eq_left (pos x xb),
        ite_eq_right (show ¬(G.Short T x ∧ ¬target x) from fun a ↦ a.2 (pos x xb)),
        mul_one,add_zero]
      exact meeting_average (v:=v) (c:=c) (p:=p) (q:=q) (w:=w) sub x
    rw [ite_eq_right xb]
    simp_rw [avg_factor]
    have hn : 0 ≤ (avg fun r ↦ avg fun y ↦ avg (h x r y)) := by
      rw [← avg_const (A:=Fin (2*q 0) → I) (0:ℝ)]
      refine avg_mono fun r ↦ ?_
      rw [← avg_const (A:=Fin (2*q 1) → I) (0:ℝ)]
      refine avg_mono fun y ↦ ?_
      rw [← avg_const (A:=Fin (2*q 2) → I) (0:ℝ)]
      exact avg_mono fun d ↦ by unfold h; split <;> norm_num
    by_cases yes : target x
    · simpa [yes] using hn
    by_cases reach : G.Short T x
    · have hi : (avg fun r ↦ avg fun y ↦ avg (h x r y)) ≤ 1 :=
        avg_bound fun _ ↦ avg_bound fun _ ↦ avg_bound fun _ ↦ by unfold h;split <;> norm_num
      simp only [reach,yes,not_false_eq_true,and_self,ite_false,ite_true]
      linarith
    have z (r y d) : h x r y d = 0 :=
      ite_eq_right (fun p ↦ reach (meeting_with_lengths h₀ h₁ ok x r y d p))
    have z0 : h x = fun _ _ _ ↦ 0 := by funext r y d; exact z r y d
    simp [z0,avg_const,reach]
  have step := avg_mono point
  rw [avg_add,avg_eq,avg_eq (fun x ↦ if G.Short T x ∧ ¬target x then (1:ℝ) else 0),sum_boole,
      ← sum_filter] at step
  simpa only [filter_mem_eq_inter,univ_inter] using step

omit [Fintype I] in
/-- Matching records from the three neighbors produce a timely walk at the center. -/
theorem timely_meeting [Nonempty I] (ok : G.compatible s T p v c (change (t:=4*t) w))
    (x : Bits X) (a : Fin (2*t) → I) (b : Fin (2*(2*t)) → I) (d : Fin (2*(4*t)) → I)
    (h : matched s (bundle v c p) (move (w 0) a x) (move (w 1) b x) (move (w 2) d x)) :
    G.Short T x := by
  exact meeting_with_lengths (q:=halfLength t) (show t ≤ 4*t by omega)
    (show 2*t ≤ 4*t by omega) ok x a b d h

/-- Three individual successes suffice for a meeting of the corresponding bundles. -/
theorem meeting_chance (sub : B ⊆ s) (x : Bits X) :
    (∏ i, chance s B v c p w (halfLength t i) x i) ≤
    avg fun a : Fin (2*t) → I ↦ avg fun b : Fin (2*(2*t)) → I ↦
    avg fun d : Fin (2*(4*t)) → I ↦ (if matched s (bundle v c p) (move (w 0) a x)
      (move (w 1) b x) (move (w 2) d x) then (1:ℝ) else 0) := by
  exact meeting_average (q:=halfLength t) sub x

/-- The signed count pays for the joint success probability up to the timely error fraction. -/
theorem signed_chances [Nonempty I] (sub : B ⊆ s) (pos : ∀ x ∈ B, target x)
    (ok : G.compatible s T p v c (change (t:=4*t) w)) :
    (∑ x ∈ B, ∏ i, chance s B v c p w (halfLength t i) x i) / (Fintype.card (Bits X):ℝ) ≤
    (avg fun x ↦ avg fun a : Fin (2*t) → I ↦ avg fun b : Fin (2*(2*t)) → I ↦
    avg fun d : Fin (2*(4*t)) → I ↦
      (if matched s (bundle v c p) (move (w 0) a x)
      (move (w 1) b x) (move (w 2) d x) then (1:ℝ) else 0) * (if target x then 1 else -1)) +
      (univ.filter (fun y ↦ G.Short T y ∧ ¬target y)).card / (Fintype.card (Bits X):ℝ) := by
  exact signed_returns (q:=halfLength t) (show t ≤ 4*t by omega)
    (show 2*t ≤ 4*t by omega) sub pos ok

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

/-- The moment estimate and the error budget bound the mean product of return probabilities. -/
theorem joint_chances (hn : 5 ≤ N) (ht : 0 < t) (tn : 4*t ≤ N/5)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D))
    (sub : B ⊆ A) (pos : ∀ x ∈ B, quartic N x = b)
    (ok : G.compatible A T p v c (change (t:=4*t) (threePools N))) :
    (∑ x ∈ B, ∏ i, chance A B v c p (threePools N) (halfLength t i) x i) /
      (Fintype.card (Bits (Fin N)):ℝ) ≤ 2 * scaleLoss (N/5) t + exp (-((D:ℝ)*log 2)) := by
  have : Nonempty (Fin (N/5)) := ⟨⟨0,by omega⟩⟩
  have cp := signed_chances sub pos ok
  have ce := add_le_add (tagged_lengths hn ht tn b A (bundle v c p)) (deadline_error _ err)
  refine le_trans (le_of_eq ?_) (cp.trans (le_trans (le_of_eq ?_) ce))
  · congr!
  · congr!

end Branching.Program.SuperlinearTime
end

noncomputable section
namespace Branching.Program.SuperlinearTime
open Finset Real TraceBias ThreeReturns ThreeReturns.Walk Family.Canonical
open Witness Witness.Graph ClockEntropy
open scoped Classical
variable {N p t n D T : ℕ} {Q : Type} {G : Graph (Fin N) Q}
  {A B L : Finset (Bits (Fin N))} {b : Bool} {S : ℝ}

variable {j a u : ℝ} {v : W N → ℕ → Word (Fin N)} {c : ℕ → Fin 3}

/-- At the chosen scale all walks fit and both error terms have exponential bounds. -/
theorem joint_scale (hn : 5 ≤ N) (hd : D ≤ N) (ht : 0 < t) (hj : 8 ≤ j)
    (js : (t:ℝ) * exp j ≤ 2*D) :
    4*t ≤ N/5 ∧ 2 * scaleLoss (N/5) t + exp (-((D:ℝ)*log 2)) ≤
      3 * exp (-(t:ℝ)*(j-195)) := by
  have tp' : (0:ℝ) < t := by positivity
  have np : (0:ℝ) < ((N/5:ℕ):ℝ) := by exact_mod_cast (show 0 < N/5 by omega)
  have clean : (t:ℝ) * exp j ≤ 18 * ((N/5:ℕ):ℝ) := by
    exact js.trans (by exact_mod_cast (show 2*D ≤ 18*(N/5) by omega))
  have lj : j ≤ log (((N/5:ℕ):ℝ)/t) + 5 := by
    have entry : exp j ≤ 18 * (((N/5:ℕ):ℝ)/t) := by
      rw [← mul_div_assoc,le_div_iff₀ tp',mul_comm]; exact clean
    have e := log_le_log (exp_pos j) entry
    rw [log_exp,log_mul (by norm_num) (by positivity)] at e
    have sob : log 18 ≤ 5 := by
      refine (log_le_log (by norm_num : (0:ℝ)<18)
        (by norm_num : (18:ℝ) ≤ 2^5)).trans ?_
      rw [log_pow]
      push_cast
      linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    linarith

  have l : 4*j ≤ exp j := by
    have x := pow_le_pow_left₀ (by linarith : 0 ≤ j / 4 + 1) (add_one_le_exp (j/4)) 2
    rw [← exp_nat_mul,show (↑(2:ℕ):ℝ)*(j/4)=j/2 by push_cast;ring] at x
    have y : j ≤ exp (j/2) := by nlinarith only [x,hj]
    have z := pow_le_pow_left₀ (by linarith : 0 ≤ j) y 2
    rw [← exp_nat_mul,show (↑(2:ℕ):ℝ)*(j/2)=j by push_cast;ring] at z
    nlinarith only [hj,z]
  have l' : 72 ≤ exp j := by
    have x : 2 ≤ exp (j/8) := by linarith [add_one_le_exp (j/8)]
    have m := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) x 8
    rw [← exp_nat_mul,show (↑(8:ℕ):ℝ)*(j/8)=j by push_cast;ring] at m
    linarith
  constructor
  · have e : 4*(t:ℝ) ≤ (↑(N/5:ℕ):ℝ) := by
      linarith only [clean,mul_le_mul_of_nonneg_left l' tp'.le]
    exact_mod_cast e
  have first : scaleLoss (N/5) t ≤ exp (-(t:ℝ)*(j-195)) :=
    exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by linarith only [lj]) (by linarith))
  have second : exp (-((D:ℝ)*log 2)) ≤ exp (-(t:ℝ)*(j-195)) := by
    apply exp_le_exp.mpr
    linarith only [tp',mul_le_mul_of_nonneg_left l tp'.le,js,
      mul_le_mul_of_nonneg_left half_log_two (Nat.cast_nonneg (α:=ℝ) D)]
  linarith only [first,second]

end Branching.Program.SuperlinearTime
end

noncomputable section
namespace Branching.ThreeReturns.Trial
open Finset Real
open scoped Classical

variable {X : Type}

/-- A small mean product forces one factor to be small on a quarter of the starts. -/
theorem one_direction (B : Finset X) (F : Fin 3 → X → ℝ) (H : Fin 3 → ℝ) (a : ℝ)
    (ap : 0 < a) (nonneg : ∀ i, ∀ x ∈ B, 0 ≤ F i x)
    (high : 4*a ≤ ∏ i, exp (-H i))
    (low : ∑ x ∈ B, ∏ i, F i x ≤ B.card * a) :
    ∃ (i : Fin 3) (U : Finset X), U ⊆ B ∧ B.card ≤ 4*U.card ∧
      ∀ x ∈ U, F i x ≤ exp (-H i) := by
  let U (i : Fin 3) := B.filter fun x ↦ F i x ≤ exp (-H i)
  let z (x : X) (i : Fin 3) := if x ∈ U i then a else 0
  have nnz (x : X) (i : Fin 3) : 0 ≤ z x i := by unfold z;split <;> linarith
  have point (x) (hx : x ∈ B) :
      4*a ≤ 4*(∑ i, z x i) + (∏ i, F i x) := by
    by_cases h : ∃ i, x ∈ U i
    · obtain ⟨i,hi⟩ := h
      have e := single_le_sum (f:=z x) (s:=univ) (fun j _ ↦ nnz x j) (mem_univ i)
      rw [show z x i = a by simp [z,hi]] at e
      linarith [prod_nonneg (s:=univ) (f:=fun i ↦ F i x) (fun i _ ↦ nonneg i x hx)]
    have ha (i : Fin 3) : exp (-H i) ≤ F i x := le_of_not_gt
      (fun l ↦ h ⟨i,mem_filter.mpr ⟨hx,l.le⟩⟩)
    suffices 4*a ≤ (∏ i, F i x) from this.trans
      (le_add_of_nonneg_left (mul_nonneg (by norm_num) (sum_nonneg fun i _ ↦ nnz x i)))
    exact high.trans (prod_le_prod₀ (fun _ _ ↦ by positivity) (fun i _ ↦ ha i))
  have total := sum_le_sum point
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,← mul_sum,sum_comm] at total
  have count (i) : ∑ x ∈ B, z x i = (U i).card*a := by
    unfold z
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (filter_subset _ _),
        sum_const,nsmul_eq_mul]
  suffices ∃ i, B.card ≤ 4 * (U i).card by
    obtain ⟨i,h⟩ := this
    exact ⟨i,U i,filter_subset _ _,h,fun x hx ↦ (mem_filter.mp hx).2⟩
  by_contra! bad
  have q (i) : 4*(∑ x ∈ B, z x i) < B.card*a := by
    rw [count,← mul_assoc]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast bad i) ap
  have e := sum_lt_sum_of_nonempty (s:=univ) univ_nonempty (fun i _ ↦ q i)
  rw [← mul_sum,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at e
  push_cast at e
  linarith only [total,low,e]

end Branching.ThreeReturns.Trial
end

noncomputable section
namespace Branching.Program.SuperlinearTime
open Finset Real TraceBias ThreeReturns ThreeReturns.Walk Family.Canonical
open Witness Witness.Graph ClockEntropy
open scoped Classical
variable {N p t n D T : ℕ} {Q : Type} {G : Graph (Fin N) Q}
  {A B L : Finset (Bits (Fin N))} {b : Bool} {S : ℝ}

variable {j a u : ℝ} {v : W N → ℕ → Word (Fin N)} {c : ℕ → Fin 3}

/-- One pool has few returns throughout a large common set of starts. -/
theorem isolated_pool (hn : 5 ≤ N) (hd : D ≤ N) (ht : 0 < t) (hj : 8 ≤ j)
    (js : (t:ℝ) * exp j ≤ 2*D)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D))
    (sub : B ⊆ A) (pos : ∀ x ∈ B, quartic N x = b)
    (ok : G.compatible A T p v c (change (t:=4*t) (threePools N))) (ne : B.Nonempty)
    (cost : deficit N B.card ≤ t) :
    ∃ (i : Fin 3) (U : Finset (W N)), U ⊆ B ∧ B.card ≤ 4*U.card ∧
      ∀ x ∈ U, Graph.chance A B v c p (threePools N) (halfLength t i) x i ≤
        exp (-(halfLength t i:ℝ) * (j/7 - 30)) := by
  obtain ⟨tn,rate⟩ := joint_scale hn hd ht hj js
  have q := (joint_chances hn ht tn err sub pos ok).trans rate
  have bp := card_pos.mpr ne
  have up : 0 < (Fintype.card (Bits (Fin N)):ℝ) := by positivity
  have gf : (Fintype.card (Bits (Fin N)):ℝ) ≤ exp (t:ℝ)*B.card := by
    apply (log_le_log_iff up (by positivity)).mp
    rw [log_mul (by positivity) (by positivity),log_exp]
    linarith only [deficit_nat B,mul_le_mul_of_nonneg_right cost
      (show 0 ≤ log 2 by linarith [half_log_two]),
      mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num))
        (Nat.cast_nonneg (α:=ℝ) t)]
  let H (i : Fin 3) := (halfLength t i:ℝ) * (j/7 - 30)
  let a := 3*exp (-(t:ℝ)*(j-195))*exp t
  let F (i : Fin 3) (x : W N) := Graph.chance A B v c p (threePools N) (halfLength t i) x i
  simp only [neg_mul]
  refine Trial.one_direction B F H a (by unfold a;positivity) ?_ ?_ ?_
  · intro i x _
    unfold F Graph.chance visits
    apply div_nonneg _ (by positivity)
    exact sum_nonneg fun _ _ ↦ by unfold tag;split <;> norm_num
  · rw [← Real.exp_sum,sum_neg_distrib]
    unfold H a
    rw [← sum_mul,← Nat.cast_sum,length_sum,Nat.cast_mul,Nat.cast_ofNat]
    have tp : (1:ℝ) ≤ t := by exact_mod_cast ht
    have l : 12 ≤ exp (14*t) := by linarith [add_one_le_exp (14*t)]
    calc
      _ = 12 * exp (-(t:ℝ)*(j-195))*exp t := by ring
      _ ≤ exp (14*t) * exp (-(t:ℝ)*(j-195))*exp t := by gcongr
      _ = _ := by rw [← exp_add,← exp_add];congr 1;ring
  · exact ((div_le_iff₀ up).mp q).trans
      ((mul_le_mul_of_nonneg_left gf (by positivity)).trans_eq (by unfold a;ring))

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

/-- Assign separate thresholds to three pools. Only their sum enters. -/
theorem choose_by_cost (F : Fin 3 → W N → ℝ)
    (H : Fin 3 → ℝ) {r : ℕ} {u : ℝ}
    (hr : 5 ≤ r) (ne : B.Nonempty) (cost : deficit N B.card ≤ r)
    (nn : ∀ i x, 0 ≤ F i x)
    (sumH : ∑ i, H i = (r:ℝ) * (u-10))
    (small : (∑ x ∈ B, ∏ i, F i x) / (Fintype.card (W N):ℝ) ≤ 5 * exp (-(r:ℝ)*u)) :
    ∃ (i : Fin 3) (U : Finset (W N)), U ⊆ B ∧ B.card ≤ 4*U.card ∧
      ∀ x ∈ U, F i x ≤ exp (-H i) := by
  have bp := ne.card_pos
  have up : 0 < (Fintype.card (W N):ℝ) := by positivity
  have gf : (Fintype.card (W N):ℝ) ≤ exp r*B.card := by
    apply (log_le_log_iff up (by positivity)).mp
    rw [log_mul (by positivity) (by positivity),log_exp]
    linarith only [deficit_nat B,mul_le_mul_of_nonneg_right cost
      (show 0 ≤ log 2 by linarith [half_log_two]),
      mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num))
        (Nat.cast_nonneg (α:=ℝ) r)]
  let a := 5 * exp (-(r:ℝ)*u)*exp r
  refine Trial.one_direction B F H a (by unfold a; positivity) (fun i x _ ↦ nn i x) ?_ ?_
  · rw [← Real.exp_sum,sum_neg_distrib,sumH]
    have l : 20 ≤ exp (9*r) := by
      linarith [add_one_le_exp (9*r),show (5:ℝ) ≤ r by exact_mod_cast hr]
    calc
      _ = 20 * exp (-(r:ℝ)*u)*exp r := by unfold a; ring
      _ ≤ exp (9*r) * exp (-(r:ℝ)*u)*exp r := by gcongr
      _ = _ := by rw [← exp_add,← exp_add];congr 1;ring
  · exact ((div_le_iff₀ up).mp small).trans
      ((mul_le_mul_of_nonneg_left gf (by positivity)).trans_eq (by unfold a;ring))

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

/-- For the next comparison a return in the last direction may have
twice the length of one in the second direction. They receive equal charges. -/
def reserveUnit (t : ℕ) : Fin 3 → ℕ := ![t,2*t,2*t]

/-- Reserve a label and a large set on which it returns rarely. -/
theorem reserve_label (hn : 5 ≤ N) (hd : D ≤ N) (ht : 0 < t) (hj : 8 ≤ j)
    (js : 10 * (t:ℝ) * exp j ≤ 2*D)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D))
    (sub : B ⊆ A) (pos : ∀ x ∈ B, quartic N x = b)
    (ok : G.compatible A T p v c (change (t:=4*(10*t)) (threePools N))) (ne : B.Nonempty)
    (cost : deficit N B.card ≤ t) :
    ∃ (i : Fin 3) (U : Finset (W N)), U ⊆ B ∧ B.card ≤ 4*U.card ∧
      ∀ x ∈ U, Graph.chance A B v c p (threePools N) (halfLength (10*t) i) x i ≤
        exp (-(2:ℝ) * reserveUnit t i * (j - 205)) := by
  have jp : (↑(10*t):ℝ) * exp j ≤ 2*D := by push_cast;exact js
  obtain ⟨tn,rate⟩ := joint_scale hn hd (show 0 < 10*t by omega) hj jp
  have q := (joint_chances hn (by omega) tn err sub pos ok).trans rate
  let F (i : Fin 3) (x : W N) := Graph.chance A B v c p (threePools N) (halfLength (10*t) i) x i
  let H (i : Fin 3) := (2:ℝ) * reserveUnit t i * (j - 205)
  have h : deficit N B.card ≤ (↑(10*t):ℝ) := cost.trans (by exact_mod_cast (show t ≤ 10*t by omega))
  simp only [neg_mul]
  refine choose_by_cost F H (by omega) ne h (fun _ _ ↦ chance_nn ..) (u:=j-195) ?_ ?_
  · rw [Fin.sum_univ_three]
    simp [H,reserveUnit]; ring
  · exact q.trans (by gcongr; norm_num)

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

/-- The cost of a single string and the error budget share a common exponent. -/
theorem reserve_scale (hn : 5 ≤ N) (hd : D ≤ N) (ht : 0 < t) (hj : 8 ≤ j)
    (js : (t:ℝ) * exp j ≤ 2*D) :
    4*t ≤ N/5 ∧ scaleLoss (N/5) t ≤ exp (-(t:ℝ)*(j-205)) ∧
    exp (-((D:ℝ)*log 2)) ≤ exp (-(t:ℝ)*(j-205)) := by
  obtain ⟨tn,h⟩ := joint_scale hn hd ht hj js
  have c : 3 ≤ exp (10*t) := by linarith [add_one_le_exp (10*t),show (1:ℝ) ≤ t by exact_mod_cast ht]
  have f : 3 * exp (-(t:ℝ)*(j-195)) ≤ exp (-(t:ℝ)*(j-205)) := calc
    _ ≤ exp (10*t) * exp (-(t:ℝ)*(j-195)) := by gcongr
    _ = _ := by rw [← exp_add]; congr 1; ring
  have s : 0 < scaleLoss (N/5) t := exp_pos _
  exact ⟨tn, by linarith [exp_pos (-((D:ℝ)*log 2))],by linarith⟩

/-- The first walk is shorter than half the second. Its diagonal saves
the rest of the exponent. -/
theorem reserved_exponent (hn : 5 ≤ N) (hd : D ≤ N) (ht : 0 < t) (hj : 8 ≤ j)
    (js : 10 * (t:ℝ) * exp j ≤ 2*D) :
    20*t ≤ N/5 ∧
    (scaleLoss (N/5) (4*t))^2 * exp (-(2:ℝ)*t*(j-205)) + 2 * scaleLoss (N/5) (10*t)
      ≤ 3 * exp (-(↑(5*t:ℕ):ℝ)*(j-205)) ^ 2 ∧
    exp (-((D:ℝ)*log 2)) ≤ exp (-(↑(5*t:ℕ):ℝ)*(j-205)) := by
  have h (a : ℕ) (ha : 0 < a) (at' : a ≤ 10*t) :=
    reserve_scale hn hd ha hj (show (a:ℝ)*exp j ≤ 2*D by
      exact le_trans (mul_le_mul_of_nonneg_right
        (show (a:ℝ) ≤ 10*t by exact_mod_cast at') (exp_pos j).le) js)
  obtain ⟨tn,s,_⟩ := h (10*t) (by omega) (by omega)
  have f := (h (4*t) (by omega) (by omega)).2.1
  refine ⟨by omega,?_,(h (5*t) (by omega) (by omega)).2.2⟩
  have e : exp (-(↑(5*t:ℕ):ℝ)*(j-205)) ^ 2 = exp (-(↑(10*t:ℕ):ℝ)*(j-205)) := by
    rw [_root_.sq,←exp_add]; congr 1;push_cast;ring
  have r : (exp (-(↑(4*t:ℕ):ℝ)*(j-205)))^2 * exp (-(2:ℝ)*t*(j-205)) =
      exp (-(↑(10*t:ℕ):ℝ)*(j-205)) := by
    rw [_root_.sq,←exp_add,←exp_add]; congr 1;push_cast;ring
  rw [e]
  have a := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (show 0 ≤ scaleLoss (N/5) (4*t) from
      (exp_pos _).le) f 2) (exp_pos (-(2:ℝ)*t*(j-205))).le
  linarith only [a,s,r]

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

/-- A label already charged on a larger set may be used on a subset. -/
theorem restrict_visits {r : Fin 3} {a : Fin (N/5) ↪ Fin N} {k : ℕ} {p' : ℝ}
    (sub : E ⊆ B)
    (low : ∀ x ∈ E, visits (bitStep a) B (visible A v c p r) (2*k) x /
      (Fintype.card (Fin (2*k) → Fin (N/5)):ℝ) ≤ p') :
    ∀ x ∈ E, visits (bitStep a) E (visible A v c p r) (2*k) x /
      (Fintype.card (Fin (2*k) → Fin (N/5)):ℝ) ≤ p' := by
  intro x hx
  refine le_trans ?_ (low x hx)
  refine div_le_div_of_nonneg_right (sum_le_sum fun d _ ↦ ?_) (by positivity)
  unfold tag
  split_ifs with a b <;> norm_num
  exact b ⟨sub a.1,a.2⟩

/-- Preserve the old visible bundle in the first color. -/
theorem reserve_refines {i : Fin 3} {c' : ℕ → Fin 3}
    (kept : ∀ a < p, i ≠ c a → c' a = 0) (x y : W N)
    (same : bundle v c' p 0 x = bundle v c' p 0 y) :
    visible A v c p i x = visible A v c p i y := by
  have h a ha ne := (bundle_eq v c' p 0 x y).mp same a ha (kept a ha ne)
  ext z
  simp only [visible,mem_filter]
  exact ⟨fun a ↦ ⟨a.1,fun i hi ne ↦ (a.2 i hi ne).trans (h i hi ne)⟩,
    fun a ↦ ⟨a.1,fun i hi ne ↦ (a.2 i hi ne).trans (h i hi ne).symm⟩⟩

/-- Move the old pool to the second or third position with its old length. -/
theorem place_pool (N t : ℕ) (i : Fin 3) :
    ∃ w, poolOrder N w ∧
      ((threePools N i = w 1 ∧ halfLength (10*t) i = 10*reserveUnit t i) ∨
       (threePools N i = w 2 ∧ halfLength (10*t) i = 2*(10*reserveUnit t i))) := by
  fin_cases i
  · exact ⟨_,Or.inr rfl,Or.inl ⟨rfl,rfl⟩⟩
  · refine ⟨_,Or.inl rfl,Or.inl ⟨rfl,?_⟩⟩
    change 2*(10*t) = 10*(2*t)
    omega
  · refine ⟨_,Or.inl rfl,Or.inr ⟨rfl,?_⟩⟩
    change 4*(10*t) = 2*(10*(2*t))
    omega

/-- The second choice of three half-lengths. -/
def secondLengths (t : ℕ) : Fin 3 → ℕ := ![4*t,10*t,2*(10*t)]

/-- The second lengths leave the same combined threshold as a
single walk of half-length five times the unit. -/
theorem second_sum (t : ℕ) : ∑ i, secondLengths t i = 34*t := by
  rw [Fin.sum_univ_three]
  change 4*t+10*t+2*(10*t) = _
  omega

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

/-- In the two longer walks, the event being retained is an agreement
on a fixed old label, evaluated at the actual two neighbors. -/
def rareCell (E : Finset (W N)) (w : Fin 3 → Fin (N/5) ↪ Fin N)
    (l : W N → Finset (W N)) (t : ℕ) (j : ℝ) : Prop :=
  let low (i : Fin 3) := ∀ x ∈ E,
      visits (bitStep (w i)) E l (2*secondLengths t i) x /
      (Fintype.card (Fin (2*secondLengths t i) → Fin (N/5)):ℝ) ≤ exp (-(2:ℝ)*t*(j-205))
  low 1 ∨ low 2

/-- Converting the reserved cell into a smaller first coincidence gives
a bound for the new product of return probabilities. -/
theorem restricted_product (hn : 5 ≤ N) (hd : D ≤ N) (ht : 0 < t) (hj : 8 ≤ j)
    (js : 10 * (t:ℝ) * exp j ≤ 2*D) (hw : poolOrder N w)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D))
    (pos : ∀ x ∈ E, quartic N x = b)
    (ok : G.compatible E T p v c (change (t:=secondLengths t 2) w))
    {l : W N → Finset (W N)} (rare : rareCell E w l t j)
    (refines : ∀ x y, bundle v c p 0 x = bundle v c p 0 y → l x = l y) :
    (∑ x ∈ E, ∏ i, Graph.chance E E v c p w (secondLengths t i) x i) /
      (Fintype.card (W N):ℝ) ≤ 5 * exp (-(↑(5*t:ℕ):ℝ)*(j-205)) := by
  have : Nonempty (Fin (N/5)) := ⟨⟨0,by omega⟩⟩
  obtain ⟨tn,cost,eps⟩ := reserved_exponent hn hd ht hj js
  have reach := signed_returns (q:=secondLengths t)
    (by change 4*t ≤ 2*(10*t);omega) (by change 10*t ≤ 2*(10*t);omega)
    (Subset.refl E) pos ok
  have io := overlap_bound (s:=4*t) (t:=10*t) (l:=bundle v c p) (c:=l)
    (S:=E) (p:=exp (-(2:ℝ)*t*(j-205))) hn hw (by omega) (by omega) (by omega)
    (by omega) b refines (exp_pos _).le rare
  have bound {x a : ℝ} (h : x ^ 2 ≤ 3 * a ^ 2) (ha : 0 < a) : x ≤ 4*a := by nlinarith
  have q := add_le_add (bound (io.trans cost) (exp_pos _)) ((deadline_error _ err).trans eps)
  have fin {a : ℝ} : 4*a+a = 5*a := by ring
  refine le_trans (le_of_eq ?_) (reach.trans (le_trans (le_of_eq ?_) (q.trans_eq fin)))
  · congr!
  · congr!

end Branching.Program.SuperlinearTime
end
