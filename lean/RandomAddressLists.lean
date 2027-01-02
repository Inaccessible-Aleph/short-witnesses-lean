import WitnessIntersections

/-!
# Random lists of possible addresses

Each observer may see a list of candidates for every hidden draw. We average
over these lists after the three norm estimates. The extra diagonal term in
a row is the reciprocal of the number of proposals.

For the application to small witness intersections we mask all proposed
positions. Counting tables that avoid a certificate costs one bit per row.
Reassigning even repetitions costs at most one further bit.
-/

noncomputable section
namespace Branching.Program.SuperlinearTime
open Finset Real TraceBias ThreeReturns ThreeReturns.Walk Family.Canonical
open Witness Witness.Graph ClockEntropy ThreeReturns.Mixture
open scoped Classical
variable {N p t T D m : ℕ} {Q : Type} {G : Graph (Fin N) Q}
  {B L : Finset (Bits (Fin N))} {b : Bool} {S j : ℝ}

namespace PublicLists

variable {I J : Type} [Fintype I] [Fintype J] {n k s : ℕ}

/-! ## Products under independent sampling -/

section

/-- Each row lists possible values at one time of a walk. -/
abbrev Rows (I J : Type) (s : ℕ) := Fin s → J → I

/-- Draw one entry independently in every row. -/
def select (A : Rows I J s) (a : Fin s → J) : Fin s → I := fun i ↦ A i (a i)

/-- The independent average of a product splits over its coordinates. -/
theorem mean_product [DecidableEq I] (f : I → J → ℝ) :
    (avg fun a : I → J ↦ ∏ i, f i (a i)) = ∏ i, avg (f i) := by
  simp only [avg_eq, Fintype.card_fun, Nat.cast_pow, ← Fintype.prod_sum f,
    prod_div_distrib, prod_const, card_univ]

omit [Fintype I] in
/-- Each row contributes a single empirical mean. -/
theorem mean_selected (g : I → ℝ) (A : Rows I J s) :
    (avg fun a ↦ ∏ i, g (select A a i)) = ∏ i, avg fun j ↦ g (A i j) :=
  mean_product (fun i j ↦ g (A i j))

section

variable [Nonempty I] [Nonempty J] [DecidableEq J]

omit [Nonempty J] in
/-- Distinct entries in the same row are independent, even if their values coincide. -/
theorem distinct_entries (g : I → ℝ) (i j : J) (h : i ≠ j) :
    (avg fun a : J → I ↦ g (a i) * g (a j)) = avg g * avg g := by
  let f (i k : J) (v : I) := if k = i then g v else (1:ℝ)
  have eq (k : J) : (avg fun v ↦ f i k v * f j k v) =
      (if k = i then avg g else 1) * (if k = j then avg g else 1) := by
    by_cases r : k = i
    · subst k
      simp [f,h]
    by_cases q : k = j
    · subst k
      simp [f,r]
    simp [f,r,q,avg_const]
  have t := mean_product (fun k v ↦ f i k v * f j k v)
  simp_rw [eq] at t
  simp only [prod_mul_distrib] at t
  simpa [f] using t

/-- The diagonal in the second moment has probability reciprocal to the list length. -/
theorem empirical_square (g : I → ℝ) (unit : ∀ v, (g v)^2 = 1) :
    (avg fun a : J → I ↦ (avg fun j ↦ g (a j))^2) ≤
       1 / (Fintype.card J:ℝ) + (avg g)^2 := by
  have eq (a : J → I) := avg_square (fun j ↦ g (a j))
  simp_rw [eq]
  rw [avg_swap]
  refine avg_bound fun i ↦ ?_
  rw [avg_swap]
  have p (j : J) : (avg fun a : J → I ↦ g (a i) * g (a j)) ≤
      (if j = i then 1 else 0) + (avg g)^2 := by
    by_cases e : i = j
    · subst j
      simp only [← pow_two, unit, avg_const]
      exact le_add_of_nonneg_right (_root_.sq_nonneg _)
    rw [distinct_entries g i j e,ite_eq_right (Ne.symm e),zero_add,pow_two]
  refine (avg_mono p).trans_eq ?_
  rw [avg_add,avg_const,avg_eq]
  simp

end

/-- Public lists add only a diagonal term to the squared mean of a product of signs. -/
theorem list_square [Nonempty I] [Nonempty J] [DecidableEq J]
    (g : I → ℝ) (unit : ∀ v, (g v)^2 = 1) (s : ℕ) :
    (avg fun A : Rows I J s ↦ (avg fun a ↦ ∏ i, g (select A a i))^2) ≤
      2^s * ((1 / (Fintype.card J:ℝ))^s + (avg fun a : Fin s → I ↦ ∏ i, g (a i))^2) := by
  simp_rw [mean_selected,← Finset.prod_pow]
  rw [mean_product (fun (_ : Fin s) (a : J → I) ↦ (avg fun j ↦ g (a j))^2),
      mean_product (fun (_ : Fin s) (i : I) ↦ g i)]
  simp only [prod_const, card_univ, Fintype.card_fin]
  rw [← pow_mul, mul_comm s 2, pow_mul]
  let a := 1 / (Fintype.card J:ℝ)
  let b := (avg g)^2
  have nn : 0 ≤ a := by unfold a; positivity
  have np : 0 ≤ b := _root_.sq_nonneg _
  have ne : (0:ℝ) ≤ avg fun f : J → I ↦ (avg fun j ↦ g (f j))^2 := by
    rw [avg_eq]
    positivity
  refine (pow_le_pow_left₀ ne (empirical_square g unit (J:=J)) s).trans ?_
  have ub : a + b ≤ 2 * max a b := by linarith [le_max_left a b,le_max_right a b]
  refine (pow_le_pow_left₀ (add_nonneg nn np) ub s).trans ?_
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change max a b ^ s ≤ a^s + b^s
  rcases le_total a b with h|h
  · rw [max_eq_right h]
    exact le_add_of_nonneg_left (by positivity)
  rw [max_eq_left h]
  exact le_add_of_nonneg_right (by positivity)

omit [Fintype I] in
/-- The multiplier of a sign on a whole walk is the product of the individual multipliers. -/
theorem move_product {X : Type} (w : I ↪ X) (f : Bits X → ℝ) (g : Bits X → I → ℝ)
    (act : ∀ i x, f (Cube.flip (w i) x) = f x * g x i)
    (fixed : ∀ i x, g (Cube.flip (w i) x) = g x) (x : Bits X) (a : Fin s → I) :
    f (move w a x) = f x * ∏ i, g x (a i) := by
  induction s generalizing x with
  | zero => simp [move, endpoint]
  | succ s ih =>
    change f (move w (Fin.tail a) (Cube.flip (w (a 0)) x)) = _
    rw [ih,act,fixed,Fin.prod_univ_succ,mul_assoc]
    rfl

/-- Apply the estimate row by row before averaging over the argument of a character. -/
theorem list_moment {X : Type} [Fintype X] [Nonempty X]
    [Nonempty I] [Nonempty J] [DecidableEq J]
    (f : X → (Fin s → I) → ℝ) (v : X → ℝ) (g : X → I → ℝ)
    (sign : ∀ x, (v x)^2 = 1) (unit : ∀ x i, g x i ^ 2 = 1)
    (eq : ∀ x a, f x a = v x * ∏ i, g x (a i)) :
    (avg fun A : Rows I J s ↦ avg fun x ↦ (avg fun a ↦ f x (select A a))^2) ≤
      2^s * ((1 / (Fintype.card J:ℝ))^s + avg fun x ↦ (avg (f x))^2) := by
  rw [avg_swap,← avg_const (A:=X) ((1 / (Fintype.card J:ℝ))^s),← avg_add,← avg_mul]
  refine avg_mono fun x ↦ ?_
  rw [show f x = fun a ↦ v x * ∏ i, g x (a i) from funext (eq x)]
  simp only [avg_mul,mul_pow,sign,one_mul]
  exact list_square (J:=J) (g x) (unit x) s

end

/-! ## Two collisions and a row moment -/

section

/-- The first term allows two draws to use the very same entry. -/
def allowance (n k t : ℕ) := (2:ℝ)^(2*t) * ((1/(k:ℝ))^(2*t) + momentBound n t)

/-- A list may repeat a value both within and between rows. -/
theorem list_collision {X : Type} (w : Fin n ↪ X) (ht : 0 < t) (hn : 0 < n) (hk : 0 < k) :
    (avg fun A : Rows (Fin n) (Fin k) (2*t) ↦ avg fun a ↦ avg fun d ↦
      if direction w (select A a) = direction w (select A d) then (1:ℝ) else 0) ≤
      allowance n k t := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  let x : Bits X := fun _ ↦ false
  have h := list_moment (J:=Fin k)
    (fun z (a : Fin (2*t) → Fin n) ↦ walsh (direction w a) z)
    (fun z ↦ walsh (x ∘ w) z) (fun z i ↦ parity (z i))
    (fun _ ↦ walsh_sq _ _) (fun _ _ ↦ parity_squared _)
    (fun z a ↦ move_product w (fun y ↦ walsh (y ∘ w) z) (fun _ i ↦ parity (z i))
      (fun i y ↦ by rw [pull_flip,walsh_shift]) (fun _ _ ↦ rfl) x a)
  have e := coincidence w ht hn
  rw [collision_identity] at e
  rw [Fintype.card_fin] at h
  simp_rw [collision_identity (fun a ↦ direction w (select _ a))]
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl e) (by positivity))

/-- Condition on four fixed prefix words. The column variables remain in the averaging space. -/
theorem list_row_bound {E : Type} {C : Family.Chart N E} (W : Family.Pools C n)
    [Field E] [CharP E 2] (per : ∀ x : E, x^(2^Family.degree N) = x)
    (hn : 5 ≤ N) (np : 0 < n) (hk : 0 < k) (ht : 0 < t) (tn : t ≤ n)
    (u : Bool) (a d b e : Fin (2*t) → Fin n)
    (p : direction (W.w 0) a ≠ direction (W.w 0) d)
    (q : direction (W.w 1) b ≠ direction (W.w 1) e) :
    (avg fun A : Rows (Fin n) (Fin k) (2*t) ↦ avg fun x ↦
      (avg fun z ↦ corners (fun r s l ↦ Family.Pools.targetSign C u
        (translate W.w x r s l)) a d b e (select A z))^2) ≤ allowance n k t := by
  have : Nonempty (Fin n) := ⟨⟨0,np⟩⟩
  have : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  let w := Pole.weight (W.paired 0 a d) (W.paired 1 b e)
  have h := list_moment (J:=Fin k)
    (fun x z ↦ corners (fun r s l ↦ Family.Pools.targetSign C u
      (translate W.w x r s l)) a d b e z)
    (C.mixedSign w) (fun x i ↦ parity (C.rowBit w x (C.point (W.w 2 i))))
    (fun _ ↦ parity_squared _) (fun _ _ ↦ parity_squared _) (fun x z ↦ by
      rw [W.mixed_corners per]
      exact move_product (W.w 2) (C.mixedSign w)
        (fun y j ↦ parity (C.rowBit w y (C.point (W.w 2 j))))
        (fun i y ↦ C.mixed_move per w y (W.rows i))
        (fun i y ↦ by rw [C.row_invariant w y (W.rows i)]) x z)
  rw [Fintype.card_fin] at h
  refine h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity))
  refine le_trans (le_of_eq ?_) (W.row_bound per hn ht tn u a d b e p q)
  unfold rowBias
  exact Family.Pools.avg_ext fun x ↦ congrArg (fun r : ℝ ↦ r^2)
    (Family.Pools.avg_ext fun _ ↦ rfl)

attribute [local instance] Family.Canonical.irr Family.Canonical.charTwo

/-- The third list is shared by all four corners of an unequal-length test. -/
theorem list_corners {u : ℕ} (hk : 0 < k) (hn : 5 ≤ N) (hu : 0 < u) (un : u ≤ N/5)
    (su : s ≤ u) (tu : t ≤ u) (v : Bool)
    (a d : Fin (2*s) → Fin (N/5)) (b e : Fin (2*t) → Fin (N/5))
    (p : direction (threePools N 0) a ≠ direction (threePools N 0) d)
    (q : direction (threePools N 1) b ≠ direction (threePools N 1) e) :
    (avg fun U : Rows (Fin (N/5)) (Fin k) (2*u) ↦ avg fun x ↦ (avg fun c ↦
      corners (fun k l z ↦ if quartic N (shift (threePools N) x k l z) = v then 1 else -1)
        a d b e (select U c))^2) ≤ allowance (N/5) k u := by
  have : Nonempty (Fin (N/5)) := ⟨⟨0,by omega⟩⟩
  obtain ⟨A,ma,da⟩ := pad_move (threePools N 0) a su
  obtain ⟨D,md,dd⟩ := pad_move (threePools N 0) d su
  obtain ⟨B,mb,db⟩ := pad_move (threePools N 1) b tu
  obtain ⟨E,me,de⟩ := pad_move (threePools N 1) e tu
  have h := list_row_bound (table N).pools (UnitRow.periodic N) hn (by omega) hk hu un v A D B E
    (by rw [← show threePools N = (table N).pools.w from rfl,da,dd]; exact p)
    (by rw [← show threePools N = (table N).pools.w from rfl,db,de]; exact q)
  refine le_trans (le_of_eq ?_) h
  rw [formula hn]
  refine Family.Pools.avg_ext fun _ ↦ Family.Pools.avg_ext fun x ↦ congrArg (fun r : ℝ ↦ r^2)
    (Family.Pools.avg_ext fun z ↦ ?_)
  unfold corners translate shift
  simp only [threePools] at ma mb md me ⊢
  rw [ma,mb,md,me]
  rfl

end

/-! ## Averaging the collision prices -/

section

variable {A H C U J X : Type} [Fintype A] [Fintype H]
    [Fintype C] [Fintype U] [Fintype J] [Fintype X]
variable [Nonempty X] [Nonempty H] [Nonempty C]
variable (g : X → A → C → U × U → ℝ) (h : X → A → H → U × U → ℝ) (k : X → A → H → C → ℝ)
variable (badA : A → A → Prop) (badB : H → H → Prop)
  [DecidableRel badA] [DecidableRel badB] {m : ℝ}
variable (hg : ∀ x a c, energy (g x a c) ≤ 1) (hh : ∀ x a b, energy (h x a b) ≤ 1)
  (hk : ∀ x a b c, (k x a b c)^2 ≤ 1) (mp : 0 ≤ m)
  (good : ∀ a d b e, ¬badA a d → ¬badB b e →
    (avg fun x ↦ (avg (corners (k x) a d b e))^2) ≤ (m^2)^2)

include hg hh hk mp good in
omit [Fintype A] in
/-- The coefficients of both collision probabilities are independent of the tables. -/
theorem pair_estimate (a d : A) :
    2*m * (avg fun x ↦ Mixture.rectangle (g x) (h x) (k x) a d) ≤
        2*m * (if badA a d then 1 else 0) +
          (avg fun b ↦ avg fun e ↦ if badB b e then (1:ℝ) else 0) + 2*m^2 := by
  have bound (x : X) (b : H) : energy (gram (h x a b) (h x d b)) ≤ 1 :=
    gram_unit (hh ..) (hh ..)
  by_cases u : badA a d
  · rw [ite_eq_left u]
    have nn : 0 ≤ avg fun b ↦ avg fun e ↦ if badB b e then (1:ℝ) else 0 := by
      simp only [avg_eq]
      positivity
    refine le_trans ?_
      (le_trans (le_add_of_nonneg_right nn) (le_add_of_nonneg_right (by positivity)))
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine avg_bound fun x ↦ avg_bound fun b ↦ avg_bound fun c ↦ ?_
    have a₀ := small_product
      (pairing_unit (gram_unit (hg x a c) (hg x d c)) (bound x b))
      (small_product (hk x a b c) (hk x d b c))
    nlinarith
  have pc := (square_le_avg _).trans (avg_mono (fun x ↦ second_cut (g x) (h x) (k x) (hg x) a d))
  rw [avg_swap] at pc
  have ec := pc.trans (avg_mono
      (g:=fun b ↦ avg fun e ↦ (if badB b e then (1:ℝ) else 0) + m^2) fun b ↦ by
    rw [avg_swap]
    exact avg_mono (fun e ↦ corner_bound _ (fun x ↦ pairing_unit (bound x b) (bound x e)) k hk
      a d b e (badB b e) (_root_.sq_nonneg m) (good a d b e u)))
  simp only [avg_add,avg_const] at ec
  rw [ite_eq_right u]
  nlinarith only [ec,_root_.sq_nonneg (m -
    (avg fun x ↦ Mixture.rectangle (g x) (h x) (k x) a d))]

include hg hh hk mp good in
/-- First square the mean, retaining both empirical collision probabilities. -/
theorem empirical_tensor [Nonempty A] (f : X → H → C → U × U → ℝ)
    (hf : ∀ x b c, energy (f x b c) ≤ 1) :
    2*m * (avg fun x ↦ avg fun a ↦ avg fun b ↦ avg fun c ↦
      network (f x b c) (g x a c) (h x a b) * k x a b c)^2 ≤
        2*m * (avg fun a ↦ avg fun d ↦ if badA a d then (1:ℝ) else 0) +
          (avg fun b ↦ avg fun e ↦ if badB b e then (1:ℝ) else 0) + 2*m^2 := by
  have p := (square_le_avg _).trans
    (avg_mono fun x ↦ first_cut (g x) (h x) (k x) (f x) (hf x))
  have q := avg_mono (fun a ↦ avg_mono
    (pair_estimate g h k badA badB hg hh hk mp good a))
  rw [avg_swap (fun x a ↦ avg (Mixture.rectangle (g x) (h x) (k x) a))] at p
  have e := p.trans_eq (avg_congr fun a ↦ avg_swap _)
  simp only [avg_add,avg_const,avg_mul] at q
  exact (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ 2*m)).trans q

end

/-! ## What the observers can see -/

section

/-- Public information at one pool, with one list for each of its draws. -/
abbrev Table (N k t : ℕ) := Rows (Fin (N/5)) (Fin k) (2*t)

/-- A private choice of one column in each row. -/
abbrev Picks (k t : ℕ) := Fin (2*t) → Fin k

/-- The three public tables have the same row lengths and different numbers of rows. -/
abbrev Tables (N k t : ℕ) := Table N k t × Table N k (2*t) × Table N k (4*t)

/-- A private choice at every draw in all three pools. -/
abbrev Choices (k t : ℕ) := Picks k t × Picks k (2*t) × Picks k (4*t)

/-- The chosen addresses, with repetitions preserved. -/
def draws (V : Tables N k t) (d : Choices k t) : Directions N t :=
  (select V.1 d.1,select V.2.1 d.2.1,select V.2.2 d.2.2)

/-- Two independent column selections in the same table may give the same direction. -/
def collision (w : Fin (N/5) ↪ Fin N) (A : Table N k t) :=
  avg fun a ↦ avg fun d ↦ if direction w (select A a) = direction w (select A d) then (1:ℝ) else 0

open Rectangles
variable {U : Type} [Fintype U] (F : Tables N k t → Fin 3 → View N t → U × U → ℝ)

/-- Average for given public tables, before averaging the tables themselves. -/
def signed (v : Bool) (V : Tables N k t) :=
  avg fun x ↦ avg fun d ↦ contract (F V) x (draws V d) * (if quartic N x = v then 1 else -1)

/-- Translation is done separately for every choice in the lists. -/
theorem translated (v : Bool) (A : Table N k t) (B : Table N k (2*t)) (C : Table N k (4*t)) :
    signed F v (A,B,C) =
     (avg fun x ↦ avg fun a ↦ avg fun b ↦ avg fun c ↦
       network (F (A,B,C) 0 (x,none,some (select B b),some (select C c)))
         (F (A,B,C) 1 (x,some (select A a),none,some (select C c)))
         (F (A,B,C) 2 (x,some (select A a),some (select B b),none)) *
           (if quartic N (shift (threePools N) x (select A a) (select B b) (select C c)) = v
             then 1 else -1)) := by
  let V := (A,B,C)
  let g (x : W N) (d : Directions N t) :=
    network (F V 0 (x,none,some d.2.1,some d.2.2)) (F V 1 (x,some d.1,none,some d.2.2))
      (F V 2 (x,some d.1,some d.2.1,none)) *
        (if quartic N (center x d) = v then 1 else -1)
  trans avg fun x ↦ avg fun d ↦ g x (draws V d)
  · unfold signed
    rw [avg_swap,avg_swap (fun x d ↦ g x (draws V d))]
    refine avg_congr fun a ↦ ?_
    let d := draws V a
    let f := fun x ↦ contract (F V) x d * (if quartic N x = v then 1 else -1)
    refine Eq.trans (Family.Pools.avg_ext (g:=f) fun _ ↦ rfl)
      ((shift_permutation (threePools N) d.1 d.2.1 d.2.2 f).trans ?_)
    refine Family.Pools.avg_ext fun x ↦ ?_
    change contract (F V) (center x d) d * (if quartic N (center x d) = v then 1 else -1) = g x d
    simp [contract,missing,center_twice,g]
  simp_rw [avg_pair]
  rfl

variable (hf : ∀ V i z, energy (F V i z) ≤ 1)

include hf in

/-- Keep the first two tables fixed and average the last table together with the input. -/
theorem prefix_tables (hk : 0 < k) (hn : 5 ≤ N) (ht : 0 < t) (tn : 4*t ≤ N/5)
    {m : ℝ} (mp : 0 ≤ m) (row : allowance (N/5) k (4*t) ≤ (m^2)^2) (v : Bool)
    (A : Table N k t) (B : Table N k (2*t)) :
    let w := threePools N
    2*m * (avg fun C ↦ signed F v (A,B,C))^2 ≤
      2*m * collision (w 0) A + collision (w 1) B + 2*m^2 := by
  intro w
  have : Nonempty (Fin (N/5)) := ⟨⟨0,by omega⟩⟩
  have : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  have h := empirical_tensor
    (X:=Table N k (4*t) × W N)
    (fun z a c ↦ F (A,B,z.1) 1 (z.2,some (select A a),none,some (select z.1 c)))
    (fun z a b ↦ F (A,B,z.1) 2 (z.2,some (select A a),some (select B b),none))
    (fun z a b c ↦ if quartic N (shift w z.2 (select A a) (select B b) (select z.1 c)) = v
      then 1 else -1)
    (fun a d ↦ direction (w 0) (select A a) = direction (w 0) (select A d))
    (fun b e ↦ direction (w 1) (select B b) = direction (w 1) (select B e))
    (fun _ _ _ ↦ hf ..) (fun _ _ _ ↦ hf ..) (by intros; split <;> norm_num) mp
    (fun a d b e p q ↦ by
      rw [avg_pair]
      exact (list_corners (s:=t) (t:=2*t) hk hn (by omega) tn (by omega) (by omega) v
        (select A a) (select A d) (select B b) (select B e) p q).trans row)
    (fun z b c ↦ F (A,B,z.1) 0 (z.2,none,some (select B b),some (select z.1 c)))
    (fun _ _ _ ↦ hf ..)
  rw [avg_pair] at h
  simp_rw [translated]
  exact h

include hf in

/-- The two collision probabilities and the squared row mean cost at most r², r⁴ and r⁸
on average over the public lists. A particular list can have a much larger collision rate. -/
theorem mean_contraction (hk : 0 < k) (hn : 5 ≤ N) (ht : 0 < t) (tn : 4*t ≤ N/5)
    {r : ℝ} (rp : 0 < r)
    (a : allowance (N/5) k t ≤ r^2)
    (b : allowance (N/5) k (2*t) ≤ (r^2)^2)
    (row : allowance (N/5) k (4*t) ≤ ((r^2)^2)^2) (v : Bool) :
    avg (signed F v) ≤ 2*r := by
  have np : 0 < N/5 := by omega
  have : Nonempty (Fin (N/5)) := ⟨⟨0,np⟩⟩
  have : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  let w := threePools N
  have pa : avg (collision (w 0) (k:=k) (t:=t)) ≤ r^2 :=
    (list_collision (w 0) ht np hk).trans a
  have pb : avg (collision (w 1) (k:=k) (t:=2*t)) ≤ (r^2)^2 :=
    (list_collision (w 1) (by omega) np hk).trans b
  have h := avg_mono fun A ↦ avg_mono fun B ↦ prefix_tables F hf hk hn ht tn
    (_root_.sq_nonneg r) row v A B
  simp only [avg_add,avg_const,avg_mul] at h
  have e : (avg (signed F v))^2 ≤
      avg fun A ↦ avg fun B ↦ (avg fun C ↦ signed F v (A,B,C))^2 := by
    simp_rw [avg_pair]
    exact (square_le_avg _).trans (avg_mono fun A ↦ square_le_avg _)
  have eq : (avg (signed F v))^2 ≤ (2*r)^2 := by
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2*r^2)
    refine (mul_le_mul_of_nonneg_left e (by positivity)).trans (h.trans ?_)
    nlinarith only [mul_le_mul_of_nonneg_left pa (by positivity : 0 ≤ 2*r^2),pb,
      _root_.sq_nonneg (r^2)]
  nlinarith only [eq,rp]

end

/-! ## Applying the error budget

The moment estimate for unrestricted addresses has loss 190 per unit of t. Replacing
log(n/t) by j costs at most 5 and the empirical second moment adds at most 2, giving 197.
The sign comparison, exceptional inputs and restriction to B fit within another 9.
There are 14t draws. Allowing one bit per draw for avoiding the certified positions raises
206 to 220. Moving letters of even multiplicity uses one more bit per draw and gives 234.
-/

section

/-- A list of length at least exp(j) preserves the exponential rate up to an absolute constant. -/
theorem list_scale {l : ℕ} (hn : 5 ≤ N) (hd : D ≤ N) (ht : 0 < t)
    (js : (t:ℝ)*exp j ≤ 2*D) (hk : exp j ≤ k) (lp : 0 < l) (hl : l ≤ 4) :
    allowance (N/5) k (l*t) ≤ (exp (-(t:ℝ)*(j-197)) ^ 2)^l := by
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

  have a := scaled_moment (t:=t) (by omega : 0 < N/5) ht lp hl
  have le : scaleLoss (N/5) t ≤ exp (-(t:ℝ)*(j-195)) := by
    rw [scaleLoss,exp_le_exp]
    nlinarith only [lj,tp']
  have h := a.trans (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (exp_pos _).le le 2) l)
  have pos : (0:ℝ) < k := (exp_pos j).trans_le hk
  have z : (1/(k:ℝ))^(2*(l*t)) ≤ (exp (-(t:ℝ)*(j-195)) ^ 2)^l := by
    refine (pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le (exp_pos _) hk) _).trans ?_
    rw [one_div,← exp_neg,← exp_nat_mul,← exp_nat_mul,← exp_nat_mul,exp_le_exp]
    push_cast
    nlinarith [show (0:ℝ) ≤ l*t by positivity]
  unfold allowance
  refine (mul_le_mul_of_nonneg_left (add_le_add z h) (by positivity)).trans ?_
  rw [← two_mul,← mul_assoc]
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow,log_exp,log_pow,log_pow,log_exp]
  push_cast
  have one : (1:ℝ) ≤ l*t := by exact_mod_cast Nat.mul_pos lp ht
  have small : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  nlinarith only [one,small,mul_le_mul_of_nonneg_left small (by positivity : (0:ℝ) ≤ l*t)]

open Rectangles Rectangles.Slots

/-- The tests may depend arbitrarily on all the proposed addresses before any choice is made. -/
theorem listed_assignment {U : Type} [Fintype U] (F : Tables N k t → Fin p → Test N t U)
    (splice : ∀ V x d, (∀ h, 0 < Slots.score (F V h) x d) → G.Short T x)
    (hn : 5 ≤ N) (hd : D ≤ N) (ht : 0 < t) (hj : 8 ≤ j) (hk : exp j ≤ k)
    (js : (t:ℝ) * exp j ≤ 2*D) (ne : B.Nonempty) (cap : deficit N B.card ≤ t)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D)) :
    (∑ x ∈ B, avg fun y : Tables N k t × Choices k t ↦ ∏ h,
        Slots.score (F y.1 h) x (draws y.1 y.2)) ≤ B.card * exp (-(t:ℝ) * (j-206)) := by
  have kp : 0 < k := by exact_mod_cast ((exp_pos _).trans_le hk)
  have : Nonempty (Fin (N/5)) := ⟨⟨0,by omega⟩⟩
  have : Nonempty (Fin k) := ⟨⟨0,kp⟩⟩
  obtain ⟨tn,bd⟩ := joint_scale hn hd ht hj js
  let K := fun V ↦ tensor (fun h ↦ (F V h).entry)
  have unit : ∀ V i z, energy (K V i z) ≤ 1 := fun V ↦ tensor_unit _ fun h ↦ (F V h).norm
  let f := fun x (y : Tables N k t × Choices k t) ↦ ∏ h, Slots.score (F y.1 h) x (draws y.1 y.2)
  have eq : ∀ x y, f x y = contract (K y.1) x (draws y.1 y.2) :=
    fun x y ↦ tensor_contract _ x _
  have uu : ∀ x d, 0 ≤ f x d ∧ f x d ≤ 1 := by
    intro x y
    refine ⟨prod_nonneg (fun h _ ↦ (F y.1 h).positive x _),?_⟩
    rw [eq]
    exact network_le (unit ..) (unit ..) (unit ..)
  have ok : ∀ x d, 0 < f x d → G.Short T x := by
    intro x y pos
    refine splice y.1 x (draws y.1 y.2) fun h ↦ ((F y.1 h).positive x _).lt_of_ne fun h0 ↦ ?_
    exact pos.ne' (prod_eq_zero (mem_univ h) h0.symm)
  have raw := mean_signed B f uu (fun x ↦ quartic N x = b)
    (fun x ↦ G.Short T x ∧ quartic N x ≠ b) (fun x d pos bad ↦ ⟨ok x d pos,bad⟩)
  have est : (∑ x ∈ B, avg (f x)) / (Fintype.card (W N):ℝ) ≤
      2 * exp (-(t:ℝ)*(j-197)) + 2 * exp (-((D:ℝ)*log 2)) := by
    refine raw.trans (add_le_add ?_
      (mul_le_mul_of_nonneg_left (deadline_error _ err) (by norm_num)))
    have a := list_scale (l:=1) hn hd ht js hk (by decide) (by decide)
    rw [one_mul,pow_one] at a
    have c := list_scale (l:=4) hn hd ht js hk (by decide) (by decide)
    rw [show 4 = 2*2 by rfl,pow_mul _ 2 2] at c
    have r := mean_contraction K unit kp hn ht tn (exp_pos _) a
      (list_scale hn hd ht js hk (by decide) (by decide)) c b
    simp_rw [eq,avg_pair (A:=Tables N k t) (B:=Choices k t)]
    rw [avg_swap]
    refine le_trans (le_of_eq ?_) r
    unfold signed
    congr!
  have pos : (0:ℝ) < B.card := by exact_mod_cast ne.card_pos
  apply (div_le_div_iff_of_pos_right (show 0 < (Fintype.card (W N):ℝ) by positivity)).mp
  have high : exp (-(t:ℝ)*(j-195)) ≤ exp (-(t:ℝ)*(j-197)) := by
    rw [exp_le_exp]
    linarith
  have upper : 2 * exp (-(t:ℝ)*(j-197)) + 2 * exp (-((D:ℝ)*log 2)) ≤
      exp (log 8 + -(t:ℝ)*(j-197)) := by
    rw [exp_add,exp_log (by norm_num)]
    unfold scaleLoss at *
    linarith only [bd,high,exp_pos (-(t:ℝ)*(log (((N/5:ℕ):ℝ)/t) - 190))]
  refine (est.trans upper).trans ?_
  rw [← div_mul_eq_mul_div, ← exp_log (div_pos pos (by positivity)),← exp_add,exp_le_exp,
    log_div pos.ne' (by positivity)]
  have d := mul_le_mul_of_nonneg_right cap (show (0:ℝ) ≤ log 2 by linarith [half_log_two])
  rw [deficit_nat] at d
  have l := mul_le_mul_of_nonneg_left
    (show log 2 ≤ 1 by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
    (Nat.cast_nonneg (α:=ℝ) t)
  linarith only [d,l,show (1:ℝ) ≤ t by exact_mod_cast ht,
    log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)]

end

/-! ## How many tables miss a given set? -/

section

/-- The entries not chosen by the walk must avoid a prescribed set of sites. -/
def outside (w : Fin n ↪ Fin N) (V : Finset (Fin N)) :=
  univ.filter fun a ↦ w a ∉ V

/-- At most one entry per site is excluded. -/
theorem outside_size (w : Fin n ↪ Fin N) (V : Finset (Fin N)) :
    n ≤ (outside w V).card + V.card := by
  let U := univ.filter fun a ↦ w a ∈ V
  have a : U.card ≤ V.card := card_le_card_of_injOn w
    (fun _ h ↦ (mem_filter.mp h).2) w.injective.injOn
  have e : U.card + (outside w V).card = n := by
    simpa [U,outside] using card_filter_add_card_filter_not (s:=univ) (fun a ↦ w a ∈ V)
  omega

/-- Fix one of the entries and choose all the others from a given set. -/
def fixedRow (A : Finset (Fin n)) (a : Fin k) (v : Fin n) :=
  Fintype.piFinset fun j : Fin k ↦ if j = a then {v} else A

/-- Counting the other entries does not require the chosen value to avoid the set. -/
theorem fixed_row_count (A : Finset (Fin n)) (a : Fin k) (v : Fin n) :
    A.card ^ k ≤ (fixedRow A a v).card * n := by
  rw [fixedRow,Fintype.card_piFinset]
  trans ∏ j : Fin k, (if j = a then ({v}:Finset (Fin n)) else A).card *
      (if j = a then n else 1)
  · have one : A.card ≤ n := by simpa using card_le_univ A
    rw [show A.card^k = ∏ _ : Fin k, A.card by simp]
    refine prod_le_prod fun i _ ↦ ?_
    split <;> simp [one]
  rw [prod_mul_distrib]
  simp

/-- At density at most 1/(2k), avoiding the set with k fresh draws costs at most one bit. -/
theorem outside_power (w : Fin n ↪ Fin N) {V : Finset (Fin N)} (np : 0 < n)
    (small : 2*k*V.card ≤ n) : n^k ≤ 2*(outside w V).card^k := by
  let r := (outside w V).card
  have hp : (0:ℝ) < n := by positivity
  have pr : (0:ℝ) ≤ r := by positivity
  have a := one_add_mul_le_pow (a:=(r:ℝ)/n - 1) (by
    linarith [show 0 ≤ (r:ℝ)/n by positivity]) k
  rw [show 1 + ((r:ℝ)/n - 1) = r/n by ring,div_pow] at a
  have b : (1:ℝ)/2 ≤ 1 + (k:ℝ)*(r/n - 1) := by
    have z : (n:ℝ) ≤ r + V.card := by exact_mod_cast outside_size w V
    have e : 2*(k:ℝ)*V.card ≤ n := by exact_mod_cast small
    field_simp
    nlinarith only [e,mul_le_mul_of_nonneg_left z (by positivity : (0:ℝ) ≤ k)]
  have d := (div_le_div_iff₀ (by norm_num : (0:ℝ)<2) (by positivity)).mp (b.trans a)
  rw [one_mul,mul_comm] at d
  exact_mod_cast d

/-- Each selected entry is prescribed and all other entries must miss V. -/
def prescribed (w : Fin n ↪ Fin N) (V : Finset (Fin N)) (a : Fin s → Fin k) (d : Fin s → Fin n) :=
  Fintype.piFinset fun i ↦ fixedRow (outside w V) (a i) (d i)

/-- Table count relative to the probability of the prescribed string under uniform sampling. -/
theorem prescribed_count (w : Fin n ↪ Fin N) {V : Finset (Fin N)} (np : 0 < n)
    (small : 2*k*V.card ≤ n) (a : Fin s → Fin k) (d : Fin s → Fin n) :
    Fintype.card (Rows (Fin n) (Fin k) s) ≤
      2^s * n^s * (prescribed w V a d).card := by
  simp only [Rows,Fintype.card_fun,Fintype.card_fin,prescribed,Fintype.card_piFinset]
  have h (i : Fin s) : n^k ≤ 2*n*(fixedRow (outside w V) (a i) (d i)).card := by
    refine (outside_power w np small).trans ?_
    rw [mul_assoc, mul_comm n]
    exact Nat.mul_le_mul_left _ (fixed_row_count _ _ _)
  simpa only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,mul_pow] using
    prod_le_prod (s:=univ) (fun i _ ↦ h i)

/-- The fixed column recovers the specified draw. -/
theorem prescribed_draw {w : Fin n ↪ Fin N} {V : Finset (Fin N)} {a : Fin s → Fin k}
    {d : Fin s → Fin n} {A : Rows (Fin n) (Fin k) s} (ok : A ∈ prescribed w V a d) :
    select A a = d := by
  funext i
  have q := Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp ok i) (a i)
  simpa [select] using q

/-- If the fixed values avoid the set as well, every proposed site is outside it. -/
theorem prescribed_avoids {w : Fin n ↪ Fin N} {V : Finset (Fin N)} {a : Fin s → Fin k}
    {d : Fin s → Fin n} {A : Rows (Fin n) (Fin k) s} (ok : A ∈ prescribed w V a d)
    (away : ∀ i, w (d i) ∉ V) (i : Fin s) (j : Fin k) : w (A i j) ∉ V := by
  have q := Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp ok i) j
  split at q
  · rw [mem_singleton.mp q]
    exact away i
  exact (mem_filter.mp q).2

end

/-! ## Returning to the original draws -/

section

open Rectangles Rectangles.Slots

/-- All sites proposed in one pool, including repetitions. -/
def proposedSites (w : Fin n ↪ Fin N) (A : Rows (Fin n) (Fin k) s) :=
  univ.filter fun v ↦ ∃ i j, w (A i j) = v

/-- Hide all sites on all three public tables. -/
def mask (A : Tables N k t) :=
  proposedSites (threePools N 0) A.1 ∪
    (proposedSites (threePools N 1) A.2.1 ∪ proposedSites (threePools N 2) A.2.2)

/-- All changes are among the publicly listed sites. -/
theorem masked (A : Tables N k t) (a : Choices k t) (x : W N) :
    displaced x (draws A a) ⊆ mask A := by
  intro v hv
  obtain ⟨i,hi⟩ := (mem_filter.mp hv).2
  simp only [mask,proposedSites,mem_union,mem_filter,mem_univ,true_and]
  fin_cases i
  · obtain ⟨j,h⟩ := visited (threePools N 0) (select A.1 a.1) (x:=x) hi
    exact Or.inl ⟨j,a.1 j,h⟩
  · obtain ⟨j,h⟩ := visited (threePools N 1) (select A.2.1 a.2.1) (x:=x) hi
    exact Or.inr (Or.inl ⟨j,a.2.1 j,h⟩)
  · obtain ⟨j,h⟩ := visited (threePools N 2) (select A.2.2 a.2.2) (x:=x) hi
    exact Or.inr (Or.inr ⟨j,a.2.2 j,h⟩)

/-- The three fixed strings never visit the specified sites, even an even number of times. -/
def avoids (V : Finset (Fin N)) (d : Directions N t) :=
  (∀ i, threePools N 0 (d.1 i) ∉ V) ∧
    (∀ i, threePools N 1 (d.2.1 i) ∉ V) ∧ (∀ i, threePools N 2 (d.2.2 i) ∉ V)

/-- Product of the three sets of admissible tables. -/
def compatible (V : Finset (Fin N)) (a : Choices k t) (d : Directions N t) :
    Finset (Tables N k t) :=
  prescribed (threePools N 0) V a.1 d.1 ×ˢ
    (prescribed (threePools N 1) V a.2.1 d.2.1 ×ˢ prescribed (threePools N 2) V a.2.2 d.2.2)

variable {V : Finset (Fin N)} {a : Choices k t} {d : Directions N t} {A : Tables N k t}

/-- The conditional fraction of compatible tables is at least two to the negative total length. -/
theorem compatible_count (np : 0 < N/5) (small : 2*k*V.card ≤ N/5)
    (a : Choices k t) (d : Directions N t) :
    Fintype.card (Tables N k t) ≤
      2^(14*t) * Fintype.card (Directions N t) * (compatible V a d).card := by
  have h0 := prescribed_count (threePools N 0) np small a.1 d.1
  have h1 := prescribed_count (threePools N 1) np small a.2.1 d.2.1
  have h2 := prescribed_count (threePools N 2) np small a.2.2 d.2.2
  rw [show 14*t=2*t+(2*(2*t)+2*(4*t)) by omega,pow_add,pow_add]
  simp only [Rows,Fintype.card_fun,Fintype.card_fin] at h0 h1 h2
  simp only [Tables,Table,Directions,Fintype.card_prod,compatible,card_product,Fintype.card_fun,
    Fintype.card_fin]
  refine (Nat.mul_le_mul h0 (Nat.mul_le_mul h1 h2)).trans_eq ?_
  ring

/-- Every compatible table produces the prescribed strings. -/
theorem compatible_draws (h : A ∈ compatible V a d) : draws A a = d := by
  obtain ⟨u,e⟩ := mem_product.mp h
  obtain ⟨v,w⟩ := mem_product.mp e
  rw [draws,prescribed_draw u,prescribed_draw v,prescribed_draw w]

/-- An avoided certificate remains outside the public mask. -/
theorem compatible_mask (h : A ∈ compatible V a d) (avoided : avoids V d) : mask A ⊆ Vᶜ := by
  obtain ⟨u,e⟩ := mem_product.mp h
  obtain ⟨v,w⟩ := mem_product.mp e
  intro i hi
  simp only [mask,proposedSites,mem_union,mem_filter,mem_univ,true_and] at hi
  rcases hi with ⟨l,j,rfl⟩|⟨l,j,rfl⟩|⟨l,j,rfl⟩
  · exact mem_compl.mpr (prescribed_avoids u avoided.1 l j)
  · exact mem_compl.mpr (prescribed_avoids v avoided.2.1 l j)
  exact mem_compl.mpr (prescribed_avoids w avoided.2.2 l j)

/-- A lower bound on every compatible table costs a factor two per row on the original law.
The set to be avoided may depend on the entire tuple of draws. -/
theorem table_transfer (np : 0 < N/5) (kp : 0 < k) (event : Directions N t → Prop)
    [DecidablePred event] (score : Tables N k t → Directions N t → ℝ) (nn : ∀ V d, 0 ≤ score V d)
    (r : Directions N t → ℝ) (rp : ∀ d, 0 ≤ r d)
    (cost : ∀ d, event d → ∃ V : Finset (Fin N), 2*k*V.card ≤ N/5 ∧
      ∀ a : Choices k t, ∀ A ∈ compatible V a d, r d ≤ score A d) :
    (avg fun d ↦ r d * (if event d then (1:ℝ) else 0)) ≤
      2^(14*t) * avg fun y : Tables N k t × Choices k t ↦ score y.1 (draws y.1 y.2) := by
  have : Nonempty (Fin (N/5)) := ⟨⟨0,np⟩⟩
  have : Nonempty (Fin k) := ⟨⟨0,kp⟩⟩
  conv_rhs => rw [avg_pair,avg_swap,← avg_mul]
  rw [← avg_const (A:=Choices k t)
    ((avg fun d ↦ r d * (if event d then (1:ℝ) else 0)))]
  refine avg_mono fun a ↦ ?_
  let g := fun A ↦ score A (draws A a)
  rw [avg_eq, avg_eq,← mul_div_assoc,div_le_div_iff₀ (by positivity)
    (by positivity),sum_mul,← sum_fiberwise univ (fun A ↦ draws A a) g,
    mul_sum,sum_mul]
  refine sum_le_sum fun d _ ↦ ?_
  let O := univ.filter fun A ↦ draws A a = d
  have bnd : ∀ A ∈ O, 0 ≤ g A := fun _ _ ↦ nn _ _
  split
  · next hd =>
    obtain ⟨V,small,ok⟩ := cost d hd
    have inc : compatible V a d ⊆ O := fun A h ↦ mem_filter.mpr ⟨mem_univ _,compatible_draws h⟩
    have add : (compatible V a d).card * r d ≤ ∑ A ∈ O, g A := by
      rw [← nsmul_eq_mul,← sum_const]
      refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg inc fun i hi _ ↦ bnd i hi)
      intro A ha
      simp only [g,compatible_draws ha]
      exact ok a A ha
    have qty : (Fintype.card (Tables N k t):ℝ) ≤ 2^(14*t) *
        Fintype.card (Directions N t) * (compatible V a d).card := by
      exact_mod_cast compatible_count np small a d
    refine (mul_le_mul_of_nonneg_left qty (mul_nonneg (rp d) zero_le_one)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left add (by positivity))
      (Nat.cast_nonneg (α:=ℝ) (Fintype.card (Directions N t))))
    exact le_of_eq (by ring)
  rw [mul_zero,zero_mul]
  exact mul_nonneg (mul_nonneg (by positivity) (sum_nonneg bnd)) (by positivity)

end

/-! ## Restoring reachability on omitted slots -/

section

open Rectangles Rectangles.Slots

/-- Sum the test bound over choices of a pair in each slot. -/
theorem aggregate_estimate (F : Tables N k t → ℕ → Fin 3 → Pair N t (W N))
    (P : Partition G L T p)
    (cert : ∀ V, certified (F V) G G.source P.lengths P.endpoints)
    (hn : 5 ≤ N) (hd : D ≤ N) (ht : 0 < t) (hj : 8 ≤ j) (hk : exp j ≤ k)
    (js : (t:ℝ) * exp j ≤ 2*D) (ne : B.Nonempty) (cap : deficit N B.card ≤ t)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D)) :
    (∑ x ∈ B, avg fun y : Tables N k t × Choices k t ↦
        aggregate (F y.1) p x (draws y.1 y.2)) ≤
        (3:ℝ)^p * (B.card * exp (-(t:ℝ) * (j-206))) := by
  have ok (a : Fin p → Fin 3) (V : Tables N k t) (x : W N) (d : Directions N t)
      (obs : ∀ l : Fin p, 0 < Slots.score (test (F V) l (a l)) x d) : G.Short T x := by
    have h (i : ℕ) (hi : i < P.lengths.length) : ∃ j, 0 < overlap (F V i j) j x d := by
      let l : Fin p := ⟨i,hi.trans_eq P.length⟩
      have a' := obs l
      change 0 < contract (localMatrix (F V i (a l)) (a l)) x d at a'
      rw [as_test] at a'
      exact ⟨a l,a'⟩
    rw [← P.budget]
    exact slots_walk (F V) (cert V) x d h
  have upper := sum_le_sum (s:=univ) fun (a : Fin p → Fin 3) _ ↦ listed_assignment
    (fun V l ↦ test (F V) l (a l)) (ok a) hn hd ht hj hk js ne cap err
  have eq (V : Tables N k t) (l : Fin p) (i : Fin 3) (x : W N) (d : Directions N t) :
      Slots.score (test (F V) l i) x d = overlap (F V l i) i x d := as_test _ _ _ _
  simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_pow,Nat.cast_ofNat,eq] at upper
  refine le_trans (le_of_eq ?_) upper
  rw [sum_comm (s:=univ) (t:=B)]
  refine sum_congr rfl fun x _ ↦ ?_
  unfold aggregate
  simp_rw [avg_eq,← sum_div]
  rw [sum_comm]

variable (P : Partition G L T p) (F : ℕ → Fin 3 → Pair N t (W N))

/-- The sites may be specified after all three strings are known. -/
def reducibleSlots (R : Finset (Fin p)) (k : ℕ) (u : ℝ) (x : W N) (d : Directions N t) :=
  partialScore F R u x d ∧ ∃ V, 2*k*V.card ≤ N/5 ∧ avoids V d ∧ fills Vᶜ R P x

/-- On each original input the loss for completing all omitted slots is at most one bit per draw. -/
theorem fiber_transfer (np : 0 < N/5) (kp : 0 < k) (R : Finset (Fin p))
    (u : ℝ) (x : W N) :
    exp (-u) * (avg fun d ↦ if reducibleSlots P F R k u x d then (1:ℝ) else 0) ≤
      2^(14*t) * avg fun y : Tables N k t × Choices k t ↦
        aggregate (replaceByFiber F (mask y.1) R (passage P)) p x (draws y.1 y.2) := by
  rw [← avg_mul]
  refine table_transfer np kp (reducibleSlots P F R k u x)
    (fun A ↦ aggregate (replaceByFiber F (mask A) R (passage P)) p x)
    (fun _ _ ↦ aggregate_nonneg _ _ _ _) (fun _ ↦ exp (-u)) (fun _ ↦ (exp_pos _).le) ?_
  rintro d ⟨⟨a,ha⟩,V,small,away,all⟩
  refine ⟨V,small,?_⟩
  intro z A good
  have sub : displaced x d ⊆ mask A := by
    have h := masked A z x
    rwa [compatible_draws good] at h
  have large : fills (mask A) R P x := by
    intro j hj
    obtain ⟨i,hi⟩ := all j hj
    exact ⟨i,complete_mono (inter_subset_inter (compatible_mask good away) (Subset.refl _)) hi⟩
  obtain ⟨b,hb⟩ := filled_product F (mask A) R P sub large a
  rw [hb] at ha
  refine ha.trans ?_
  exact single_le_sum (f:=fun b : Fin p → Fin 3 ↦
    ∏ j : Fin p, overlap (replaceByFiber F (mask A) R (passage P) j (b j)) (b j) x d)
    (fun _ _ ↦ prod_nonneg fun _ _ ↦ value_nonneg _ _ _ _) (mem_univ b)

/-- A fixed set of omissions, before conditioning the draws to be free. -/
theorem fixed_omissions (R : Finset (Fin p))
    (cert : certified F G G.source P.lengths P.endpoints)
    (hn : 5 ≤ N) (hd : D ≤ N) (ht : 0 < t) (hj : 8 ≤ j) (hk : exp j ≤ k)
    (js : (t:ℝ) * exp j ≤ 2*D) (ne : B.Nonempty) (cap : deficit N B.card ≤ t)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D)) (u : ℝ) :
    probability B (reducibleSlots P F R k u) ≤ (3:ℝ)^p * exp (u-t*(j-220)) := by
  let H := fun A : Tables N k t ↦ replaceByFiber F (mask A) R (passage P)
  have upper := aggregate_estimate H P (fun A ↦ fiber_certified _ _ _ (fun _ _ _ h ↦ h) cert)
    hn hd ht hj hk js ne cap err
  have kp : 0 < k := by exact_mod_cast (exp_pos _).trans_le hk
  have all := sum_le_sum (s:=B) fun x _ ↦ fiber_transfer P F (by omega) kp R u x
  rw [← mul_sum,← mul_sum] at all
  have bpos : (0:ℝ) < B.card := by exact_mod_cast ne.card_pos
  have pay : (2:ℝ)^(14*t) ≤ exp (14*t) := by
    have l : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
    simpa [← exp_nat_mul] using pow_le_pow_left₀ (by norm_num) l (14*t)
  rw [probability,div_le_iff₀ bpos]
  apply (mul_le_mul_iff_right₀ (exp_pos (-u))).mp
  refine all.trans ((mul_le_mul_of_nonneg_left upper (by positivity)).trans ?_)
  refine (mul_le_mul_of_nonneg_right pay (by positivity)).trans_eq ?_
  rw [show u-t*(j-220) = u+(14*t+ -(t:ℝ)*(j-206)) by ring,exp_add,exp_add,exp_neg]
  field_simp

end

/-! ## Letters of even multiplicity -/

section

open Rectangles Rectangles.Slots

/-- Letters of even multiplicity may be reassigned without changing the displacement. -/
theorem redirect (w : Fin n ↪ Fin N) (x : W N) (d : Fin s → Fin n) (f : Fin n → Fin n)
    (fixed : ∀ i, move w d x (w i) ≠ x (w i) → f i = i) :
    move w (f ∘ d) x = move w d x := by
  have formula (u : Fin s → Fin n) (z : Bits (Fin n)) :
      walsh (direction w u) z = ∏ i, parity (z (u i)) := by
    have h := move_product w (fun x ↦ walsh (x ∘ w) z) (fun _ i ↦ parity (z i))
      (fun i y ↦ by rw [pull_flip,walsh_shift]) (fun _ _ ↦ rfl) (fun _ ↦ false) u
    have a : walsh ((fun _ : Fin N ↦ false) ∘ w) z = 1 := by simp [walsh,parity]
    rw [a,one_mul] at h
    exact h
  have freq (z : Bits (Fin n)) : walsh (direction w (f ∘ d)) z = walsh (direction w d) z := by
    trans walsh (direction w d) (z ∘ f)
    · rw [formula,formula]; rfl
    unfold walsh
    refine prod_congr rfl fun i _ ↦ ?_
    by_cases h : move w d x (w i) = x (w i)
    · rw [displacement] at h
      have q : direction w d i = false := by
        unfold direction
        simp only [Function.comp_apply]
        cases he : x (w i) <;> simp [he] at h <;> exact h
      simp [q]
    simp [fixed i h]
  have same : direction w (f ∘ d) = direction w d := by
    have h := walsh_pair (direction w (f ∘ d)) (direction w d)
    by_contra ne
    simp [freq,← pow_two,walsh_sq,avg_const,ne] at h
  funext j
  by_cases r : ∃ i, w i = j
  · obtain ⟨i,rfl⟩ := r
    rw [displacement,displacement w d x]
    exact congrArg (fun b ↦ x (w i) ^^ b) (congrFun same i)
  push Not at r
  exact (unchanged_off_pool _ _ _ _ r).trans (unchanged_off_pool _ _ _ _ r).symm

/-- Send forbidden letters injectively to allowed ones. One bit per letter decodes the map. -/
theorem fold_alphabet (w : Fin n ↪ Fin N) (V : Finset (Fin N)) (small : 2*V.card ≤ n) :
    ∃ f : Fin n → Fin n, (∀ i, w (f i) ∉ V) ∧ (∀ i, w i ∉ V → f i = i) ∧
      ∀ i j, f i = f j → decide (w i ∈ V) = decide (w j ∈ V) → i = j := by
  let A := univ.filter fun i ↦ w i ∈ V
  let B := outside w V
  have u : A.card ≤ V.card := card_le_card_of_injOn w (fun _ h ↦ (mem_filter.mp h).2)
    w.injective.injOn
  have h : n ≤ B.card + V.card := outside_size w V
  have card : Fintype.card A ≤ Fintype.card B := by
    simp only [Fintype.card_coe]
    omega
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le card
  let f (i : Fin n) := if hi : i ∈ A then (g ⟨i,hi⟩).val else i
  have stay (i) (r : w i ∉ V) : f i = i := by simp [f,A,r]
  refine ⟨f,?_,stay,?_⟩
  · intro i
    by_cases r : w i ∈ V
    · have hi : i ∈ A := mem_filter.mpr ⟨mem_univ _,r⟩
      rw [show f i = (g ⟨i,hi⟩).val from dite_eq_left hi]
      exact (mem_filter.mp (g ⟨i,hi⟩).property).2
    rwa [stay i r]
  intro i j e eq
  by_cases r : w i ∈ V
  · have s : w j ∈ V := by simpa [r] using eq.symm
    have a : i ∈ A := mem_filter.mpr ⟨mem_univ _,r⟩
    have b : j ∈ A := mem_filter.mpr ⟨mem_univ _,s⟩
    have gh : g ⟨i,a⟩ = g ⟨j,b⟩ := Subtype.ext (by simpa [f,a,b] using e)
    exact congrArg Subtype.val (g.injective gh)
  have s : w j ∉ V := by simpa [r] using eq.symm
  rwa [stay i r,stay j s] at e

/-- Store exactly one bit at each occurrence, including repetitions. -/
abbrev Flags (t : ℕ) := Bits (Fin (2*t)) × Bits (Fin (2*(2*t))) × Bits (Fin (2*(4*t)))

/-- Moving even visits preserves the three perturbed inputs. The strings may change. -/
theorem avoid_sites (x : W N) (V : Finset (Fin N)) (small : 2*V.card ≤ N/5) (t : ℕ) :
    ∃ g : Directions N t → Directions N t × Flags t, Function.Injective g ∧
      ∀ d, Disjoint (displaced x d) V →
        avoids V (g d).1 ∧ observations x (g d).1 = observations x d := by
  choose f away stay dec using fun i : Fin 3 ↦ fold_alphabet (threePools N i) V small
  let tag (i : Fin 3) (l : Fin (N/5)) := decide (threePools N i l ∈ V)
  let g (d : Directions N t) : Directions N t × Flags t :=
    ((f 0 ∘ d.1, f 1 ∘ d.2.1, f 2 ∘ d.2.2),
      (tag 0 ∘ d.1, tag 1 ∘ d.2.1, tag 2 ∘ d.2.2))
  refine ⟨g,?_,?_⟩
  · intro d e eq
    simp only [g,Prod.mk.injEq] at eq
    exact Prod.ext (funext fun i ↦ dec 0 _ _ (congrFun eq.1.1 i) (congrFun eq.2.1 i))
      (Prod.ext (funext fun i ↦ dec 1 _ _ (congrFun eq.1.2.1 i) (congrFun eq.2.2.1 i))
        (funext fun i ↦ dec 2 _ _ (congrFun eq.1.2.2 i) (congrFun eq.2.2.2 i)))
  intro d dis
  have fix (i : Fin 3) (l : Fin (N/5))
      (ne : observations x d i (threePools N i l) ≠ x (threePools N i l)) : f i l = l :=
    stay i l (disjoint_left.mp dis (mem_filter.mpr ⟨mem_univ _,i,ne⟩))
  refine ⟨⟨fun _ ↦ away _ _,fun _ ↦ away _ _,fun _ ↦ away _ _⟩,?_⟩
  funext i
  fin_cases i
  · exact redirect _ x d.1 _ (fix 0)
  · exact redirect _ x d.2.1 _ (fix 1)
  exact redirect _ x d.2.2 _ (fix 2)

end

/-! ## Charging a certificate after seeing all three strings -/

section

open Rectangles Rectangles.Slots

variable (P : Partition G L T p) (R : Finset (Fin p))

/-- A certificate may meet a letter subsequently cancelled by another occurrence. -/
def compressible (k : ℕ) (u : ℝ) (x : W N) (d : Directions N t) :=
  partialScore (proposed P.domain P.word t) R u x d ∧
    ∃ V, 2*k*V.card ≤ N/5 ∧ certifies P R V x d

/-- Restricting to a fixed triple of observations permits a common choice of certificate. -/
theorem on_observations (kp : 0 < k) (u : ℝ) (x : W N) (y : Fin 3 → W N) :
    ((univ.filter (compressible P R k u x)).filter
      (fun d : Directions N t ↦ observations x d = y)).card ≤ 2^(14*t) *
    ((univ.filter (reducibleSlots P (proposed P.domain P.word t) R k u x)).filter
      (fun d ↦ observations x d = y)).card := by
  let S := (univ.filter (compressible P R k u x)).filter
    (fun d : Directions N t ↦ observations x d = y)
  let A := (univ.filter (reducibleSlots P (proposed P.domain P.word t) R k u x)).filter
    (fun d ↦ observations x d = y)
  change S.card ≤ 2^(14*t) * A.card
  by_cases h : S.Nonempty
  · obtain ⟨d,hd⟩ := h
    obtain ⟨f,rfl⟩ := mem_filter.mp hd
    obtain ⟨score,V,small,away,fills⟩ := (mem_filter.mp f).2
    have size : 2*V.card ≤ N/5 :=
      le_trans (Nat.mul_le_mul_right _ (by omega : 2 ≤ 2*k)) small
    obtain ⟨g,inj,hg⟩ := avoid_sites x V size t
    have sends : Set.MapsTo g (↑S) (↑(A ×ˢ (univ : Finset (Flags t))) : Set _) := by
      intro e he
      have eq := (mem_filter.mp he).2
      obtain ⟨yes,fix⟩ := hg e (by simpa only [displaced,eq] using away)
      have same := fix.trans eq
      refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_,V,small,yes,fills⟩,
        same⟩,mem_univ _⟩
      simpa only [partialScore,agreement_eq,agreement,same] using score
    refine (card_le_card_of_injOn g sends inj.injOn).trans_eq ?_
    rw [card_product,card_univ,mul_comm]
    have n : Fintype.card (Flags t) = 2^(14*t) := by
      simp only [Flags,Bits,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
        ← pow_add]
      congr 1
      omega
    rw [n]
  rw [show S = ∅ from not_nonempty_iff_eq_empty.mp h]
  exact Nat.zero_le _

/-- Charge the flags under the uniform prior, before any dependence on the free sites. -/
theorem even_repeats (kp : 0 < k) (u : ℝ) :
    probability (t:=t) B (compressible P R k u) ≤
      2^(14*t) * probability B (reducibleSlots P (proposed P.domain P.word t) R k u) := by
  rw [probability,probability,← mul_div_assoc,mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun x _ ↦ ?_) (by positivity)
  rw [avg_eq,avg_eq,← mul_div_assoc,sum_boole,sum_boole]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have h : (univ.filter (compressible (t:=t) P R k u x)).card ≤
      2^(14*t) * (univ.filter (reducibleSlots P (proposed P.domain P.word t) R k u x)).card := by
    have e := sum_le_sum (s:=univ) fun y _ ↦ on_observations (t:=t) P R kp u x y
    rw [← mul_sum,sum_card_fiberwise_eq_card_filter,sum_card_fiberwise_eq_card_filter] at e
    simpa using e
  exact_mod_cast h

/-- Both the slots and the certificate are chosen after the original draws.
The bound is for those draws, with no public information in the event. -/
theorem omission_estimate (c : ℕ → Fin 3)
    (mp : 0 < m) (ok : ∀ x ∈ B, eligible P P.word c m x (x,x,x))
    (hn : 5 ≤ N) (hd : D ≤ N) (ht : 0 < t) (hj : 8 ≤ j) (hk : exp j ≤ k)
    (js : (t:ℝ) * exp j ≤ 2*D) (ne : B.Nonempty) (cap : deficit N B.card ≤ t)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D)) (u : ℝ) :
    conditional B (freeStrings P c t) (fun x d ↦ ∃ R, compressible P R k u x d) ≤
      6^p * exp (u-t*(j-234-14*log (((N/5:ℕ):ℝ)/m))) := by
  let E (R : Finset (Fin p)) := compressible (t:=t) P R k u
  refine (conditional_union (H:=E) _ univ ?_).trans ?_
  · rintro x hx d hd ⟨R,hR⟩
    exact ⟨R,mem_univ _,hR⟩
  have fixed (R : Finset (Fin p)) :
      conditional B (freeStrings P c t) (E R) ≤
      (3:ℝ)^p * exp (u-t*(j-234-14*log (((N/5:ℕ):ℝ)/m))) := by
    refine (sample _ _ hn mp (fun x hx ↦ sequences_card (ok x hx))).trans ?_
    have kp : 0 < k := by exact_mod_cast ((exp_pos _).trans_le hk)
    have h := (even_repeats (t:=t) (B:=B) P R kp u).trans
      (mul_le_mul_of_nonneg_left
        (fixed_omissions P _ R (lists_certified P.nonempty P.valid)
          hn hd ht hj hk js ne cap err u) (by positivity))
    have tax : (2:ℝ)^(14*t) ≤ exp (14*t) := by
      have l : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
      simpa [← exp_nat_mul] using pow_le_pow_left₀ (by norm_num) l (14*t)
    refine (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right tax
      (by positivity))) (exp_pos _).le).trans_eq ?_
    rw [← mul_assoc,mul_comm _ ((3:ℝ)^p * _),mul_assoc,← exp_add,← exp_add];congr 2; ring
  refine (sum_le_sum fun R _ ↦ fixed R).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_finset,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,
    Nat.cast_ofNat,← mul_assoc,← mul_pow]
  norm_num

end

/-! ## The number of small intersections -/

section

open Rectangles Rectangles.Slots

variable (P : Partition G L T p) (c : ℕ → Fin 3)

/-- Rounding the number of proposals upward changes the density cutoff by at most two. -/
theorem rounding {V : Finset (Fin N)} (hj : 0 ≤ j)
    (low : (V.card:ℝ) ≤ ((N/5:ℕ):ℝ)*exp (-j)/4) : 2*⌈exp j⌉₊*V.card ≤ N/5 := by
  have a : (⌈exp j⌉₊:ℝ) ≤ 2*exp j := by
    linarith only [one_le_exp_iff.mpr hj,Nat.ceil_lt_add_one (exp_pos j).le]
  have h : (2:ℝ)*⌈exp j⌉₊*V.card ≤ ((N/5:ℕ):ℝ) := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ) ≤ 2)) low
      (by positivity) (by positivity)).trans_eq ?_
    rw [exp_neg]
    field_simp
    ring
  exact_mod_cast h

/-- An exposed fiber counts toward the price of the retained product. -/
theorem listed_price {v : ℝ} (hv : 0 ≤ v) (hj : 0 ≤ j) {x : W N} {d : Directions N t}
    (small : confined P v (((N/5:ℕ):ℝ)*exp (-j)/4) x d) :
    ∃ R, compressible P R ⌈exp j⌉₊ (p*v) x d := by
  obtain ⟨V,cert,low⟩ := small
  refine ⟨smallOverlap P v x d,?_,V,?_,cert⟩
  · unfold partialScore
    simp_rw [agreement_eq]
    exact retained_product P _ _ hv
  exact rounding hj low

/-- The number of exposed sites is measured on the scale of a whole pool even for small D. -/
theorem exposure_rate
    (pt : p ≤ t) (mp : 0 < m)
    (ok : ∀ x ∈ B, eligible P P.word c m x (x,x,x))
    (hn : 5 ≤ N) (hd : D ≤ N) (ht : 0 < t) (hj : 56 ≤ j)
    (reserve : j/2 ≤ j-234-14*log (((N/5:ℕ):ℝ)/m))
    (js : (t:ℝ) * exp j ≤ 2*D) (ne : B.Nonempty) (cap : deficit N B.card ≤ t)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D))
    {v : ℝ} (hv : 0 ≤ v) (fee : p*v ≤ t*j/4) :
    conditional B (freeStrings P c t) (confined P v (((N/5:ℕ):ℝ)*exp (-j)/4)) ≤
      exp (-(t:ℝ)*j/8) := by
  refine (conditional_le _ (fun x _ d _ ↦ listed_price P hv (by linarith : 0 ≤ j))).trans ?_
  refine (PublicLists.omission_estimate P c mp ok
    hn hd ht (by linarith : 8 ≤ j) (Nat.le_ceil _) js ne cap err _).trans ?_
  have hp : (p:ℝ) ≤ t := by exact_mod_cast pt
  have cost : (6:ℝ)^p ≤ exp (5*t) := by
    have lower : 6 ≤ exp 5 := by linarith only [add_one_le_exp 5]
    exact (pow_le_pow_left₀ (by norm_num) lower p).trans
      (by rw [← exp_nat_mul,exp_le_exp]; linarith)
  refine (mul_le_mul_of_nonneg_right cost (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  linarith only [fee,mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg (α:=ℝ) t),
    mul_le_mul_of_nonneg_left reserve (Nat.cast_nonneg (α:=ℝ) t)]

/-- A small number of slots accounts for few distinct sites even when repeated tests are free. -/
theorem few_visible {K : ℝ} (hn : 5 ≤ N) (pp : 0 < p) (pn : p ≤ N)
    (kp : 1 ≤ K) (time : (T:ℝ) ≤ K*N)
    {x : W N} (R : Finset (Fin p)) (hx : x ∈ P.domain)
    (few : (R.card:ℝ) ≤ p * exp (-j)/(36*(K+1))) :
    ((visibleSites P R c x).card:ℝ) ≤
      ((N/5:ℕ):ℝ) * exp (-j) / 4 := by
  let w := (T+p-1)/p
  have cap : (w:ℝ)*p ≤ (K+1)*N := by
    have base : (w:ℝ)*p ≤ (T:ℝ)+p := by
      exact_mod_cast (Nat.div_mul_le_self (T+p-1) p).trans (Nat.sub_le (T+p) 1)
    linarith only [base,time,show (p:ℝ) ≤ N by exact_mod_cast pn]
  have cost : ((visibleSites P R c x).card:ℝ) ≤ R.card*(w:ℝ) := by
    exact_mod_cast (card_le_card (visible_subset P _ c x)).trans (sites_bound P _ hx)
  have pos : (0:ℝ) < p := by positivity
  have kp' : 0 < K+1 := by linarith
  have scale : (N:ℝ) ≤ 9*((N/5:ℕ):ℝ) := by exact_mod_cast (show N ≤ 9*(N/5) by omega)
  calc
    _ ≤ R.card*(w:ℝ) := cost
    _ ≤ p * exp (-j)/(36*(K+1)) * w := mul_le_mul_of_nonneg_right few (by positivity)
    _ = exp (-j)/(36*(K+1)) * (w*p) := by ring
    _ ≤ exp (-j)/(36*(K+1)) * ((K+1)*N) := mul_le_mul_of_nonneg_left cap (by positivity)
    _ = N * exp (-j)/36 := by field_simp
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right scale (exp_pos (-j)).le]

/-- Failure of one of three simultaneous conclusions, all at the original sample. -/
def sparse (P : Partition G L T p) (c : ℕ → Fin 3) (v K j : ℝ)
    (x : W N) (d : Directions N t) :=
  confined P v (((N/5:ℕ):ℝ)*exp (-j)/4) x d ∨
  ((visibleSites P (smallOverlap P v x d) c x).card:ℝ) ≤ ((N/5:ℕ):ℝ)*exp (-j)/4 ∨
  ((smallOverlap P v x d).card:ℝ) ≤ p*exp (-j)/(36*(K+1))

/-- A single certificate suffices to bound all three failure events. -/
theorem sparse_rate {K : ℝ} (pp : 0 < p) (pn : p ≤ N)
    (kp : 1 ≤ K) (time : (T:ℝ) ≤ K*N) (sub : B ⊆ P.domain)
    (pt : p ≤ t) (mp : 0 < m)
    (ok : ∀ x ∈ B, eligible P P.word c m x (x,x,x))
    (hn : 5 ≤ N) (hd : D ≤ N) (ht : 0 < t) (hj : 56 ≤ j)
    (reserve : j/2 ≤ j-234-14*log (((N/5:ℕ):ℝ)/m))
    (js : (t:ℝ) * exp j ≤ 2*D) (ne : B.Nonempty) (cap : deficit N B.card ≤ t)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D))
    {v : ℝ} (hv : 0 ≤ v) (fee : p*v ≤ t*j/4) :
    conditional B (freeStrings P c t) (sparse P c v K j) ≤ exp (-(t:ℝ)*j/8) := by
  refine le_trans (conditional_le _ ?_) (exposure_rate P c pt mp ok hn hd ht hj reserve
    js ne cap err hv fee)
  intro x hx d hd fail
  rcases fail with h|h
  · exact h
  exact ⟨_,visible_certificate P _ c (sub hx) (ok x hx) hd,
    h.elim id (few_visible P c hn pp pn kp time _ (sub hx))⟩

end

/-! ## Many local choices at the same input -/

section

open Rectangles Rectangles.Slots

/-- One starting set and coloring suffice for all conclusions under the free-string law. -/
def widespread (P : Partition G L T p) (D h t : ℕ) (K j : ℝ) :=
  0 < p ∧ p ≤ N ∧ p ≤ t ∧ (t:ℝ)*exp j ≤ 2*D ∧ 0 < h ∧ 640*(h:ℝ) ≤ j ∧
  1 ≤ K ∧ (T:ℝ) ≤ K*N ∧
  ∃ (m : ℕ) (c : ℕ → Fin 3) (B : Finset (W N)), 0 < m ∧ log (((N/5:ℕ):ℝ)/m) ≤ 5*h ∧
    B ⊆ P.domain ∧ B.Nonempty ∧ P.domain.card ≤ 4*B.card ∧ deficit N B.card ≤ t ∧
    (∀ x ∈ B, eligible P P.word c m x (x,x,x)) ∧
    (∀ x ∈ B, ∀ d ∈ freeStrings P c t x, ∀ k < p,
      let A := catalogue P.domain P.word k
      key P.word k x ∈ A (observations x d (leftIndex (c k))) ∩
        A (observations x d (rightIndex (c k)))) ∧
    conditional B (freeStrings P c t) (sparse P c (t*j/(4*p)) K j) ≤ exp (-(t:ℝ)*j/8)

/-- The half-length can be chosen independently of the number of slots in the allowed range. -/
theorem class_spread [Fintype Q] {K : ℝ} {h : ℕ}
    (hn : 5 ≤ N) (hd : D ≤ N)
    (ne : L.Nonempty) (ok : ∀ x ∈ L, quartic N x = b ∧ G.Short T x)
    (space : (Fintype.card Q:ℝ) ≤ (2:ℝ)^S)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D))
    (kp : 1 ≤ K) (time : (T:ℝ) ≤ K*N)
    (hp : 0 < h) (scale : 128*(T:ℝ) ≤ h*((N/5:ℕ):ℝ))

    (hj : 640*(h:ℝ) ≤ j)
    (big : exp (16*h) ≤ (p:ℝ)) (room : p*exp j ≤ budgetRatio N D S L.card)
    (P : Partition G L T p) (size : L.card ≤ Fintype.card Q ^ p * P.domain.card) :
    widespread P D h ⌈D*exp (-j)⌉₊ K j := by
  have pos : (1:ℝ) ≤ h := by exact_mod_cast hp
  have jp : 56 ≤ j := by linarith
  obtain ⟨m,mp,small,c,B,sub,nb,bigB,okB,_,_,cap⟩ :=
    record_selection hn hd ne ok space err hp scale big (by linarith : 8 ≤ j) room P size
  let w := S + deficit N L.card + 2
  let t := ⌈D*exp (-j)⌉₊
  have one : 1 ≤ w := by unfold w; linarith [nonnegativeSpace G space,deficit_nonneg L ne]
  have wp : 0 < w := by linarith
  have pp : 0 < p := by exact_mod_cast ((exp_pos _).trans_le big)
  have low : p*w ≤ D*exp (-j) := by
    rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
    change (p:ℝ)*exp j ≤ D/w at room
    rw [mul_right_comm]
    exact (le_div_iff₀ wp).mp room
  have up : (p:ℝ) ≤ D*exp (-j) := (le_mul_of_one_le_right (by positivity) one).trans low
  have pn : p ≤ N := by
    have e : exp (-j) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    exact_mod_cast up.trans ((mul_le_of_le_one_right (by positivity) e).trans (Nat.cast_le.mpr hd))
  have pt : p ≤ t := by exact_mod_cast up.trans (Nat.le_ceil _)
  have ht : 0 < t := pp.trans_le pt
  have js : (t:ℝ)*exp j ≤ 2*D := by
    have ht' : (t:ℝ) ≤ 2*(D*exp (-j)) := by
      unfold t
      linarith only [up,show (1:ℝ) ≤ p by exact_mod_cast pp,
        Nat.ceil_lt_add_one (by positivity : 0 ≤ D*exp (-j))]
    refine (mul_le_mul_of_nonneg_right ht' (exp_pos _).le).trans_eq ?_
    rw [exp_neg]
    field_simp
  have over : deficit N B.card ≤ t := cap.trans (Nat.cast_le.mpr (Nat.ceil_mono low))
  refine ⟨pp,pn,pt,js,hp,hj,kp,time,m,c,B,mp,small,sub,nb,bigB,over,okB,
    fun x hx d hd k hk ↦ common_word P c (sub hx) (okB x hx) hd hk,?_⟩
  have j0 : 0 < j := by linarith
  refine sparse_rate P c pp pn kp time sub pt mp okB hn hd ht jp (by linarith) js nb over
    err (by positivity) ?_
  field_simp
  exact le_rfl

variable (P : Partition G L T p)

/-- Inputs having exponentially many different fitting words at many different slots. -/
def manyWords (t : ℕ) (K j : ℝ) :=
  events (crowded P (t*j/(4*p)) (p*exp (-j)/(36*(K+1))))

/-- The probability estimate is for one random experiment. This bound counts distinct inputs. -/
theorem many_inputs {h : ℕ} {K : ℝ} (hn : 5 ≤ N) (many : widespread P D h t K j) :
    P.domain.card * (1-exp (-(t:ℝ)*j/8)) ≤ 12 * exp (70*h*t) * (manyWords P t K j).card := by
  obtain ⟨_,_,_,_,_,_,_,_,m,c,B,mp,small,sub,ne,big,_,ok,hit,prob⟩ := many
  let z := p*exp (-j)/(36*(K+1))
  let E := crowded P (t*j/(4*p)) z
  let ε := exp (-(t:ℝ)*j/8)
  have core : B.card*(1-ε)*(m:ℝ)^(14*t) ≤ (3:ℝ)*((N/5:ℕ):ℝ)^(14*t)*(events E).card := by
    refine observation_volume (freeStrings P c t) E (sparse P c (t*j/(4*p)) K j) mp ne
      (fun x hx ↦ sequences_card (ok x hx)) ?_ prob
    intro x hx d hd good
    exact one_observation P (hit x hx d hd)
      (lt_of_not_ge fun few ↦ good (Or.inr (Or.inr few)))
  have fee : ((N/5:ℕ):ℝ)^(14*t) ≤ exp (70*h*t)*(m:ℝ)^(14*t) := by
    have np : 0 < N/5 := by omega
    rw [← div_le_iff₀ (by positivity : (0:ℝ) < (m:ℝ)^(14*t)),← div_pow,
      ← log_le_iff_le_exp (by positivity),log_pow]
    push_cast
    linarith only [mul_le_mul_of_nonneg_right small (Nat.cast_nonneg (α:=ℝ) t)]
  have ab : (P.domain.card:ℝ) ≤ 4*B.card := by exact_mod_cast big
  change (P.domain.card:ℝ)*(1-ε) ≤ 12*exp (70*h*t)*(events E).card
  by_cases e : 0 ≤ 1-ε
  · apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < (m:ℝ)^(14*t))
    have card : (0:ℝ) ≤ (events E).card := by positivity
    linarith only [core,mul_le_mul_of_nonneg_right fee card,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ab e)
        (by positivity : (0:ℝ) ≤ (m:ℝ)^(14*t))]
  exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge e)).trans (by positivity)

/-- A single endpoint class for each requested number of slots, at every error budget.
The absolute threshold on j ensures j ≥ 640h because h ≤ 9216K + 2. This reserves half
the exponent for the loss 234 + 70h. The union over omissions and pairs costs at most
5t and fits in tj/8 once j ≥ 40. -/
theorem graph_spread [Fintype Q] (hn : 5 ≤ N) (hd : D ≤ N)
    (ne : L.Nonempty) (ok : ∀ x ∈ L, quartic N x = b ∧ G.Short T x)
    (space : (Fintype.card Q:ℝ) ≤ (2:ℝ)^S)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D))
    (hj : 10^7 * (max 1 ⌈(T:ℝ)/N⌉₊ : ℕ) ≤ j)
    (big : exp j ≤ p) (room : p * exp j ≤ budgetRatio N D S L.card) :
    let h := ⌈1024*(T:ℝ)/((N/5:ℕ):ℝ)⌉₊+1
    let K := max 1 ⌈(T:ℝ)/N⌉₊
    let t := ⌈D*exp (-j)⌉₊
    ∃ P : Partition G L T p, L.card ≤ Fintype.card Q ^ p * P.domain.card ∧
      widespread P D h t K j ∧
      P.domain.card * (1-exp (-(t:ℝ)*j/8)) ≤
        12 * exp (70*h*t) * (manyWords P t K j).card := by
  intro h K t
  have np : (0:ℝ) < N := by positivity
  have vp : 0 < N/5 := by omega
  have vp' : (0:ℝ) < ((N/5:ℕ):ℝ) := by positivity
  have kp : (1:ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K from le_max_left _ _)
  have time : (T:ℝ) ≤ K*N := (div_le_iff₀ np).mp
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _)))
  have hp : 0 < h := Nat.succ_pos _
  have frac : 1024*(T:ℝ)/((N/5:ℕ):ℝ) ≤ h :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  have ht := (div_le_iff₀ vp').mp frac
  have frac' : 1024*(T:ℝ)/((N/5:ℕ):ℝ) ≤ 9216*K := by
    have h9 : (N:ℝ) ≤ 9*((N/5:ℕ):ℝ) := by exact_mod_cast (show N ≤ 9*(N/5) by omega)
    apply (div_le_iff₀ vp').mpr
    linarith only [time,mul_le_mul_of_nonneg_left h9 (Nat.cast_nonneg (α:=ℝ) K)]
  have hh : (h:ℝ) ≤ 9216*K+2 := by
    unfold h
    push_cast
    linarith only [frac',Nat.ceil_lt_add_one
      (by positivity : 0 ≤ 1024*(T:ℝ)/((N/5:ℕ):ℝ))]
  have hi : 640*(h:ℝ) ≤ j := by
    change 10^7*(K:ℝ) ≤ j at hj
    linarith
  have pp : 0 < p := by exact_mod_cast (exp_pos _).trans_le big
  obtain ⟨P,size⟩ := partition_size ne (fun x hx ↦ (ok x hx).2) pp
  have eb : exp (16*h) ≤ (p:ℝ) := (exp_le_exp.mpr (by linarith)).trans big
  have e := class_spread hn hd ne ok space err kp time hp
    (by linarith only [ht,Nat.cast_nonneg (α:=ℝ) T]) hi eb room P size
  exact ⟨P,size,e,many_inputs P hn e⟩

end

end PublicLists
end Branching.Program.SuperlinearTime
end
