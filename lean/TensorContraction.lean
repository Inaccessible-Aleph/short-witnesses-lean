import EndpointRestrictions

/-!
# Three differences with a matrix at each observation

Cauchy--Schwarz acts on a pair of records at each step. The remaining
matrices are contractions even with nonuniform, correlated records.
The unequal lengths keep all three collision terms on the same scale.
-/

noncomputable section
namespace Branching.ThreeReturns.Walk
open Finset TraceBias
open scoped Classical
variable {I X : Type} {s t u : ℕ}

/-- Pad by pairs of equal addresses. Only the action of the word is used. -/
theorem pad_move [Nonempty I] (w : I ↪ X) (a : Fin (2*s) → I) (h : s ≤ t) :
    ∃ d : Fin (2*t) → I, move w d = move w a ∧ direction w d = direction w a := by
  induction t, h using Nat.le_induction with
  | base => exact ⟨a,rfl,rfl⟩
  | succ t _ ih =>
    obtain ⟨d,eq,_⟩ := ih
    obtain ⟨i⟩ := ‹Nonempty I›
    rw [Nat.mul_succ]
    let b : Fin (2*t+2) → I := Fin.cons i (Fin.cons i d)
    have m : move w b = move w d := by
      funext x
      change move w (Fin.tail (Fin.tail b)) (Cube.flip (w ((Fin.tail b) 0))
        (Cube.flip (w (b 0)) x)) = _
      simp [b,Cube.flip_flip]
    refine ⟨b,m.trans eq,?_⟩
    unfold direction
    rw [m,eq]

/-- Translate a center by three words of possibly different lengths. -/
def shift (w : Fin 3 → I ↪ X) (x : Bits X)
    (a : Fin s → I) (b : Fin t → I) (c : Fin u → I) :=
  move (w 1) b (move (w 0) a (move (w 2) c x))

/-- Translation by three prescribed strings preserves the uniform input law. -/
theorem shift_permutation [Fintype X] (w : Fin 3 → I ↪ X)
    (a : Fin s → I) (b : Fin t → I) (c : Fin u → I) (f : Bits X → ℝ) :
    avg f = avg (fun x ↦ f (shift w x a b c)) := by
  let e := ((move_twice (w 2) c).toPerm _).trans
    (((move_twice (w 0) a).toPerm _).trans ((move_twice (w 1) b).toPerm _))
  exact (Program.ClockEntropy.av_relabel e f).symm

end Branching.ThreeReturns.Walk
end

noncomputable section
namespace Branching.Program.Family.Canonical
open TraceBias Finset ThreeReturns ThreeReturns.Walk Witness.Graph Real
open scoped Classical
attribute [local instance] Canonical.irr Canonical.charTwo
variable {N n t s u : ℕ}

/-- The two shorter words may be padded separately once their directions
are fixed. No comparison of the sampling probabilities is involved. -/
theorem different_lengths (hn : 5 ≤ N) (hu : 0 < u) (un : u ≤ N/5)
    (su : s ≤ u) (tu : t ≤ u) (v : Bool)
    (a d : Fin (2*s) → Fin (N/5)) (b e : Fin (2*t) → Fin (N/5))
    (p : direction (threePools N 0) a ≠ direction (threePools N 0) d)
    (q : direction (threePools N 1) b ≠ direction (threePools N 1) e) :
    (avg fun x ↦ (avg fun c : Fin (2*u) → Fin (N/5) ↦
      corners (fun k l z ↦ if quartic N (shift (threePools N) x k l z) = v then 1 else -1)
        a d b e c)^2) ≤ momentBound (N/5) u := by
  have : Nonempty (Fin (N/5)) := ⟨⟨0,by omega⟩⟩
  obtain ⟨A,ma,da⟩ := pad_move (threePools N 0) a su
  obtain ⟨D,md,dd⟩ := pad_move (threePools N 0) d su
  obtain ⟨B,mb,db⟩ := pad_move (threePools N 1) b tu
  obtain ⟨E,me,de⟩ := pad_move (threePools N 1) e tu
  have h := (table N).pools.row_bound (UnitRow.periodic N) hn hu un v A D B E
    (by rw [← show threePools N = (table N).pools.w from rfl,da,dd]; exact p)
    (by rw [← show threePools N = (table N).pools.w from rfl,db,de]; exact q)
  refine le_trans (le_of_eq ?_) h
  rw [formula hn]
  unfold rowBias
  refine Pools.avg_ext fun x ↦ congrArg (fun r : ℝ ↦ r^2) (Pools.avg_ext fun z ↦ ?_)
  unfold corners translate shift
  simp only [threePools] at ma mb md me ⊢
  rw [ma,mb,md,me]
  rfl

end Branching.Program.Family.Canonical
end

noncomputable section
namespace Branching.ThreeReturns
open Finset Real TraceBias
open scoped Classical
variable {A B C L X : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype L]

/-- One parameter covers the collision estimates at all three lengths. -/
def scaleLoss (n t : ℕ) := exp (-(t:ℝ) * (log ((n:ℝ)/t) - 190))

/-- The moment estimate at a multiple of the initial length pays the matching power of loss. -/
theorem scaled_moment {n t k : ℕ} (hn : 0 < n) (ht : 0 < t) (hp : 0 < k) (hk : k ≤ 4) :
    momentBound n (k*t) ≤ (scaleLoss n t ^ 2)^k := by
  unfold momentBound scaleLoss
  have e : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have l : log (k:ℝ) ≤ 3 := by
    have f := log_le_sub_one_of_pos (show (0:ℝ) < k by positivity)
    linarith [show (k:ℝ) ≤ 4 by exact_mod_cast hk]
  have q : log 16 ≤ 4 := by
    rw [show (16:ℝ) = 2^4 by norm_num,log_pow]
    push_cast
    linarith
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_exp,log_pow,log_pow,log_pow,log_pow,log_exp,
    log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),Nat.cast_mul,log_mul (by positivity) (by positivity)]
  push_cast
  have one : (1:ℝ) ≤ k*t := by exact_mod_cast Nat.mul_pos hp ht
  linarith only [e,one,mul_le_mul_of_nonneg_right (add_le_add l q)
    (show (0:ℝ) ≤ k*t by positivity)]

end Branching.ThreeReturns
end

noncomputable section
namespace Branching.ThreeReturns.Mixture
open Finset Real TraceBias
open scoped Classical
variable {A B C L J X : Type} [Fintype A] [Fintype B]
    [Fintype C] [Fintype L] [Fintype J] [Fintype X]

/-- Squared Euclidean norm. All tensors below use counting measure for labels. -/
def energy (f : J → ℝ) := ∑ j, f j ^ 2

/-- The pairing is the real inner product on an array. -/
def pairing (f g : J → ℝ) := ∑ j, f j * g j

/-- The squared norm is nonnegative. -/
theorem energy_nn (f : J → ℝ) : 0 ≤ energy f :=
  sum_nonneg fun _ _ ↦ _root_.sq_nonneg _

/-- Cauchy–Schwarz bounds the squared pairing by the product of the energies. -/
theorem pairing_sq (f g : J → ℝ) :
    pairing f g ^ 2 ≤ energy f * energy g :=
  sum_mul_sq_le_sq_mul_sq univ f g

/-- Two vectors in the unit ball have pairing of modulus at most one. -/
theorem pairing_unit {f g : J → ℝ} (hf : energy f ≤ 1) (hg : energy g ≤ 1) :
    pairing f g ^ 2 ≤ 1 :=
  (pairing_sq _ _).trans ((mul_le_of_le_one_left (energy_nn _) hf).trans hg)

/-- Averaging commutes with a finite sum of entries. -/
theorem avg_total (f : A → J → ℝ) :
    avg (fun a ↦ ∑ j, f a j) = ∑ j, avg (fun a ↦ f a j) := by
  simp only [avg_eq,← sum_div]
  rw [sum_comm]

/-- The energy of the mean equals the mean pairing of two independent copies. -/
theorem energy_avg (f : A → J → ℝ) :
    energy (fun j ↦ avg (fun a ↦ f a j)) = avg fun a ↦ avg fun d ↦ pairing (f a) (f d) := by
  simp only [energy,pairing,avg_total,avg_square]

/-- One Cauchy–Schwarz step eliminates a vector that misses the first variable. -/
theorem vector_cut (u : B → J → ℝ) (v : A → B → J → ℝ)
    (hu : ∀ b, energy (u b) ≤ 1) :
    (avg fun a ↦ avg fun b ↦ pairing (u b) (v a b))^2 ≤
      avg (fun a ↦ avg fun d ↦ avg fun b ↦ pairing (v a b) (v d b)) := by
  rw [avg_swap]
  refine (square_le_avg _).trans ?_
  have one (b) : (avg fun a ↦ pairing (u b) (v a b))^2 ≤
      avg fun a ↦ avg fun d ↦ pairing (v a b) (v d b) := by
    rw [← energy_avg (fun a ↦ v a b)]
    have e : (avg fun a ↦ pairing (u b) (v a b)) =
        pairing (u b) (fun j ↦ avg fun a ↦ v a b j) := by
      simp only [pairing,avg_total,avg_mul]
    rw [e]
    exact (pairing_sq _ _).trans (mul_le_of_le_one_left (energy_nn _) (hu b))
  refine (avg_mono one).trans_eq ?_
  rw [avg_swap]
  exact avg_congr (fun _ ↦ avg_swap _)

end Branching.ThreeReturns.Mixture
end

noncomputable section
namespace Branching.ThreeReturns.Mixture
open Finset Real TraceBias
open scoped Classical
variable {A B C L J X : Type} [Fintype A] [Fintype B]
    [Fintype C] [Fintype L] [Fintype J] [Fintype X]

/-- After one elimination only the two Gram matrices remain. -/
def gram (g h : L × L → ℝ) (p : L × L) :=
  ∑ j, g (p.1,j) * h (p.2,j)

/-- This array records the contraction of two matrices against a scalar weight. -/
def join (g h : L × L → ℝ) (r : ℝ) (v : L × L) :=
  (∑ i, g (i,v.2) * h (i,v.1)) * r

/-- Taking the matrix of row pairings preserves the unit energy bound. -/
theorem gram_unit {g h : L × L → ℝ} (hg : energy g ≤ 1) (hh : energy h ≤ 1) :
    energy (gram g h) ≤ 1 := by
  refine le_trans ?_ ((mul_le_of_le_one_left (energy_nn h) hg).trans hh)
  simp only [energy,Fintype.sum_prod_type]
  rw [sum_mul]
  refine sum_le_sum fun i _ ↦ ?_
  rw [mul_sum]
  exact sum_le_sum fun j _ ↦ sum_mul_sq_le_sq_mul_sq univ
    (fun k ↦ g (i,k)) (fun k ↦ h (j,k))

/-- The pairing of contractions is the pairing of the two matrices of row products. -/
theorem turnover (g g' h h' : L × L → ℝ) (r u : ℝ) :
    pairing (join g h r) (join g' h' u) =
      pairing (gram g g') (gram h h') * (r*u) := by
  let a (p v : L × L) := g (p.1,v.2) * h (p.1,v.1) * (g' (p.2,v.2) * h' (p.2,v.1))
  calc
    _ = ∑ v, (∑ p, a p v) * (r*u) := by
      unfold pairing join a
      apply sum_congr rfl
      intro v _
      rw [Fintype.sum_prod_type,mul_mul_mul_comm,Finset.sum_mul]
      simp only [mul_sum]
    _ = (∑ p, ∑ v, a p v) * (r*u) := by rw [← sum_mul,sum_comm]
    _ = _ := by
      rw [pairing]
      congr 1
      refine sum_congr rfl fun p _ ↦ ?_
      rw [Fintype.sum_prod_type,sum_comm]
      unfold gram a
      rw [sum_mul]
      simp only [mul_sum]
      exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

end Branching.ThreeReturns.Mixture
end

noncomputable section
namespace Branching.ThreeReturns.Mixture
open Finset Real TraceBias
open scoped Classical
variable {A B C L J X : Type} [Fintype A] [Fintype B]
    [Fintype C] [Fintype L] [Fintype J] [Fintype X]

/-- A joint weight on three pairs of records. -/
def network (f g h : L × L → ℝ) : ℝ := pairing f (join g h 1)

variable (g : A → C → L × L → ℝ) (h : A → B → L × L → ℝ) (k : A → B → C → ℝ)

/-- This is the average left by the first application of Cauchy–Schwarz. -/
def rectangle (a d : A) := avg fun b ↦ avg fun c ↦
  pairing (gram (g a c) (g d c)) (gram (h a b) (h d b)) * (k a b c*k d b c)

/-- The first squaring removes the factor that is independent of the first string. -/
theorem first_cut (f : B → C → L × L → ℝ) (hf : ∀ b c, energy (f b c) ≤ 1) :
    (avg fun a ↦ avg fun b ↦ avg fun c ↦ network (f b c) (g a c) (h a b) * k a b c)^2 ≤
      avg (fun a ↦ avg (rectangle g h k a)) := by
  let l (a : A) (v : B × C) := join (g a v.2) (h a v.1) (k a v.1 v.2)
  have e : (avg fun a ↦ avg fun b ↦ avg fun c ↦ network (f b c) (g a c) (h a b) * k a b c) =
      avg fun a ↦ avg fun v : B × C ↦ pairing (f v.1 v.2) (l a v) := by
    refine avg_congr fun a ↦ ?_
    rw [avg_pair]
    refine avg_congr fun b ↦ avg_congr fun c ↦ ?_
    simp only [l,network,pairing,join,sum_mul,mul_one,mul_assoc]
  rw [e]
  refine (vector_cut (fun v : B × C ↦ f v.1 v.2) l (fun v ↦ hf ..)).trans_eq ?_
  refine avg_congr fun a ↦ avg_congr fun d ↦ ?_
  rw [avg_pair]
  exact avg_congr fun b ↦ avg_congr fun c ↦ turnover _ _ _ _ _ _

end Branching.ThreeReturns.Mixture
end

noncomputable section
namespace Branching.ThreeReturns.Mixture
open Finset Real TraceBias
open scoped Classical
variable {A B C L J X : Type} [Fintype A] [Fintype B]
    [Fintype C] [Fintype L] [Fintype J] [Fintype X]
variable (g : A → C → L × L → ℝ) (h : A → B → L × L → ℝ) (k : A → B → C → ℝ)

omit [Fintype A] in
/-- The second squaring leaves a scalar average of four corners. -/
theorem second_cut (hg : ∀ a c, energy (g a c) ≤ 1) (a d : A) :
    rectangle g h k a d ^ 2 ≤ avg fun b ↦ avg fun e ↦
      pairing (gram (h a b) (h d b)) (gram (h a e) (h d e)) *
        avg (corners k a d b e) := by
  let l (b : B) (c : C) (j : L × L) := gram (h a b) (h d b) j * (k a b c * k d b c)
  let u (c : C) := gram (g a c) (g d c)
  have eu (c : C) : energy (u c) ≤ 1 := gram_unit (hg ..) (hg ..)
  have r : rectangle g h k a d = avg fun b ↦ avg fun c ↦ pairing (u c) (l b c) := by
    refine avg_congr fun b ↦ avg_congr fun c ↦ ?_
    simp only [u,l,pairing,sum_mul,mul_assoc]
  rw [r]
  refine (vector_cut u l eu).trans_eq ?_
  refine avg_congr fun b ↦ avg_congr fun e ↦ ?_
  rw [← avg_mul]
  apply avg_congr
  intro c
  rw [pairing,pairing,sum_mul]
  exact sum_congr rfl fun _ _ ↦ by unfold l corners;ring

end Branching.ThreeReturns.Mixture
end

noncomputable section
namespace Branching.ThreeReturns.Mixture
open Finset Real TraceBias
open scoped Classical
variable {A B C L J X : Type} [Fintype A] [Fintype B]
    [Fintype C] [Fintype L] [Fintype J] [Fintype X]
variable [Nonempty X] [Nonempty B] [Nonempty C]

omit [Fintype A] [Fintype B] [Nonempty B] in
/-- A noncoincident pair admits the corner estimate, with a unit allowance otherwise. -/
theorem corner_bound (f : X → ℝ) (hf : ∀ x, (f x)^2 ≤ 1)
    (k : X → A → B → C → ℝ) (hk : ∀ x a b c, (k x a b c)^2 ≤ 1)
    (a d : A) (b e : B) (bad : Prop) [Decidable bad] {m : ℝ} (mp : 0 ≤ m)
    (dif : ¬bad → (avg fun x ↦ (avg (corners (k x) a d b e))^2) ≤ m^2) :
    (avg fun x ↦ f x * avg (corners (k x) a d b e)) ≤ (if bad then 1 else 0) + m := by
  have le : (avg fun x ↦ f x * avg (corners (k x) a d b e))^2 ≤
      avg (fun x ↦ (avg (corners (k x) a d b e))^2) := by
    refine (square_le_avg _).trans (avg_mono fun x ↦ ?_)
    rw [mul_pow]
    exact mul_le_of_le_one_left (by positivity) (hf x)
  by_cases u : bad
  · rw [ite_eq_left u]
    have bd : (avg fun x ↦ (avg (corners (k x) a d b e))^2) ≤ 1 := by
      refine avg_bound fun x ↦ (square_le_avg _).trans (avg_bound fun c ↦ ?_)
      exact small_product (small_product (hk ..) (hk ..)) (small_product (hk ..) (hk ..))
    nlinarith [le.trans bd]
  rw [ite_eq_right u]
  nlinarith [le.trans (dif u)]

end Branching.ThreeReturns.Mixture
end

noncomputable section
namespace Branching.ThreeReturns.Mixture
open Finset Real TraceBias
open scoped Classical
variable {A B C L J X : Type} [Fintype A] [Fintype B]
    [Fintype C] [Fintype L] [Fintype J] [Fintype X]
variable [Nonempty X] [Nonempty B] [Nonempty C]
variable (g : X → A → C → L × L → ℝ) (h : X → A → B → L × L → ℝ) (k : X → A → B → C → ℝ)
variable (badA : A → A → Prop) (badB : B → B → Prop)
  [DecidableRel badA] [DecidableRel badB] {m : ℝ}
variable (hg : ∀ x a c, energy (g x a c) ≤ 1) (hh : ∀ x a b, energy (h x a b) ≤ 1)
  (hk : ∀ x a b c, (k x a b c)^2 ≤ 1) (mp : 0 ≤ m)
  (fewB : (avg fun b ↦ avg fun e ↦ if badB b e then (1:ℝ) else 0) ≤ m^2)
  (good : ∀ a d b e, ¬badA a d → ¬badB b e →
    (avg fun x ↦ (avg (corners (k x) a d b e))^2) ≤ (m^2)^2)

include hg hh hk mp fewB good in
omit [Fintype A] in
/-- The estimate on pairs includes the loss from coincidences in the second direction. -/
theorem on_pairs (a d : A) :
    (avg fun x ↦ rectangle (g x) (h x) (k x) a d) ≤
        (if badA a d then 1 else 0) + 2*m := by
  have bound (x : X) (b : B) : energy (gram (h x a b) (h x d b)) ≤ 1 :=
    gram_unit (hh ..) (hh ..)
  by_cases u : badA a d
  · rw [ite_eq_left u]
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
  nlinarith

end Branching.ThreeReturns.Mixture
end

noncomputable section
namespace Branching.ThreeReturns.Mixture
open Finset Real TraceBias
open scoped Classical
variable {A B C L J X : Type} [Fintype A] [Fintype B]
    [Fintype C] [Fintype L] [Fintype J] [Fintype X]
variable [Nonempty X] [Nonempty B] [Nonempty C]
variable (g : X → A → C → L × L → ℝ) (h : X → A → B → L × L → ℝ) (k : X → A → B → C → ℝ)
variable (badA : A → A → Prop) (badB : B → B → Prop)
  [DecidableRel badA] [DecidableRel badB] {m : ℝ}
variable (hg : ∀ x a c, energy (g x a c) ≤ 1) (hh : ∀ x a b, energy (h x a b) ≤ 1)
  (hk : ∀ x a b c, (k x a b c)^2 ≤ 1) (mp : 0 ≤ m)
  (fewB : (avg fun b ↦ avg fun e ↦ if badB b e then (1:ℝ) else 0) ≤ m^2)
  (good : ∀ a d b e, ¬badA a d → ¬badB b e →
    (avg fun x ↦ (avg (corners (k x) a d b e))^2) ≤ (m^2)^2)

include hg hh hk mp fewB good in
/-- Only the price of an actual first coincidence multiplies its probability. -/
theorem restricted_tensor [Nonempty A] (f : X → B → C → L × L → ℝ)
    (hf : ∀ x b c, energy (f x b c) ≤ 1)
    {p : ℝ}
    (diag : ∀ a d, badA a d → (avg fun x ↦ rectangle (g x) (h x) (k x) a d) ≤ p) :
    (avg fun x ↦ avg fun a ↦ avg fun b ↦ avg fun c ↦
      network (f x b c) (g x a c) (h x a b) * k x a b c)^2 ≤
        (avg fun a ↦ avg fun d ↦ if badA a d then (1:ℝ) else 0) * p + 2*m := by
  have pc := (square_le_avg _).trans
    (avg_mono fun x ↦ first_cut (g x) (h x) (k x) (f x) (hf x))
  rw [avg_swap (fun x a ↦ avg (rectangle (g x) (h x) (k x) a))] at pc
  refine pc.trans ?_
  rw [← avg_factor,← avg_const (A:=A) (2*m),← avg_add]
  refine avg_mono fun a ↦ ?_
  rw [avg_swap,← avg_factor,← avg_const (A:=A) (2*m),← avg_add]
  refine avg_mono fun d ↦ ?_
  by_cases u : badA a d
  · rw [ite_eq_left u,one_mul]
    exact (diag a d u).trans (le_add_of_nonneg_right (by positivity))
  have e := on_pairs g h k badA badB hg hh hk mp fewB good a d
  simpa only [ite_eq_right u,zero_mul] using e

end Branching.ThreeReturns.Mixture
end

noncomputable section
namespace Branching.ThreeReturns.Mixture
open Finset Real TraceBias
open scoped Classical
variable {A B C L J X : Type} [Fintype A] [Fintype B]
    [Fintype C] [Fintype L] [Fintype J] [Fintype X]
variable [Nonempty X] [Nonempty B] [Nonempty C]
variable (g : X → A → C → L × L → ℝ) (h : X → A → B → L × L → ℝ) (k : X → A → B → C → ℝ)
variable (badA : A → A → Prop) (badB : B → B → Prop)
  [DecidableRel badA] [DecidableRel badB] {m : ℝ}
variable (hg : ∀ x a c, energy (g x a c) ≤ 1) (hh : ∀ x a b, energy (h x a b) ≤ 1)
  (hk : ∀ x a b c, (k x a b c)^2 ≤ 1) (mp : 0 ≤ m)
  (fewB : (avg fun b ↦ avg fun e ↦ if badB b e then (1:ℝ) else 0) ≤ m^2)
  (good : ∀ a d b e, ¬badA a d → ¬badB b e →
    (avg fun x ↦ (avg (corners (k x) a d b e))^2) ≤ (m^2)^2)

include hg hh hk mp fewB good in
/-- Three successive norm estimates control the average of the triangle contraction. -/
theorem tensor_bound [Nonempty A] (f : X → B → C → L × L → ℝ)
    (hf : ∀ x b c, energy (f x b c) ≤ 1)
    (fewA : (avg fun a ↦ avg fun d ↦ if badA a d then (1:ℝ) else 0) ≤ m) :
    (avg fun x ↦ avg fun a ↦ avg fun b ↦ avg fun c ↦
      network (f x b c) (g x a c) (h x a b) * k x a b c)^2 ≤ 3*m := by
  have p := (square_le_avg _).trans
    (avg_mono fun x ↦ first_cut (g x) (h x) (k x) (f x) (hf x))
  have q := avg_mono (fun a ↦ avg_mono
    (on_pairs g h k badA badB hg hh hk mp fewB good a))
  rw [avg_swap (fun x a ↦ avg (rectangle (g x) (h x) (k x) a))] at p
  have h := p.trans (le_trans (le_of_eq (avg_congr fun a ↦ avg_swap _)) q)
  simp only [avg_add,avg_const] at h
  linarith

end Branching.ThreeReturns.Mixture
end

noncomputable section
namespace Branching.Program.Family.Canonical
open TraceBias Finset ThreeReturns ThreeReturns.Walk Witness.Graph Real
open scoped Classical
attribute [local instance] Canonical.irr Canonical.charTwo
variable {N n t s u : ℕ}
open ThreeReturns.Mixture

/-- Change the center by all three independent displacements. -/
theorem translate_scores {L : Type} [Fintype L] (w : Fin 3 → Fin (N/5) ↪ Fin N)
    (s t u : ℕ) (v : Bool) (F G H : Bits (Fin N) → L × L → ℝ) :
    (avg fun x ↦ avg fun a : Fin (2*s) → Fin (N/5) ↦
      avg fun b : Fin (2*t) → Fin (N/5) ↦
      avg fun c : Fin (2*u) → Fin (N/5) ↦
      network (F (move (w 0) a x)) (G (move (w 1) b x)) (H (move (w 2) c x)) *
        (if quartic N x = v then 1 else -1)) =
    avg fun x ↦ avg fun a : Fin (2*s) → Fin (N/5) ↦
      avg fun b : Fin (2*t) → Fin (N/5) ↦
      avg fun c : Fin (2*u) → Fin (N/5) ↦
      network (F (move (w 1) b (move (w 2) c x)))
        (G (move (w 0) a (move (w 2) c x)))
        (H (move (w 1) b (move (w 0) a x))) *
      (if quartic N (shift w x a b c) = v then 1 else -1) := by
  rw [← avg_out,← avg_out (L:=Bits (Fin N))]
  refine avg_congr fun a ↦ avg_congr fun b ↦ avg_congr fun c ↦ ?_
  let f := fun x ↦ network (F (move (w 0) a x)) (G (move (w 1) b x)) (H (move (w 2) c x)) *
      (if quartic N x = v then 1 else -1)
  refine Eq.trans (Pools.avg_ext (g:=f) fun _ ↦ rfl) ((shift_permutation w a b c f).trans ?_)
  refine Pools.avg_ext fun x ↦ ?_
  have h0 : move (w 0) a (shift w x a b c) = move (w 1) b (move (w 2) c x) := by
    unfold shift
    rw [move_comm (w 0) (w 1),move_twice]
  have h1 : move (w 1) b (shift w x a b c) = move (w 0) a (move (w 2) c x) :=
    move_twice (w 1) b _
  have h2 : move (w 2) c (shift w x a b c) = move (w 1) b (move (w 0) a x) := by
    unfold shift
    rw [move_comm (w 2) (w 1),move_comm (w 2) (w 0),move_twice]
  simp only [f,h0,h1,h2]

end Branching.Program.Family.Canonical
end

noncomputable section
namespace Branching.Program.Family.Canonical
open TraceBias Finset ThreeReturns ThreeReturns.Walk Witness.Graph Real
open scoped Classical
attribute [local instance] Canonical.irr Canonical.charTwo
variable {N n t s u : ℕ}
open ThreeReturns.Mixture

/-- A quarter, a half, and a full sample. The three losses are compared
before, between, and after the last two squarings. -/
theorem weighted_lengths {L : Type} [Fintype L] (hn : 5 ≤ N) (ht : 0 < t)
    (tn : 4*t ≤ N/5) (v : Bool)
    (F G H : Bits (Fin N) → L × L → ℝ)
    (hf : ∀ x, energy (F x) ≤ 1) (hg : ∀ x, energy (G x) ≤ 1) (hh : ∀ x, energy (H x) ≤ 1) :
    let w := threePools N
    (avg fun x ↦ avg fun a : Fin (2*t) → Fin (N/5) ↦
      avg fun b : Fin (2*(2*t)) → Fin (N/5) ↦
      avg fun c : Fin (2*(4*t)) → Fin (N/5) ↦
      network (F (move (w 0) a x)) (G (move (w 1) b x)) (H (move (w 2) c x)) *
        (if quartic N x = v then 1 else -1)) ≤ 2 * scaleLoss (N/5) t := by
  intro w
  have np : 0 < N/5 := by omega
  have : Nonempty (Fin (N/5)) := ⟨⟨0,np⟩⟩
  let r := scaleLoss (N/5) t ^ 2
  have hp : 0 < scaleLoss (N/5) t := exp_pos _
  have z := scaled_moment (k:=1) np ht (by decide) (by decide)
  rw [one_mul,pow_one] at z
  have a₀ := (coincidence (w 0) ht np).trans z
  have a₁ := (coincidence (w 1) (show 0 < 2*t by omega) np).trans
    (scaled_moment np ht (by decide) (by decide))
  have a₂ := scaled_moment (k:=4) np ht (by decide) (by decide)
  rw [show 4 = 2*2 by rfl,pow_mul _ 2 2] at a₂
  have low := Mixture.tensor_bound
    (fun x a c ↦ G (move (w 0) a (move (w 2) c x)))
    (fun x a b ↦ H (move (w 1) b (move (w 0) a x)))
    (fun x a b c ↦ if quartic N (shift w x a b c) = v then 1 else -1)
    (fun a d ↦ direction (w 0) a = direction (w 0) d)
    (fun b e ↦ direction (w 1) b = direction (w 1) e)
    (C:=Fin (2*(4*t)) → Fin (N/5)) (m:=r)
    (fun _ _ _ ↦ hg _) (fun _ _ _ ↦ hh _) (by intros; split <;> norm_num)
    (_root_.sq_nonneg _) a₁
    (fun a d b e p q ↦ (different_lengths hn (by omega) tn (by omega) (by omega)
      v a d b e p q).trans a₂)
    (fun x b c ↦ F (move (w 1) b (move (w 2) c x))) (fun _ _ _ ↦ hf _) a₀
  rw [translate_scores w t (2*t) (4*t) v F G H]
  unfold r at low
  nlinarith

end Branching.Program.Family.Canonical
end

noncomputable section
namespace Branching.ThreeReturns.Walk
open Finset Real TraceBias
open scoped Classical
variable {X I C : Type} [Fintype X] [Fintype I] [Fintype C] {t s p : ℕ}

/-- A common involution commuting with every move cannot increase the
self-pairing after an even number of steps. -/
theorem even_translation (u : I → X → X) (sym : ∀ i, Function.Involutive (u i))
    (v : X → X) (inv : Function.Involutive v)
    (com : ∀ i x, u i (v x) = v (u i x)) (f : X → ℝ) (t : ℕ) :
    dot (f ∘ v) (paths u f (2*t)) ≤ dot f (paths u f (2*t)) := by
  have slide (k : ℕ) : paths u (f ∘ v) k = (paths u f k) ∘ v := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [paths,paths,ih]
      funext x
      simp only [Function.comp_apply,advance,com]
  rw [two_mul,← path_add,reverse_paths sym,reverse_paths sym t f,slide]
  let g := paths u f t
  have eq : ∑ x, (g (v x))^2 = ∑ x, (g x)^2 :=
    Equiv.sum_comp (inv.toPerm v) (fun x ↦ (g x)^2)
  have h := sum_le_sum (s:=univ) (fun x _ ↦
    show 2 * (g (v x)*g x) ≤ (g (v x))^2 + (g x)^2 by nlinarith [_root_.sq_nonneg (g (v x) - g x)])
  rw [← mul_sum,sum_add_distrib,eq] at h
  change (∑ x, g (v x)*g x) ≤ ∑ x, g x*g x
  simp only [← _root_.sq]
  linarith

end Branching.ThreeReturns.Walk
end

noncomputable section
namespace Branching.ThreeReturns.Walk
open Finset Real TraceBias
open scoped Classical
variable {X I C : Type} [Fintype X] [Fintype I] [Fintype C] {t s p : ℕ}

open Program.Witness.Graph

/-- Both inputs belong to the designated set, with the same label. -/
def agree (S : Finset X) (l : X → C) (x y : X) : ℝ :=
  if x ∈ S ∧ y ∈ S ∧ l x = l y then 1 else 0

omit [Fintype X] [Fintype C] in
/-- Reversing the two arguments leaves the test unchanged. -/
theorem agree_symm (S : Finset X) (l : X → C) (x y : X) :
    agree S l x y = agree S l y x := by
  unfold agree
  congr 1
  exact propext ⟨fun h ↦ ⟨h.2.1,h.1,h.2.2.symm⟩,fun h ↦ ⟨h.2.1,h.1,h.2.2.symm⟩⟩

/-- Summing over the common label turns a joint return into a scalar product. -/
theorem shifted_mass (u : I → X → X) (v : X → X) (S : Finset X) (l : X → C) (t : ℕ) :
    (∑ x, ∑ a : Fin t → I, agree S l (endpoint u a x) (v x)) =
      dot (tag S l ∘ fun z : X × C ↦ (v z.1,z.2)) (paths (lift C u) (tag S l) t) := by
  simp only [dot,Fintype.sum_prod_type,Function.comp_apply,paths_eq,endpoint_lift]
  apply sum_congr rfl
  intro x _
  simp only [mul_sum]
  rw [sum_comm (f:=fun (b : C) (a : Fin t → I) ↦
    tag S l (v x,b)*tag S l (endpoint u a x,b))]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [sum_eq_single (l (v x))]
  · by_cases h : v x ∈ S <;> simp [tag,agree,h]
  · intro j _ h
    simp [tag,Ne.symm h]
  · simp

/-- Keeping the translation fixed still permits the comparison with a
single return probability. The averaging is over the whole cube. -/
theorem shift_bound [DecidableEq X] (w r : I ↪ X) (S : Finset (Bits X)) (l : Bits X → C)
    (d : Fin s → I) (t : ℕ) :
    (avg fun x ↦ avg fun a : Fin (2*t) → I ↦ agree S l (move w a x) (move r d x)) ≤
    avg (fun x ↦ if x ∈ S then
      visits (bitStep w) S l (2*t) x / (Fintype.card (Fin (2*t) → I):ℝ) else 0) := by
  let v (z : Bits X × C) := (move r d z.1,z.2)
  have sym (i) : Function.Involutive (lift C (bitStep w) i) := fun ⟨x,b⟩ ↦
    show (Cube.flip (w i) (Cube.flip (w i) x),b) = (x,b) by rw [Cube.flip_flip]
  have h := even_translation _ sym v (fun ⟨x,b⟩ ↦
    show (move r d (move r d x),b) = (x,b) by rw [move_twice])
    (fun i ⟨x,b⟩ ↦ congrArg (fun z ↦ (z,b)) (move_flip r d (w i) x).symm) (tag S l) t
  unfold v at h
  rw [← shifted_mass,tagged_sum] at h
  simp only [paths_eq,endpoint_lift] at h
  simp only [avg_eq,← sum_filter,filter_mem_eq_inter,univ_inter,← sum_div]
  exact div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right h (by positivity)) (by positivity)

end Branching.ThreeReturns.Walk
end

noncomputable section
namespace Branching.ThreeReturns.Mixture
open Finset Real TraceBias Walk
open scoped Classical
variable {X L I : Type} [Fintype X] [Fintype I] [Fintype L] {t s u : ℕ}

/-- A point score assigns weight one to a single pair of labels. -/
def indicator (S : Finset X) (j k : X → L) (x : X) (z : L × L) : ℝ :=
  if x ∈ S ∧ z = (j x,k x) then 1 else 0

omit [Fintype X] in
/-- The energy condition is exact on the domain. -/
theorem indicator_unit (S : Finset X) (j k : X → L) (x : X) :
    energy (indicator S j k x) ≤ 1 := by
  by_cases h : x ∈ S <;> simp [energy,indicator,h]

omit [Fintype X] in
/-- A point score extracts one entry of a matrix. -/
theorem entry (S : Finset X) (j k : X → L) (x : X) (g : L × L → ℝ) :
    pairing (indicator S j k x) g = if x ∈ S then g (j x,k x) else 0 := by
  by_cases h : x ∈ S <;> simp [pairing,indicator,h]

omit [Fintype X] in
/-- The contraction of three point scores tests the three agreements. -/
theorem indicator_network (S : Finset X) (l : Fin 3 → X → L) (x y z : X) :
    network (indicator S (l 1) (l 2) x) (indicator S (l 0) (l 2) y)
      (indicator S (l 0) (l 1) z) = if matched S l x y z then 1 else 0 := by
  rw [network,entry]
  by_cases hx : x ∈ S
  · rw [ite_eq_left hx,join,mul_one,sum_eq_single (l 0 y)]
    · simp [indicator,matched,hx]
      grind
    · intro j _ hj; simp [indicator,hj]
    · simp
  · simp [matched,hx]

omit [Fintype X] in
/-- The Gram matrix of two point scores vanishes unless their second
labels agree. Its only possible entry is pinned by the two first labels. -/
theorem indicator_gram (S : Finset X) (j k : X → L) (x y : X) (a : L × L) :
    gram (indicator S j k x) (indicator S j k y) a =
      if x ∈ S ∧ y ∈ S ∧ k x = k y ∧ a = (j x,j y) then 1 else 0 := by
  rw [gram,sum_eq_single (k x)]
  · rcases a with ⟨b,c⟩
    simp [indicator]
    grind
  · intro i _ hi; simp [indicator,hi]
  · simp

omit [Fintype X] in
/-- In a rectangle the common label is still present after squaring. -/
theorem pinned_rectangle (S : Finset X) (j k l : X → L) (x y z w : X)
    {p : ℝ} (hp : p ≤ 1) :
    pairing (gram (indicator S j k x) (indicator S j k y))
      (gram (indicator S j l z) (indicator S j l w)) * p ≤ agree S j x z := by
  unfold pairing
  simp_rw [indicator_gram]
  rw [sum_eq_single (j x,j y)]
  · simp only [Prod.mk.injEq]
    unfold agree
    split_ifs <;> norm_num
    all_goals grind
  · intro i _ hi; simp [hi]
  · simp

end Branching.ThreeReturns.Mixture
end

noncomputable section
namespace Branching.ThreeReturns.Mixture
open Finset Real TraceBias Walk
open scoped Classical
variable {X L I : Type} [Fintype X] [Fintype I] [Fintype L] {t s u : ℕ}

omit [Fintype X] [Fintype L] in
/-- Staying in one more cell can only reduce a coincidence. -/
theorem refine_agree {M : Type} (S : Finset X) (l : X → L) (c : X → M)
    (refines : ∀ x y, l x = l y → c x = c y) (x y : X) :
    agree S l x y ≤ agree S c x y := by
  unfold agree
  split_ifs <;> norm_num
  grind

variable [Nonempty I] [DecidableEq X]

/-- A comparison in either of the two unsquared pools suffices. -/
theorem joint_agreement (S : Finset (Bits X)) (l : Bits X → L) (b c : I ↪ X)
    (t u : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (small :
      (∀ x ∈ S, visits (bitStep b) S l (2*t) x / (Fintype.card (Fin (2*t) → I):ℝ) ≤ p) ∨
      (∀ x ∈ S, visits (bitStep c) S l (2*u) x / (Fintype.card (Fin (2*u) → I):ℝ) ≤ p)) :
    (avg fun x ↦ avg fun e : Fin (2*t) → I ↦ avg fun f : Fin (2*u) → I ↦
       agree S l (move c f x) (move b e x)) ≤ p := by
  rcases small with few|few
  · rw [avg_congr (fun x ↦ avg_swap (fun (e : Fin (2*t) → I) (f : Fin (2*u) → I) ↦
      agree S l (move c f x) (move b e x))),avg_swap]
    refine avg_bound fun f ↦ ?_
    simp only [agree_symm S l (move c f _)]
    apply (shift_bound b c S l f t).trans
    exact avg_bound fun x ↦ by split <;> first | exact few x ‹_› | exact hp
  · rw [avg_swap]
    refine avg_bound fun e ↦ ?_
    apply (shift_bound c b S l e u).trans
    exact avg_bound fun x ↦ by split <;> first | exact few x ‹_› | exact hp

/-- After a common translation the two surviving factors still test
the old label. Both of the later walks are averaged. -/
theorem diagonal {M : Type} [Fintype M] (S : Finset (Bits X)) (l : Fin 3 → Bits X → L)
    (c : Bits X → M) (refines : ∀ x y, l 0 x = l 0 y → c x = c y)
    (w : Fin 3 → I ↪ X) {p : ℝ} (hp : 0 ≤ p)
    (small :
      (∀ x ∈ S, visits (bitStep (w 1)) S c (2*t) x / (Fintype.card (Fin (2*t) → I):ℝ) ≤ p) ∨
      (∀ x ∈ S, visits (bitStep (w 2)) S c (2*u) x / (Fintype.card (Fin (2*u) → I):ℝ) ≤ p))
    (k : Bits X → (Fin (2*s) → I) → (Fin (2*t) → I) → (Fin (2*u) → I) → ℝ)
    (hk : ∀ x a b f, (k x a b f)^2 ≤ 1) (a d : Fin (2*s) → I) :
    (avg fun x ↦ rectangle
      (fun a f ↦ indicator S (l 0) (l 2) (move (w 0) a (move (w 2) f x)))
      (fun a b ↦ indicator S (l 0) (l 1) (move (w 1) b (move (w 0) a x)))
      (k x) a d) ≤ p := by
  have e := joint_agreement S c (w 1) (w 2) t u hp small
  let q (x : Bits X) := avg fun b : Fin (2*t) → I ↦ avg fun f : Fin (2*u) → I ↦
    agree S c (move (w 2) f x) (move (w 1) b x)
  have eq : (avg fun x ↦ q (move (w 0) a x)) = avg q :=
    Program.ClockEntropy.av_relabel ((move_twice (w 0) a).toPerm _) q
  refine le_trans ?_ (eq.trans_le e)
  refine avg_mono fun x ↦ avg_mono fun b ↦ avg_mono fun f ↦ ?_
  simp only [move_comm (w 0) (w 2)]
  have hk' : k x a b f * k x d b f ≤ 1 :=
    by nlinarith [hk x a b f,hk x d b f,_root_.sq_nonneg (k x a b f - k x d b f)]
  exact (pinned_rectangle S (l 0) (l 2) (l 1) _ _ _ _ hk').trans
    (refine_agree S (l 0) c refines _ _)

end Branching.ThreeReturns.Mixture
end

noncomputable section
namespace Branching.Program.Family.Canonical
open TraceBias Finset ThreeReturns ThreeReturns.Walk Witness.Graph Real
open scoped Classical
attribute [local instance] Canonical.irr Canonical.charTwo
variable {N n t s u : ℕ}
open ThreeReturns.Mixture

/-- The two pools in the first input block can be used in either order.
The last average stays in the second input block. -/
def poolOrder (N : ℕ) (w : Fin 3 → Fin (N/5) ↪ Fin N) : Prop :=
  w = threePools N ∨ w = threePools N ∘ Equiv.swap (0 : Fin 3) 1

/-- In the reversed order interchange the middle two corners. -/
theorem ordered_corners {w : Fin 3 → Fin (N/5) ↪ Fin N} (hw : poolOrder N w)
    (hn : 5 ≤ N) (hu : 0 < u) (un : u ≤ N/5)
    (su : s ≤ u) (tu : t ≤ u) (v : Bool)
    (a d : Fin (2*s) → Fin (N/5)) (b e : Fin (2*t) → Fin (N/5))
    (p : direction (w 0) a ≠ direction (w 0) d)
    (q : direction (w 1) b ≠ direction (w 1) e) :
    (avg fun x ↦ (avg fun c : Fin (2*u) → Fin (N/5) ↦
      corners (fun k l z ↦ if quartic N (shift w x k l z) = v then 1 else -1)
        a d b e c)^2) ≤ momentBound (N/5) u := by
  rcases hw with rfl|rfl
  · exact different_lengths hn hu un su tu v a d b e p q
  refine le_trans (le_of_eq ?_) (different_lengths hn hu un tu su v b e a d q p)
  refine avg_congr fun x ↦ congrArg (fun a : ℝ ↦ a^2) (avg_congr fun z ↦ ?_)
  have flip (k : Fin (2*s) → Fin (N/5)) (l : Fin (2*t) → Fin (N/5)) :
      shift (threePools N ∘ Equiv.swap (0 : Fin 3) 1) x k l z =
        shift (threePools N) x l k z :=
    move_comm (threePools N 0) (threePools N 1) l k _
  simp only [corners,flip]
  ring

/-- Both orders respect the disjointness of the pools used for splicing. -/
theorem order_injective {w : Fin 3 → Fin (N/5) ↪ Fin N} (hw : poolOrder N w)
    (i k : Fin 3) (hne : i ≠ k) (a b : Fin (N/5)) : w i a ≠ w k b := by
  rcases hw with rfl|rfl
  · exact (table N).pools.apart i k hne a b
  exact (table N).pools.apart _ _ ((Equiv.swap (0 : Fin 3) 1).injective.ne hne) a b

end Branching.Program.Family.Canonical
end

noncomputable section
namespace Branching.Program.Family.Canonical
open TraceBias Finset ThreeReturns ThreeReturns.Walk Witness.Graph Real
open scoped Classical
attribute [local instance] Canonical.irr Canonical.charTwo
variable {N n t s u : ℕ}
open ThreeReturns.Mixture

variable {w : Fin 3 → Fin (N/5) ↪ Fin N}
variable {L M : Type} [Fintype L] [Fintype M]
variable {S : Finset (Bits (Fin N))} {l : Fin 3 → Bits (Fin N) → L} {c : Bits (Fin N) → M}
variable {p : ℝ}

/-- Charge the first coincidence to a label observed on both other walks. -/
theorem overlap_bound (hn : 5 ≤ N) (hw : poolOrder N w)
    (hs : 0 < s) (ht : 0 < t) (st : s ≤ 2*t) (tn : 2*t ≤ N/5) (v : Bool)
    (refines : ∀ x y, l 0 x = l 0 y → c x = c y) (hp : 0 ≤ p)
    (small :
      (∀ x ∈ S, visits (bitStep (w 1)) S c (2*t) x / (Fintype.card (Fin (2*t) → Fin (N/5)):ℝ) ≤ p) ∨
      (∀ x ∈ S, visits (bitStep (w 2)) S c (2*(2*t)) x /
        (Fintype.card (Fin (2*(2*t)) → Fin (N/5)):ℝ) ≤ p)) :
    (avg fun x ↦ avg fun a : Fin (2*s) → Fin (N/5) ↦ avg fun b : Fin (2*t) → Fin (N/5) ↦
     avg fun f : Fin (2*(2*t)) → Fin (N/5) ↦
      (if matched S l (move (w 0) a x) (move (w 1) b x) (move (w 2) f x) then (1:ℝ) else 0) *
        (if quartic N x = v then 1 else -1)) ^ 2 ≤
      (scaleLoss (N/5) s)^2 * p + 2 * scaleLoss (N/5) t := by
  have np : 0 < N/5 := by omega
  have : Nonempty (Fin (N/5)) := ⟨⟨0,np⟩⟩
  have one (d : ℕ) (hd : 0 < d) : momentBound (N/5) d ≤ scaleLoss (N/5) d ^ 2 := by
    simpa only [one_mul,pow_one] using scaled_moment (k:=1) np hd (by decide) (by decide)
  have two : momentBound (N/5) (2*t) ≤ (scaleLoss (N/5) t ^ 2) ^ 2 :=
    scaled_moment np ht (by decide) (by decide)
  let F := indicator S (l 1) (l 2)
  let G := indicator S (l 0) (l 2)
  let H := indicator S (l 0) (l 1)
  let k (x : Bits (Fin N)) (a : Fin (2*s) → Fin (N/5)) (b : Fin (2*t) → Fin (N/5))
      (f : Fin (2*(2*t)) → Fin (N/5)) : ℝ := if quartic N (shift w x a b f) = v then 1 else -1
  have hk : ∀ x a b f, (k x a b f)^2 ≤ 1 := by intros; unfold k; split <;> norm_num
  simp_rw [← indicator_network]
  rw [translate_scores w s t (2*t) v (indicator S (l 1) (l 2)) (indicator S (l 0) (l 2))
    (indicator S (l 0) (l 1))]
  have e := restricted_tensor (p:=p) (A:=Fin (2*s) → Fin (N/5))
    (X:=Bits (Fin N)) (L:=L) (B:=Fin (2*t) → Fin (N/5)) (C:=Fin (2*(2*t)) → Fin (N/5))
    (fun x a f ↦ G (move (w 0) a (move (w 2) f x)))
    (fun x a b ↦ H (move (w 1) b (move (w 0) a x))) k
    (fun a d ↦ direction (w 0) a = direction (w 0) d)
    (fun b e ↦ direction (w 1) b = direction (w 1) e)
    (m:=scaleLoss (N/5) t) (fun _ _ _ ↦ indicator_unit S (l 0) (l 2) _)
    (fun _ _ _ ↦ indicator_unit S (l 0) (l 1) _) hk (exp_pos _).le
    ((coincidence (w 1) ht np).trans (one t ht))
    (fun a d b e r h ↦ (ordered_corners (t:=t) hw hn (by omega) tn st
      (by omega) v a d b e r h).trans two)
    (fun x b f ↦ F (move (w 1) b (move (w 2) f x))) (fun _ _ _ ↦ indicator_unit S (l 1) (l 2) _)
    (fun a d _ ↦ Mixture.diagonal (s:=s) (t:=t) (u:=2*t) S l c refines w hp small k hk a d)
  exact e.trans (add_le_add
    (mul_le_mul_of_nonneg_right ((coincidence (w 0) hs np).trans (one s hs)) hp) le_rfl)

end Branching.Program.Family.Canonical
end
