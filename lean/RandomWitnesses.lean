import MidpointLists

/-!
# Joint laws of records and perturbed inputs

Each observation sees two colors. Contracting square roots of conditional
probabilities counts compatible triples. The entropy of the record given
the input is subtracted in full, allowing randomized choice of witnesses.
-/

noncomputable section
namespace Branching.ThreeReturns.Mixture
open Finset Real TraceBias
open scoped Classical
variable {A B C L J X : Type} [Fintype A] [Fintype B]
    [Fintype C] [Fintype L] [Fintype J] [Fintype X]

/-- A record stores one value for each of the three colors. -/
abbrev Record (L : Type) := L × L × L

/-- This is the pair visible from one direction. -/
def side (r : Record L) : Fin 3 → L × L :=
  ![(r.2.1,r.2.2),(r.1,r.2.2),(r.1,r.2.1)]

/-- This selects the component of the specified color. -/
def colour (r : Record L) : Fin 3 → L := ![r.1,r.2.1,r.2.2]

omit [Fintype L] in
/-- Agreement on a side forces agreement in each of the two visible colors. -/
theorem share {i j : Fin 3} (h : i ≠ j) {r s : Record L} (e : side r i = side s i) :
    colour r j = colour s j := by
  fin_cases i <;> fin_cases j <;> simp_all [side,colour]

/-- The contraction is a sum over the triples of record components. -/
theorem network_sum (f g h : L × L → ℝ) :
    network f g h = ∑ r : Record L, f (side r 0) * g (side r 1) * h (side r 2) := by
  rw [Fintype.sum_prod_type,sum_comm]
  simp only [network,pairing,join,mul_one,mul_sum]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by simp [side,mul_assoc]

/-- Unit energy in each of the three factors bounds the contraction by one. -/
theorem network_le {f g h : L × L → ℝ}
    (hf : energy f ≤ 1) (hg : energy g ≤ 1) (hh : energy h ≤ 1) : network f g h ≤ 1 := by
  have e : energy (join g h 1) ≤ 1 := by
    have t := turnover g g h h 1 1
    have p := pairing_unit (gram_unit hg hg) (gram_unit hh hh)
    rw [one_mul,mul_one] at t
    have e : energy (join g h 1) = pairing (join g h 1) (join g h 1) := by
      simp only [energy,pairing,pow_two]
    rw [e,t]
    nlinarith only [p]
  unfold network
  nlinarith only [pairing_unit hf e]

end Branching.ThreeReturns.Mixture
end

noncomputable section
namespace Branching.ThreeReturns.Trial
open Real Finset Program.ClockEntropy Mixture
open scoped Classical
variable {X D Y C : Type} {S : Finset X} [Fintype D] [Fintype C]
  (Q : Trial S D) (m : X → D → Y × C)

/-- Square roots place each conditional law in the Euclidean unit ball. -/
def amplitude (y : Y) (c : C) := √(Q.posterior m (y,c))

/-- The square roots of conditional probabilities have energy at most one. -/
theorem amplitude_unit (y : Y) : energy (Q.amplitude m y) ≤ 1 := by
  have v := Q.posterior_ok m
  unfold energy amplitude
  simp only [sq_sqrt (v.1 _)]
  exact v.2.1 y

/-- A positive amplitude comes from a realized observation and its visible pair. -/
theorem amplitude_origin {y : Y} {c : C} (h : 0 < Q.amplitude m y c) :
    ∃ x ∈ S, ∃ d, 0 < Q.q x d ∧ m x d = (y,c) := by
  by_contra! bad
  have z : push S m Q.q (y,c) = 0 := by
    refine sum_eq_zero fun x hx ↦ sum_eq_zero fun d _ ↦ ?_
    split
    next e =>
      exact le_antisymm (not_lt.mp (fun p ↦ bad x hx d p e)) (Q.nonneg _ hx _)
    rfl
  simp [amplitude,posterior,z] at h

/-- The observed pair of every positive atom has positive amplitude. -/
theorem amplitude_used {x : X} (hx : x ∈ S) {d : D} (p : 0 < Q.q x d) :
    0 < Q.amplitude m (m x d).1 (m x d).2 :=
  sqrt_pos.mpr ((Q.posterior_ok m).2.2 x hx d p)

end Branching.ThreeReturns.Trial
end

noncomputable section
namespace Branching.ThreeReturns.Trial
open Real Finset Program.ClockEntropy Mixture
open scoped Classical
variable {X D Y C : Type} {S : Finset X} [Fintype D] [Fintype C]
  (Q : Trial S D)
  (M : Fin 3 → X → D → Y × C)

/-- All pair marginals are calculated under the same joint law. -/
def overlap (x : X) (d : D) :=
  ∏ i, Q.amplitude (M i) (M i x d).1 (M i x d).2

/-- This is the conditional entropy of the choices given the start, in nats. -/
def choiceEntropy (Q : Trial S D) := -av S (fun x ↦ ∑ d, Q.q x d * log (Q.q x d))

/-- This is half the sum of the three posterior entropies of visible pairs. -/
def sideEntropy := (∑ i, Q.conditional (M i))/2

/-- The expected log product of the amplitudes is the negative posterior cost. -/
theorem log_overlap :
    av S (fun x ↦ ∑ d, Q.q x d * log (Q.overlap M x d)) = -Q.sideEntropy M := by
  let l (i : Fin 3) (x : X) (d : D) := Q.q x d * log (Q.posterior (M i) (M i x d))
  have a (x) (hx : x ∈ S) (d) :
      Q.q x d * log (Q.overlap M x d) = (∑ i, l i x d)/2 := by
    rcases (Q.nonneg x hx d).eq_or_lt with e|e
    · simp [l,← e]
    rw [overlap,log_prod fun i _ ↦ (Q.amplitude_used (M i) hx e).ne']
    rw [mul_sum,sum_div]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [amplitude,log_sqrt ((Q.posterior_ok (M i)).1 _)]
    unfold l
    rw [Prod.mk.eta,mul_div_assoc]
  unfold sideEntropy conditional cost
  rw [sum_neg_distrib,neg_div,neg_neg,← av_sum]
  unfold av
  conv_rhs => rw [div_right_comm,Finset.sum_div]
  congr 1
  refine sum_congr rfl fun x hx ↦ ?_
  conv_rhs => rw [sum_comm,Finset.sum_div]
  exact sum_congr rfl fun d _ ↦ a x hx d

end Branching.ThreeReturns.Trial
end

noncomputable section
namespace Branching.ThreeReturns.Trial
open Real Finset Program.ClockEntropy Mixture
open scoped Classical
variable {X D Y C : Type} {S : Finset X} [Fintype D] [Fintype C]
  (Q : Trial S D)
  (M : Fin 3 → X → D → Y × C)

/-- The product of the three amplitudes is nonnegative. -/
theorem overlap_nn (x : X) (d : D) : 0 ≤ Q.overlap M x d :=
  prod_nonneg fun _ _ ↦ sqrt_nonneg _

/-- Jensen’s inequality gives a lower bound on total overlap from conditional entropies. -/
theorem overlap_mass (ne : S.Nonempty) :
    S.card * exp (Q.choiceEntropy - Q.sideEntropy M) ≤ ∑ x ∈ S, ∑ d, Q.overlap M x d := by
  let a := Q.choiceEntropy - Q.sideEntropy M
  let g (x : X) := ∑ d, Q.q x d * (log (Q.overlap M x d) - log (Q.q x d))
  have eq : av S g = a := by
    unfold g a choiceEntropy
    simp only [mul_sub,sum_sub_distrib]
    rw [av_sub,Q.log_overlap M];ring
  have cost (x) (hx : x ∈ S) :
      (g x-a+1)*exp a ≤ ∑ d, Q.overlap M x d := by
    obtain ⟨p,l⟩ := gibbs (Q.q x) (Q.overlap M x) (Q.nonneg _ hx) (Q.norm _ hx)
      (Q.overlap_nn M x) (fun d hd ↦ prod_pos fun i _ ↦ Q.amplitude_used _ hx hd)
    have t := mul_le_mul_of_nonneg_right (add_one_le_exp (g x-a)) (exp_pos a).le
    rw [← exp_add,sub_add_cancel] at t
    exact t.trans ((exp_le_exp.mpr l).trans_eq (exp_log p))
  refine le_trans ?_ (sum_le_sum cost)
  have cp : 0 < (S.card:ℝ) := by exact_mod_cast ne.card_pos
  have eq' := (div_eq_iff cp.ne').mp eq
  rw [← sum_mul,sum_add_distrib,sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,eq']
  unfold a;exact le_of_eq (by ring)

end Branching.ThreeReturns.Trial
end

noncomputable section
namespace Branching.ThreeReturns.Mixture
open Finset Real TraceBias
open scoped Classical
variable {A B C L J X : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype L] [Fintype J]
open Program.ClockEntropy
variable {S : Finset X} (Q : Trial S (Record L × A × B × C))
variable (z : X → A × B × C → Fin 3 → X)

/-- One draw supplies three views of the same record. -/
def views (i : Fin 3) (x : X) (d : Record L × A × B × C) := (z x d.2 i,side d.1 i)

/-- This contraction sums the products of posterior amplitudes at the three observations. -/
def affinity (x : X) (d : A × B × C) :=
  network (Q.amplitude (views z 0) (z x d 0))
    (Q.amplitude (views z 1) (z x d 1)) (Q.amplitude (views z 2) (z x d 2))

/-- The contraction sums the overlap over all records for a prescribed triple of strings. -/
theorem affinity_sum (x : X) (d : A × B × C) :
    affinity Q z x d = ∑ a : Record L, Q.overlap (views z) x (a,d) := by
  rw [affinity,network_sum]
  exact sum_congr rfl fun r _ ↦ by rw [Trial.overlap,Fin.prod_univ_three];rfl

/-- The sum of products of the three posterior amplitudes belongs to the unit interval. -/
theorem affinity_unit (x : X) (d : A × B × C) :
    0 ≤ affinity Q z x d ∧ affinity Q z x d ≤ 1 := by
  refine ⟨?_,network_le (Q.amplitude_unit ..) (Q.amplitude_unit ..) (Q.amplitude_unit ..)⟩
  rw [affinity_sum]
  exact sum_nonneg fun r _ ↦ Q.overlap_nn ..

/-- Summing the overlap over all choices gives the total mass of the contraction. -/
theorem affinity_mean (x : X) :
    (∑ d, Q.overlap (views z) x d) =
      (Fintype.card (A × B × C):ℝ) * avg (affinity Q z x) := by
  rw [Fintype.sum_prod_type,sum_comm]
  have e : ∀ d, (∑ a, Q.overlap (views z) x (a,d)) = affinity Q z x d :=
    fun d ↦ (affinity_sum _ _ _ _).symm
  simp_rw [e]
  rw [avg_eq]
  by_cases ne : Nonempty (A × B × C)
  · exact (mul_div_cancel₀ _ (by positivity)).symm
  · let _ := not_nonempty_iff.mp ne
    simp

end Branching.ThreeReturns.Mixture
end

noncomputable section
namespace Branching.ThreeReturns.Mixture
open Finset Real TraceBias
open scoped Classical
variable {A B C L J X : Type} [Fintype A] [Fintype B]
    [Fintype C] [Fintype L] [Fintype J] [Fintype X]
open Program.ClockEntropy
variable {S : Finset X} (Q : Trial S (Record L × A × B × C))
variable (z : X → A × B × C → Fin 3 → X)
variable [Nonempty (A × B × C)]
/-- Entropy of the randomization at the center is deducted in full. -/
def information := log (Fintype.card (A × B × C)) - Q.choiceEntropy + Q.sideEntropy (views z)

omit [Fintype X] in
/-- The information cost controls the mean contraction on the chosen starts. -/
theorem experiment (ne : S.Nonempty) :
    S.card * exp (-information Q z) ≤ ∑ x ∈ S, avg (affinity Q z x) := by
  have h := Q.overlap_mass (views z) ne
  simp_rw [affinity_mean] at h
  rw [← mul_sum] at h
  have e : -information Q z = (Q.choiceEntropy - Q.sideEntropy (views z)) -
      log (Fintype.card (A × B × C)) := by unfold information;ring
  rw [e,exp_sub,exp_log (by positivity),← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm
    (∑ x ∈ S, avg (affinity Q z x))]
  exact h

/-- Dropping the sign on a restricted set costs at most twice the density of errors. -/
theorem mean_signed {I : Type} [Fintype I] [Nonempty I] (S : Finset X)
    (f : X → I → ℝ) (h : ∀ x d, 0 ≤ f x d ∧ f x d ≤ 1) (P Bad : X → Prop)
    (guard : ∀ x, ∀ d, 0 < f x d → ¬ P x → Bad x) :
    (∑ x ∈ S, avg (f x)) / Fintype.card X ≤
    (avg fun x ↦ avg fun d ↦ f x d * (if P x then 1 else -1)) +
      2 * ((univ.filter Bad).card / (Fintype.card X:ℝ)) := by
  have pt (x : X) : avg (f x) ≤
      (avg fun d ↦ f x d * (if P x then 1 else -1)) +
      (if Bad x then (2:ℝ) else 0) := by
    rw [avg_factor]
    have l : avg (f x) ≤ 1 := avg_bound fun d ↦ (h x d).2
    by_cases p : P x
    · rw [ite_eq_left p,mul_one];split <;> linarith
    rw [ite_eq_right p]
    by_cases b : Bad x
    · rw [ite_eq_left b];linarith
    rw [ite_eq_right b]
    have e : avg (f x) ≤ 0 := avg_bound fun d ↦ le_of_not_gt
      fun hd ↦ b (guard _ _ hd p)
    linarith
  have step := sum_le_sum (s:=univ) fun x _ ↦ pt x
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul] at step
  have all := sum_le_sum_of_subset_of_nonneg
    (subset_univ S) (fun x _ _ ↦ show 0 ≤ avg (f x) by
      rw [avg_eq]; exact div_nonneg (sum_nonneg fun d _ ↦ (h x d).1) (by positivity))
  rw [avg_eq,← mul_div_assoc,← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact all.trans (step.trans_eq (by ring))

/-- The signed contraction pays at most twice the relative number of errors. -/
theorem paid (ne : S.Nonempty) (P Bad : X → Prop)
    (guard : ∀ x, ∀ d, 0 < affinity Q z x d → ¬ P x → Bad x) :
    S.card * exp (-information Q z) / Fintype.card X ≤
    (avg fun x ↦ avg fun d ↦ affinity Q z x d * (if P x then 1 else -1)) +
      2 * ((univ.filter Bad).card / (Fintype.card X:ℝ)) := by
  exact (div_le_div_of_nonneg_right (experiment Q z ne) (by positivity)).trans
    (mean_signed S (affinity Q z) (affinity_unit Q z) P Bad guard)

end Branching.ThreeReturns.Mixture
end

noncomputable section
namespace Branching.Program.Witness.Graph
open Finset TraceBias ThreeReturns ThreeReturns.Walk ThreeReturns.Mixture ClockEntropy Real
open scoped Classical
variable {X V L : Type} {G : Graph X V} {l : List ℕ} {ts : List V}
  {q : V} {c : ℕ → Fin 3} {w : L → ℕ → Word X}

/-- A record assigns one actual test word to every slot of its color. -/
def recordWord (w : L → ℕ → Word X) (c : ℕ → Fin 3) (r : Record L) (j : ℕ) :=
  w (colour r (c j)) j

/-- Each visible component must specify a realizable word for the corresponding slot. -/
def authentic (G : Graph X V) (q : V) (l : List ℕ) (ts : List V)
    (w : L → ℕ → Word X) (c : ℕ → Fin 3) (i : Fin 3) (y : Bits X) (u : L × L) : Prop :=
  ∃ (r : Record L) (x : Bits X), side r i = u ∧ G.reads x (recordWord w c r) q l ts ∧
    ∀ j < l.length, i ≠ c j → Fits y (recordWord w c r j)

/-- A valid record yields a compatible walk within the sum of the slot capacities. -/
theorem record_walk {x : Bits X} {y : Fin 3 → Bits X} {r : Record L}
    (sep : ∀ i j : Fin 3, i ≠ j → ∀ k, x k = y i k ∨ x k = y j k)
    (hit : ∀ i, G.authentic q l ts w c i (y i) (side r i)) :
    ∃ u, G.Walk q u G.sink ∧ Fits x u ∧ u.length ≤ l.sum := by
  induction l generalizing q ts with
  | nil =>
    obtain ⟨_,_,_,h,_⟩ := hit 0
    rw [reads] at h
    rw [h.2]
    exact ⟨[],.empty _,by simp [Fits],by simp⟩
  | cons a l ih =>
    cases ts with
    | nil =>
      obtain ⟨_,_,_,h,_⟩ := hit 0
      exact False.elim h
    | cons t ts =>
      have two : ∀ k : Fin 3, ∃ i j : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by decide
      obtain ⟨i,j,ne,hi,hj⟩ := two (c l.length)
      have tail (k : Fin 3) : G.authentic t l ts w c k (y k) (side r k) := by
        obtain ⟨a',x',e,h,f⟩ := hit k
        rw [reads] at h
        exact ⟨a',x',e,h.2.2,fun j hj ↦ f j (by simp;omega)⟩
      obtain ⟨u,path,ok,cap⟩ := ih tail
      obtain ⟨b,_,ei,walk,p⟩ := hit i
      obtain ⟨d,_,ej,_,z⟩ := hit j
      have e : recordWord w c b l.length = recordWord w c d l.length := by
        unfold recordWord
        rw [share hi ei,share hj ej]
      rw [reads] at walk
      have fit : Fits x (recordWord w c b l.length) := by
        intro bit mem
        rcases sep i j ne bit.1 with l'|l'
        · exact l'.trans (p l.length (by simp) hi bit mem)
        rw [e] at mem
        exact l'.trans (z l.length (by simp) hj bit mem)
      exact ⟨_++u,walk.1.1.join path,fits_append.mpr ⟨fit,ok⟩,
        by rw [List.length_append,List.sum_cons];exact Nat.add_le_add walk.1.2 cap⟩

end Branching.Program.Witness.Graph
end

noncomputable section
namespace Branching.Program.Witness.Graph
open Finset TraceBias ThreeReturns ThreeReturns.Walk ThreeReturns.Mixture ClockEntropy Real
open scoped Classical
variable {X V L : Type} {G : Graph X V} {l : List ℕ} {ts : List V}
  {q : V} {c : ℕ → Fin 3} {w : L → ℕ → Word X}
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype L]
  {S : Finset (Bits X)} {Q : Trial S (Record L × A × B × C)}
  {z : Bits X → A × B × C → Fin 3 → Bits X}

/-- On a supported draw, concatenate at the original input and require
each of the two visible copies of a word to keep all its answers. -/
def lawful (G : Graph X V) (l : List ℕ) (ts : List V)
    (w : L → ℕ → Word X) (c : ℕ → Fin 3)
    (Q : Trial S (Record L × A × B × C)) (z : Bits X → A × B × C → Fin 3 → Bits X) : Prop :=
  ∀ x ∈ S, ∀ d, 0 < Q.q x d →
    G.reads x (recordWord w c d.1) G.source l ts ∧
    ∀ i j, j < l.length → i ≠ c j → Fits (z x d.2 i) (recordWord w c d.1 j)

/-- A positive contraction and the observation rules certify a timely walk. -/
theorem lawful.walk (h : G.lawful l ts w c Q z)
    (sep : ∀ x d, ∀ i j : Fin 3, i ≠ j → ∀ k, x k = z x d i k ∨ x k = z x d j k)
    (x : Bits X) (d : A × B × C) (pay : 0 < Mixture.affinity Q z x d) :
    G.Short l.sum x := by
  rw [affinity_sum] at pay
  obtain ⟨r,hr⟩ : ∃ r : Record L, 0 < ∏ i, Q.amplitude (views z i) (z x d i) (side r i) := by
    by_contra! no
    exact (not_le.mpr pay) (sum_nonpos fun i _ ↦ no i)
  refine record_walk (G:=G) (ts:=ts) (l:=l) (r:=r) (w:=w) (c:=c) (sep x d) ?_
  intro i
  have u : 0 < Q.amplitude (views z i) (z x d i) (side r i) := by
    refine lt_of_le_of_ne (sqrt_nonneg _) ?_
    intro zero
    exact hr.ne' (prod_eq_zero (mem_univ i) zero.symm)
  obtain ⟨y,hy,e,p,eq⟩ := Q.amplitude_origin _ u
  have v := h y hy e p
  have hh : z y e.2 i = z x d i := congrArg Prod.fst eq
  rw [← hh]
  exact ⟨e.1,y,congrArg Prod.snd eq,v.1,v.2 i⟩

end Branching.Program.Witness.Graph
end

noncomputable section
namespace Branching.Program.SuperlinearTime
open Finset Real TraceBias ThreeReturns ThreeReturns.Walk Family.Canonical
open Witness Witness.Graph ClockEntropy
open scoped Classical
variable {N p t n D T : ℕ} {Q : Type} {G : Graph (Fin N) Q}
  {A B L : Finset (Bits (Fin N))} {b : Bool} {S : ℝ}

open ThreeReturns.Mixture
variable {U : Type} [Fintype U] {c : ℕ → Fin 3} {w : U → ℕ → Word (Fin N)}

/-- The full strings in the three pools have lengths in ratio one to two to four. -/
abbrev Directions (N t : ℕ) := (Fin (2*t) → Fin (N/5)) × (Fin (2*(2*t)) → Fin (N/5)) ×
  (Fin (2*(4*t)) → Fin (N/5))

/-- Three terminal observations use the whole strings, before any halving. -/
def observations (x : Bits (Fin N)) (d : Directions N t) : Fin 3 → Bits (Fin N) :=
  ![move (threePools N 0) d.1 x, move (threePools N 1) d.2.1 x, move (threePools N 2) d.2.2 x]

/-- Each observation changes its own pool by a string of addresses. -/
theorem observed_move (x : Bits (Fin N)) (d : Directions N t) (i : Fin 3) :
    ∃ k, ∃ a : Fin k → Fin (N/5), observations x d i = move (threePools N i) a x := by
  fin_cases i
  · exact ⟨_,d.1,rfl⟩
  · exact ⟨_,d.2.1,rfl⟩
  · exact ⟨_,d.2.2,rfl⟩

/-- At every coordinate at least one of any two observations agrees with the center. -/
theorem separated_observations (x : Bits (Fin N)) (d : Directions N t)
    (i k : Fin 3) (hik : i ≠ k) (j : Fin N) :
    x j = observations x d i j ∨ x j = observations x d k j := by
  obtain ⟨_,a,h⟩ := observed_move x d i
  obtain ⟨_,b,h'⟩ := observed_move x d k
  rw [h,h']
  by_cases hj : ∀ u, threePools N i u ≠ j
  · exact Or.inl (unchanged_off_pool _ _ a j hj).symm
  push Not at hj
  obtain ⟨u,hu⟩ := hj
  exact Or.inr (unchanged_off_pool _ _ b j
    (fun v eq ↦ (table N).pools.apart i k hik u v (hu.trans eq.symm))).symm

end Branching.Program.SuperlinearTime
end

noncomputable section
namespace Branching.Program.SuperlinearTime
open Finset Real TraceBias ThreeReturns ThreeReturns.Walk Family.Canonical
open Witness Witness.Graph ClockEntropy
open scoped Classical
variable {N p t n D T : ℕ} {Q : Type} {G : Graph (Fin N) Q}
  {A B L : Finset (Bits (Fin N))} {b : Bool} {S : ℝ}

open ThreeReturns.Mixture
variable {U : Type} [Fintype U] {c : ℕ → Fin 3} {w : U → ℕ → Word (Fin N)}
variable (E : Trial B (Record U × Directions N t))

/-- The tensor estimate bounds the signed contraction for the actual three observations. -/
theorem signed_affinity (hn : 5 ≤ N) (ht : 0 < t) (tn : 4*t ≤ N/5) (v : Bool) :
    (avg fun x ↦ avg fun d ↦ affinity E observations x d *
      (if quartic N x = v then 1 else -1)) ≤ 2 * scaleLoss (N/5) t := by
  simp_rw [avg_pair]
  exact weighted_lengths hn ht tn v (E.amplitude (views observations 0))
    (E.amplitude (views observations 1)) (E.amplitude (views observations 2))
    (E.amplitude_unit _) (E.amplitude_unit _) (E.amplitude_unit _)

end Branching.Program.SuperlinearTime
end

noncomputable section
namespace Branching.Program.SuperlinearTime
open Finset Real TraceBias ThreeReturns ThreeReturns.Walk Family.Canonical
open Witness Witness.Graph ClockEntropy
open scoped Classical
variable {N p t n D T : ℕ} {Q : Type} {G : Graph (Fin N) Q}
  {A B L : Finset (Bits (Fin N))} {b : Bool} {S : ℝ}

open ThreeReturns.Mixture
variable {U : Type} [Fintype U] {c : ℕ → Fin 3} {w : U → ℕ → Word (Fin N)}
variable (E : Trial B (Record U × Directions N t))

/-- The two exponential losses can be combined at a cost of the logarithm of four. -/
theorem choice_cost {a u v : ℝ} (h : exp (-a) ≤ 2 * exp (-u) + 2 * exp (-v)) :
    min v u ≤ a + log 4 := by
  have g : exp (-a) ≤ exp (log 4 - min v u) := by
    rw [exp_sub,exp_log (by norm_num),div_eq_mul_inv,← exp_neg]
    linarith [exp_le_exp.mpr (neg_le_neg (min_le_right v u)),
      exp_le_exp.mpr (neg_le_neg (min_le_left v u))]
  linarith [exp_le_exp.mp g]

/-- Terminals and words may be sampled jointly, with arbitrary dependence. -/
theorem mixed_cost {l : List ℕ} {ts : List Q} (hn : 5 ≤ N) (ht : 0 < t)
    (tn : 4*t ≤ N/5) (ne : B.Nonempty) (len : l.sum = T)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D))
    (ok : G.lawful l ts w c E observations) :
    min (D * log 2) (t * (log (((N/5:ℕ):ℝ)/t) - 190)) ≤
      deficit N B.card * log 2 + information E observations + log 4 := by
  have : Nonempty (Fin (N/5)) := ⟨⟨0,by omega⟩⟩
  have pos : (0:ℝ) < B.card := by exact_mod_cast ne.card_pos
  have a := paid E observations ne (fun x ↦ quartic N x = b)
    (fun x ↦ G.Short T x ∧ quartic N x ≠ b) (fun x d price bad ↦ by
      have short := ok.walk separated_observations x d price
      rw [len] at short
      exact ⟨short,bad⟩)
  apply choice_cost
  refine le_trans ?_ (add_le_add (signed_affinity E hn ht tn b |>.trans_eq ?_)
    (mul_le_mul_of_nonneg_left (deadline_error _ err) (by norm_num)))
  · rw [deficit_nat,neg_add,neg_sub,exp_add,exp_sub,exp_log pos,exp_log (by positivity)]
    rw [div_mul_eq_mul_div]
    convert! a using 1
    congr!
  · rw [scaleLoss,neg_mul]

end Branching.Program.SuperlinearTime
end

noncomputable section
namespace Branching.Program.SuperlinearTime
open Finset Real TraceBias ThreeReturns ThreeReturns.Walk Family.Canonical
open Witness Witness.Graph ClockEntropy
open scoped Classical
variable {N p t n D T : ℕ} {Q : Type} {G : Graph (Fin N) Q}
  {A B L : Finset (Bits (Fin N))} {b : Bool} {S : ℝ}

open ThreeReturns.Mixture
variable {U : Type} [Fintype U] {c : ℕ → Fin 3} {w : U → ℕ → Word (Fin N)}
variable (E : Trial B (Record U × Directions N t))

/-- At the chosen scale the information cost and the deficit must pay the stated rate. -/
theorem information_rate {l : List ℕ} {ts : List Q} {j : ℝ} (hn : 5 ≤ N) (hd : D ≤ N)
    (ht : 0 < t) (hj : 8 ≤ j) (js : (t:ℝ) * exp j ≤ 2*D)
    (ne : B.Nonempty) (len : l.sum = T)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D))
    (ok : G.lawful l ts w c E observations) :
    t * (j-200) ≤ deficit N B.card * log 2 + information E observations := by
  obtain ⟨tn,bd⟩ := joint_scale hn hd ht hj js
  have paid := mixed_cost E hn ht tn ne len err ok
  have mass : exp (-min (D*log 2) (t * (log (((N/5:ℕ):ℝ)/t) - 190))) ≤
      exp (log 3 + -(t:ℝ)*(j-195)) := by
    rw [exp_add,exp_log (by norm_num)]
    unfold scaleLoss at bd
    rcases le_total ((D:ℝ)*log 2) (t * (log (((N/5:ℕ):ℝ)/t) - 190)) with le|le
    · rw [min_eq_left le]
      linarith [exp_pos (-(t:ℝ)*(log (((N/5:ℕ):ℝ)/t) - 190))]
    · rw [min_eq_right le,← neg_mul]
      linarith [exp_pos (-((D:ℝ)*log 2)),exp_pos (-(t:ℝ)*(log (((N/5:ℕ):ℝ)/t) - 190))]
  linarith only [exp_le_exp.mp mass,paid,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4),show (1:ℝ) ≤ t by exact_mod_cast ht]

end Branching.Program.SuperlinearTime
end

noncomputable section
namespace Branching.ThreeReturns.Trial
open Real Finset
open scoped Classical
variable {X J : Type} [Fintype J] {B : Finset X} (Q : Trial B J)
open Program.ClockEntropy
variable {D : Type} [Fintype D] {m : ℕ} (F : X → J → Finset D) (hm : 0 < m)
  (size : ∀ x ∈ B, ∀ r, 0 < Q.q x r → m ≤ (F x r).card)

/-- Conditional on the chosen record, draw uniformly from its own set. -/
def follow (Q : Trial B J) (F : X → J → Finset D) (hm : 0 < m)
    (size : ∀ x ∈ B, ∀ r, 0 < Q.q x r → m ≤ (F x r).card) : Trial B (J × D) where
  q x d := if d.2 ∈ F x d.1 then Q.q x d.1 / (F x d.1).card else 0
  nonneg x hx d := by split <;> [exact div_nonneg (Q.nonneg x hx d.1) (by positivity);exact le_rfl]
  norm x hx := by
    rw [Fintype.sum_prod_type,← Q.norm x hx]
    refine sum_congr rfl fun r _ ↦ ?_
    rcases (Q.nonneg x hx r).eq_or_lt with h|h
    · simp [← h]
    have t : (0:ℝ) < (F x r).card := by exact_mod_cast hm.trans_le (size x hx r h)
    simp only
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
    field_simp

include hm size in
/-- An atom of the extended law has a possible record and an allowed string. -/
theorem follow_used {x : X} (hx : x ∈ B) {r : J} {d : D}
    (h : 0 < (Q.follow F hm size).q x (r,d)) :
    0 < Q.q x r ∧ d ∈ F x r := by
  by_cases hd : d ∈ F x r
  · refine ⟨lt_of_le_of_ne (Q.nonneg x hx r) ?_,hd⟩
    intro a
    simp [follow,← a] at h
  simp [follow,hd] at h

end Branching.ThreeReturns.Trial
end

noncomputable section
namespace Branching.ThreeReturns.Trial
open Real Finset
open scoped Classical
variable {X J : Type} [Fintype J] {B : Finset X} (Q : Trial B J)
open Program.ClockEntropy
variable {D : Type} [Fintype D] {m : ℕ} (F : X → J → Finset D) (hm : 0 < m)
  (size : ∀ x ∈ B, ∀ r, 0 < Q.q x r → m ≤ (F x r).card)

include hm size in
/-- An additional uniform choice adds at least the logarithm of its size threshold. -/
theorem follow_entropy (ne : B.Nonempty) :
    Q.choiceEntropy + log m ≤ (Q.follow F hm size).choiceEntropy := by
  let q := Q.follow F hm size
  have point (x : X) (hx : x ∈ B) (r : J) :
      (∑ d, q.q x (r,d) * log (q.q x (r,d))) ≤ Q.q x r * log (Q.q x r) - Q.q x r * log m := by
    rcases (Q.nonneg x hx r).eq_or_lt with h|h
    · simp [q,follow,← h]
    have t : (0:ℝ) < (F x r).card := by exact_mod_cast hm.trans_le (size x hx r h)
    simp only [q,follow,ite_mul,zero_mul]
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
    rw [sum_congr (s₂:=F x r)
      (g:=fun _ ↦ Q.q x r / (F x r).card * log (Q.q x r / (F x r).card))
      rfl (fun d hd ↦ by rw [ite_eq_left hd]),sum_const,nsmul_eq_mul]
    have lg := log_le_log (by exact_mod_cast hm : (0:ℝ) < m)
      (by exact_mod_cast size x hx r h : (m:ℝ) ≤ (F x r).card)
    rw [log_div h.ne' t.ne',← mul_assoc,mul_div_cancel₀ _ t.ne']
    linarith [mul_le_mul_of_nonneg_left lg h.le]
  have row (x : X) (hx : x ∈ B) :
      (∑ d, q.q x d * log (q.q x d)) - (∑ r, Q.q x r * log (Q.q x r)) ≤ -log m := by
    have rr := sum_le_sum (s:=univ) fun r _ ↦ point x hx r
    rw [sum_sub_distrib,← sum_mul,Q.norm _ hx,one_mul] at rr
    rw [Fintype.sum_prod_type]
    linarith only [rr]
  have a := av_bound ne row
  rw [av_sub] at a
  unfold choiceEntropy
  unfold q at a
  linarith only [a]

end Branching.ThreeReturns.Trial
end

noncomputable section
namespace Branching.Program.SuperlinearTime
open Finset Real TraceBias ThreeReturns ThreeReturns.Walk Family.Canonical
open Witness Witness.Graph ClockEntropy
open scoped Classical
variable {N p t n D T : ℕ} {Q : Type} {G : Graph (Fin N) Q}
  {A B L : Finset (Bits (Fin N))} {b : Bool} {S : ℝ}

open ThreeReturns.Mixture
variable {U : Type} {c : ℕ → Fin 3} {w : U → ℕ → Word (Fin N)}
variable {m : ℕ} {P : Partition G L T p}

/-- A site is unused when neither visible color tests it. -/
def unused (w : U → ℕ → Word (Fin N)) (c : ℕ → Fin 3)
    (p : ℕ) (r : Record U) (i : Fin 3) : Finset (Fin (N/5)) :=
  univ.filter fun a ↦ ∀ j < p, i ≠ c j → threePools N i a ∉ support (recordWord w c r j)

/-- An eligible record gives a valid walk and leaves sufficiently many unused sites. -/
def eligible (P : Partition G L T p) (w : U → ℕ → Word (Fin N)) (c : ℕ → Fin 3)
    (m : ℕ) (x : W N) (r : Record U) :=
  G.reads x (recordWord w c r) G.source P.lengths P.endpoints ∧
    ∀ i, m ≤ (unused w c p r i).card

/-- This set contains the strings drawn from unused sites in one pool. -/
def available (w : U → ℕ → Word (Fin N)) (c : ℕ → Fin 3)
    (p : ℕ) (r : Record U) (i : Fin 3) (k : ℕ) :=
  Fintype.piFinset (fun _ : Fin k ↦ unused w c p r i)

/-- The allowed strings draw their addresses only from unused sites. -/
def sequences (w : U → ℕ → Word (Fin N)) (c : ℕ → Fin 3)
    (p t : ℕ) (_x : W N) (r : Record U) : Finset (Directions N t) :=
  available w c p r 0 (2*t) ×ˢ (available w c p r 1 (2*(2*t)) ×ˢ available w c p r 2 (2*(4*t)))

/-- The lower bounds on free sites multiply across the three independent strings. -/
theorem sequences_card {x : W N} {r : Record U} (ok : eligible P w c m x r) :
    m ^ (14*t) ≤ (sequences w c p t x r).card := by
  simp only [sequences,available,card_product,Fintype.card_piFinset,prod_const,
    card_univ,Fintype.card_fin]
  rw [show 14*t=2*t+(2*(2*t)+2*(4*t)) by omega,pow_add,pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (ok.2 0) _)
    (Nat.mul_le_mul (Nat.pow_le_pow_left (ok.2 1) _) (Nat.pow_le_pow_left (ok.2 2) _))

/-- Changing only unused sites preserves the fit of every visible slot word. -/
theorem unchanged_slot {x : W N} {r : Record U} (ok : eligible P w c m x r)
    {i : Fin 3} {d : Fin t → Fin (N/5)} (hd : d ∈ available w c p r i t)
    {j : ℕ} (hj : j < P.lengths.length) (vis : i ≠ c j) :
    Fits (move (threePools N i) d x) (recordWord w c r j) := by
  refine transfer (slot_spec ok.1 j hj).1 ?_
  intro k hk
  refine step_avoids _ _ _ _ ?_
  intro a e
  exact (mem_filter.mp (Fintype.mem_piFinset.mp hd a)).2 j (P.length ▸ hj) vis (e.symm ▸ hk)

end Branching.Program.SuperlinearTime
end

noncomputable section
namespace Branching.Program.SuperlinearTime
open Finset Real TraceBias ThreeReturns ThreeReturns.Walk Family.Canonical
open Witness Witness.Graph ClockEntropy
open scoped Classical
variable {N p t n D T : ℕ} {Q : Type} {G : Graph (Fin N) Q}
  {A B L : Finset (Bits (Fin N))} {b : Bool} {S : ℝ}

open ThreeReturns.Mixture
variable {U : Type} {c : ℕ → Fin 3} {w : U → ℕ → Word (Fin N)}
variable {m : ℕ} {P : Partition G L T p}
variable [Fintype U] (R : Trial B (Record U)) (mp : 0 < m)
  (valid : ∀ x ∈ B, ∀ r, 0 < R.q x r → eligible P w c m x r)

/-- Draw a witness first. Every step is uniform among untested sites for this record. -/
def followRecord (t : ℕ) (R : Trial B (Record U)) (mp : 0 < m)
    (valid : ∀ x ∈ B, ∀ r, 0 < R.q x r → eligible P w c m x r) :=
  R.follow (sequences w c p t) (pow_pos mp (14*t))
    (fun x hx r pos ↦ sequences_card (valid x hx r pos))

/-- Drawing from unused sites after a valid record satisfies the observation rules. -/
theorem lawful_record : G.lawful P.lengths P.endpoints w c (followRecord t R mp valid)
    observations := by
  rintro x hx ⟨r,a,b,d⟩ hit
  obtain ⟨pos,inside⟩ := R.follow_used (sequences w c p t) (pow_pos mp (14*t))
    (fun y hy s p ↦ sequences_card (valid y hy s p)) hx hit
  have ok := valid x hx r pos
  refine ⟨ok.1,?_⟩
  simp only [sequences,mem_product] at inside
  intro i j hj vis
  fin_cases i
  · exact unchanged_slot ok inside.1 hj vis
  · exact unchanged_slot ok inside.2.1 hj vis
  · exact unchanged_slot ok inside.2.2 hj vis

/-- The sampling cost is reduced by the entropy of choosing the record. -/
theorem cost_record (ne : B.Nonempty) (hn : 5 ≤ N) :
    information (followRecord t R mp valid) observations ≤
    14 * (t:ℝ) * log (((N/5:ℕ):ℝ)/m) - R.choiceEntropy +
      (followRecord t R mp valid).sideEntropy (views observations) := by
  have hi := R.follow_entropy (sequences w c p t) (pow_pos mp (14*t))
    (fun y hy s p ↦ sequences_card (valid y hy s p)) ne
  have np : 0 < N/5 := by omega
  rw [Nat.cast_pow,log_pow] at hi
  rw [information,log_div (by positivity) (by positivity)]
  simp only [Directions,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    Nat.cast_mul,Nat.cast_pow]
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_pow,
    log_pow,log_pow]
  push_cast at hi ⊢
  unfold followRecord
  linarith only [hi]

end Branching.Program.SuperlinearTime
end

noncomputable section
namespace Branching.Program.SuperlinearTime
open Finset Real TraceBias ThreeReturns ThreeReturns.Walk Family.Canonical
open Witness Witness.Graph ClockEntropy
open scoped Classical
variable {N p t n D T : ℕ} {Q : Type} {G : Graph (Fin N) Q}
  {A B L : Finset (Bits (Fin N))} {b : Bool} {S : ℝ}

open ThreeReturns.Mixture
variable {U : Type} {c : ℕ → Fin 3} {w : U → ℕ → Word (Fin N)}
variable {m : ℕ} {P : Partition G L T p}
variable [Fintype U] (R : Trial B (Record U)) (mp : 0 < m)
  (valid : ∀ x ∈ B, ∀ r, 0 < R.q x r → eligible P w c m x r)

/-- The cost of the visible pairs remains large after crediting all record entropy. -/
theorem excess_cost {j : ℝ} (hn : 5 ≤ N) (hd : D ≤ N) (ht : 0 < t)
    (hj : 8 ≤ j) (js : (t:ℝ) * exp j ≤ 2*D) (ne : B.Nonempty)
    (cap : deficit N B.card ≤ t)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D)) :
    t * (j-201-14*log (((N/5:ℕ):ℝ)/m)) + R.choiceEntropy ≤
      (followRecord t R mp valid).sideEntropy (views observations) := by
  have low := information_rate _ hn hd ht hj js ne P.budget err (lawful_record R mp valid)
  have high := cost_record (t:=t) R mp valid ne hn
  have d := mul_le_mul_of_nonneg_right cap (show (0:ℝ) ≤ log 2 by linarith [half_log_two])
  have l := mul_le_mul_of_nonneg_left
    (show log 2 ≤ 1 by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
    (Nat.cast_nonneg (α:=ℝ) t)
  linarith only [d,l,low,high]

omit [Fintype U] in
/-- The three copies of the selected walk give an eligible record at each chosen start. -/
theorem eligible_diagonal {x : W N} (hx : x ∈ P.domain)
    (low : ∀ i, m ≤ (freeSteps P.tested p c (threePools N i) i x).card) :
    eligible P P.word c m x (x,x,x) := by
  have same : recordWord P.word c (x,x,x) = P.word x := by
    funext j
    unfold recordWord
    generalize c j = i
    fin_cases i <;> rfl
  unfold eligible
  rw [same]
  refine ⟨P.valid x hx,?_⟩
  intro i
  unfold unused
  rw [same]
  simpa only [freeSteps,Partition.tested,List.mem_toFinset] using low i

end Branching.Program.SuperlinearTime
end

noncomputable section
namespace Branching.Program.SuperlinearTime
open Finset Real TraceBias ThreeReturns ThreeReturns.Walk Family.Canonical
open Witness Witness.Graph ClockEntropy
open scoped Classical
variable {N p t n D T : ℕ} {Q : Type} {G : Graph (Fin N) Q}
  {A B L : Finset (Bits (Fin N))} {b : Bool} {S : ℝ}

open ThreeReturns.Mixture
variable {U : Type} [Fintype U] {c : ℕ → Fin 3} {w : U → ℕ → Word (Fin N)}

variable {d : ℕ}
/-- A single coloring supports the deterministic words and all randomized
choices of compatible records, including different words between the same vertices. -/
def recordBound (P : Partition G L T p) (m t : ℕ) (j : ℝ) : Prop :=
  ∃ (c : ℕ → Fin 3) (B : Finset (W N)), B ⊆ P.domain ∧ B.Nonempty ∧
    P.domain.card ≤ 4*B.card ∧ (∀ x ∈ B, eligible P P.word c m x (x,x,x)) ∧
    ∀ (U : Type) [Fintype U] (w : U → ℕ → Word (Fin N)) (R : Trial B (Record U)) (mp : 0 < m)
      (valid : ∀ x ∈ B, ∀ r, 0 < R.q x r → eligible P w c m x r),
      t * (j-201-14*log (((N/5:ℕ):ℝ)/m)) + R.choiceEntropy ≤
        (followRecord t R mp valid).sideEntropy (views observations)

/-- Select the coloring and starts before choosing any law or observer. -/
theorem record_selection [Fintype Q] {j : ℝ} (hn : 5 ≤ N) (hd : D ≤ N)
    (ne : L.Nonempty) (ok : ∀ x ∈ L, quartic N x = b ∧ G.Short T x)
    (space : (Fintype.card Q:ℝ) ≤ (2:ℝ)^S)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D))
    (dp : 0 < d) (time : 128 * (T:ℝ) ≤ d * ((N/5:ℕ):ℝ))
    (big : exp (16*d) ≤ (p:ℝ)) (hj : 8 ≤ j) (room : p * exp j ≤ budgetRatio N D S L.card)
    (P : Partition G L T p) (size : L.card ≤ Fintype.card Q ^ p * P.domain.card) :
    ∃ m : ℕ, 0 < m ∧ log (((N/5:ℕ):ℝ)/m) ≤ 5*d ∧
     let t := ⌈p * (S + deficit N L.card + 2)⌉₊
     ∃ (c : ℕ → Fin 3) (B : Finset (W N)), B ⊆ P.domain ∧ B.Nonempty ∧
       P.domain.card ≤ 4*B.card ∧ (∀ x ∈ B, eligible P P.word c m x (x,x,x)) ∧
       0 < t ∧ (t:ℝ)*exp j ≤ 2*D ∧ deficit N B.card ≤ t := by
  obtain ⟨m,mp,small,c,B,sub,nb,bigB,_,sizeB,_⟩ :=
    word_posterior hn hd ne ok space err dp time big (by linarith) room P size
  have pp : 0 < p := by exact_mod_cast ((exp_pos _).trans_le big)
  have cost := record_cost P ne pp size space
  have cap := (quarter_loss P.nonempty nb bigB).trans (cost.trans (Nat.le_ceil _))
  have sp := nonnegativeSpace G space
  have hd' := deficit_nonneg L ne
  have hi := (le_div_iff₀ (show 0 < S + deficit N L.card + 2 by linarith)).mp room
  have aa : 1 ≤ (p:ℝ) * (S + deficit N L.card + 2) := by
    linarith only [cost,deficit_nonneg P.domain P.nonempty]
  obtain ⟨ht,_,js⟩ := steps_at (j:=j) hd aa (by linarith) (by linarith only [hi])
  exact ⟨m,mp,small,c,B,sub,nb,bigB,fun x hx ↦
    eligible_diagonal (sub hx) (fun i ↦ sizeB i x hx),ht,js,cap⟩

/-- On the supplied class one coloring and one set of starts work for all record laws. -/
theorem record_entropy [Fintype Q] {j : ℝ} (hn : 5 ≤ N) (hd : D ≤ N)
    (ne : L.Nonempty) (ok : ∀ x ∈ L, quartic N x = b ∧ G.Short T x)
    (space : (Fintype.card Q:ℝ) ≤ (2:ℝ)^S)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D))
    (dp : 0 < d) (time : 128 * (T:ℝ) ≤ d * ((N/5:ℕ):ℝ))
    (big : exp (16*d) ≤ (p:ℝ)) (hj : 8 ≤ j) (room : p * exp j ≤ budgetRatio N D S L.card)
    (P : Partition G L T p) (size : L.card ≤ Fintype.card Q ^ p * P.domain.card) :
    ∃ m : ℕ, 0 < m ∧ log (((N/5:ℕ):ℝ)/m) ≤ 5*d ∧
       recordBound P m ⌈p * (S + deficit N L.card + 2)⌉₊ j := by
  obtain ⟨m,mp,small,c,B,sub,nb,bigB,okB,ht,js,cap⟩ :=
    record_selection hn hd ne ok space err dp time big hj room P size
  refine ⟨m,mp,small,c,B,sub,nb,bigB,okB,?_⟩
  intro U _ w R pos valid
  exact excess_cost R pos valid hn hd ht hj js nb cap err

/-- The graph assumptions yield the class and the simultaneous random record bound. -/
theorem graph_records [Fintype Q] {j : ℝ} (hn : 5 ≤ N) (hd : D ≤ N)
    (ne : L.Nonempty) (ok : ∀ x ∈ L, quartic N x = b ∧ G.Short T x)
    (space : (Fintype.card Q:ℝ) ≤ (2:ℝ)^S)
    (err : ((events fun x ↦ G.Short T x ∧ quartic N x ≠ b).card : ℝ) ≤ (2:ℝ)^((N:ℝ)-D))
    (dp : 0 < d) (time : 128 * (T:ℝ) ≤ d * ((N/5:ℕ):ℝ))
    (big : exp (16*d) ≤ (p:ℝ)) (hj : 8 ≤ j) (room : p * exp j ≤ budgetRatio N D S L.card) :
    ∃ P : Partition G L T p, L.card ≤ Fintype.card Q ^ p * P.domain.card ∧
    ∃ m : ℕ, 0 < m ∧ log (((N/5:ℕ):ℝ)/m) ≤ 5*d ∧
       recordBound P m ⌈p * (S + deficit N L.card + 2)⌉₊ j := by
  have pp : 0 < p := by exact_mod_cast ((exp_pos _).trans_le big)
  obtain ⟨P,size⟩ := partition_size ne (fun x hx ↦ (ok x hx).2) pp
  exact ⟨P,size,record_entropy hn hd ne ok space err dp time big hj room P size⟩

end Branching.Program.SuperlinearTime
end
