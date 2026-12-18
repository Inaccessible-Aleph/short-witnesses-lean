import CertificatePower
import WitnessGraph

/-!
# Random subcubes and ordered certificates

A certificate is a partial Boolean assignment. A box can leave a bit
free, or force one of the two values. Its probability of forcing a word
and meeting a class is a Kraft weight. The measures here are rational.
-/
namespace Branching.Program.Certificate

open TraceBias TraceBias.Cube Color
open Branching.Program.Dyadic
open scoped Classical

variable {K : Type} {n : Nat}

abbrev Mask (K : Type) := K → Option Bool

def blank : Mask K := fun _ ↦ none

noncomputable def put {X : Type} (i : K) (e : X) (x : K → X) : K → X :=
  fun j ↦ if j = i then e else x j

/-- Product subprobability masses are f^(n+1), and allowance
probabilities are f^n. The latter must sum to at least one. -/
structure Profile (K : Type) (n : Nat) where
  f : K → Bool → Rat
  pos : ∀ i b, 0 ≤ f i b
  le : ∀ i b, f i b ≤ 1
  upper : ∀ i, (f i false)^(n+1) + (f i true)^(n+1) ≤ 1
  lower : ∀ i, 1 ≤ (f i false)^n + (f i true)^n

namespace Profile

variable (A : Profile K n)

def p (i : K) (b : Bool) := (A.f i b)^(n+1)
def allow (i : K) (b : Bool) := (A.f i b)^n
def pin (i : K) (b : Bool) := 1 - A.allow i (!b)
def keep (i : K) := A.allow i false + A.allow i true - 1

theorem probability (i : K) (b : Bool) : 0 ≤ A.p i b := Rat.pow_nonneg (A.pos i b)
theorem pinned (i : K) (b : Bool) : 0 ≤ A.pin i b :=
  restrict_right (A.pos i (!b)) (A.le i (!b)) _
theorem kept (i : K) : 0 ≤ A.keep i := by
  have := A.lower i
  unfold keep allow
  grind
theorem total (i : K) : A.pin i false + A.pin i true + A.keep i = 1 := by
  simp only [pin,keep,Bool.not_true,Bool.not_false]
  grind

/-- Unconditioned, the coordinate is either pinned or free. Conditioning
on a certificate sets its literal at that coordinate with probability one. -/
def localLaw (i : K) : Option Bool → Mass (Option Bool)
  | some b =>
    { eval := fun f ↦ f (some b)
      add := by intros; rfl
      scale := by intros; rfl
      mono := fun _ _ h ↦ h _ }
  | none =>
    { eval := fun f ↦ A.pin i false * f (some false) +
        A.pin i true * f (some true) + A.keep i * f none
      add := by intros; grind
      scale := by intros; grind
      mono := fun _ _ h ↦ sum_mono (sum_mono
        (Rat.mul_le_mul_of_nonneg_left (h _) (A.pinned i false))
        (Rat.mul_le_mul_of_nonneg_left (h _) (A.pinned i true)))
        (Rat.mul_le_mul_of_nonneg_left (h _) (A.kept i)) }

theorem local_one (i : K) (d : Option Bool) : A.localLaw i d (fun _ ↦ 1) = 1 := by
  cases d
  · simpa [localLaw] using A.total i
  · rfl

noncomputable def boxes (c : Mask K) : List K → Mass (Mask K)
  | [] => push Cube.coin (fun _ ↦ blank)
  | i::xs => push ((A.localLaw i (c i)).pair (boxes c xs))
      (fun v ↦ put i v.1 v.2)

theorem boxes_cons (c : Mask K) (i : K) (xs : List K) (f : Mask K → Rat) :
    A.boxes c (i :: xs) f = A.localLaw i (c i) (fun d ↦
      A.boxes c xs (fun z ↦ f (put i d z))) := rfl

theorem boxes_const (c : Mask K) (xs : List K) (r : Rat) :
    A.boxes c xs (fun _ ↦ r) = r := by
  induction xs with
  | nil => exact Cube.coin_avg.const _
  | cons i xs ih =>
    rw [boxes_cons]
    simp only [ih]
    have z := (A.localLaw i (c i)).right (fun _ ↦ 1) r
    simpa only [Rat.one_mul,local_one] using z

/-- For a given value of all bits outside xs, impose the certificate
on xs and use the product subprobability measure on the other bits. -/
noncomputable def volume (c : Mask K) (Y : Bits K → Prop) : List K → Bits K → Rat
  | [], x => Witness.Graph.ind (Y x)
  | i::xs, x =>
    match c i with
    | some b => volume c Y xs (put i b x)
    | none => A.p i false * volume c Y xs (put i false x) +
              A.p i true * volume c Y xs (put i true x)

theorem volume_nn (c : Mask K) (Y : Bits K → Prop) (xs : List K) (x : Bits K) :
    0 ≤ A.volume c Y xs x := by
  induction xs generalizing x with
  | nil => exact Witness.Graph.ind_pos _
  | cons i xs ih =>
    rw [volume]
    split
    · exact ih _
    · have b := Rat.mul_nonneg (A.probability i false) (ih (put i false x))
      have r := Rat.mul_nonneg (A.probability i true) (ih (put i true x))
      grind

end Profile

def Inside (xs : List K) (x : Bits K) (b : Mask K) : Prop :=
  ∀ i ∈ xs, ∀ e, b i = some e → x i = e

def Outside (xs : List K) (x y : Bits K) : Prop :=
  ∀ i, i ∉ xs → x i = y i

def Meets (xs : List K) (x : Bits K) (Y : Bits K → Prop) (b : Mask K) : Prop :=
  ∃ y, Y y ∧ Outside xs y x ∧ Inside xs y b

def Extends (xs : List K) (c b : Mask K) : Prop :=
  ∀ i ∈ xs, ∀ e, c i = some e → b i = some e

variable {xs : List K} {i : K} {x y : Bits K} {c b : Mask K}
  {Y : Bits K → Prop} {d : Option Bool} {e : Bool}

theorem keep_point (ni : i ∉ xs) (e₀ : ∀ k, d = some k → e = k)
    (h : Meets xs (put i e x) Y b) : Meets (i::xs) x Y (put i d b) := by
  obtain ⟨z,r,s,t⟩ := h
  refine ⟨z,r,?_,?_⟩
  · intro j hj
    simp only [List.mem_cons,not_or] at hj
    simpa [put,hj.1] using s j hj.2
  · intro j hj k hk
    rcases List.mem_cons.mp hj with rfl | m
    · have g := s j ni
      simp only [put,↓reduceIte] at g hk
      exact g.trans (e₀ k hk)
    · have ne : j ≠ i := fun u ↦ ni (u ▸ m)
      exact t j m k (by simpa [put,ne] using hk)

theorem extend_step (ni : i ∉ xs) :
    Extends (i::xs) c (put i d b) ↔
      (∀ e, c i = some e → d = some e) ∧ Extends xs c b := by
  have ne : ∀ j ∈ xs, j ≠ i := fun j h e ↦ ni (e ▸ h)
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro e k
      simpa [put] using h i (by simp) e k
    · intro j hj e k
      simpa [put,ne j hj] using h j (by simp [hj]) e k
  · rintro ⟨a,z⟩ j h e k
    rcases List.mem_cons.mp h with rfl | m
    · simpa [put] using a e k
    · simpa [put,ne j m] using z j m e k

open Witness.Graph

theorem ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  by_cases a : p
  · rw [ind_on a,ind_on (h a)]
    exact Rat.le_refl
  · rw [ind_off a]
    exact ind_pos _

namespace Profile

variable (A : Profile K n)

noncomputable def hit (c : Mask K) (Y : Bits K → Prop) (xs : List K) (x : Bits K) : Rat :=
  A.boxes c xs fun b ↦ ind (Meets xs x Y b)

theorem hit_nn (c : Mask K) (Y : Bits K → Prop) (xs : List K) (x : Bits K) :
    0 ≤ A.hit c Y xs x := (A.boxes _ _).nonneg fun _ ↦ ind_pos _

theorem restrict_hit (c : Mask K) (Y : Bits K → Prop)
    (ni : i ∉ xs) (x : Bits K) (e : Bool) (d : Option Bool)
    (h : ∀ k, d = some k → e = k) :
    A.hit c Y xs (put i e x) ≤
      A.boxes c xs (fun b ↦ ind (Meets (i::xs) x Y (put i d b))) :=
  (A.boxes c xs).mono _ _ fun _ ↦ ind_mono (keep_point ni h)

theorem hit_free (ni : i ∉ xs) (ci : c i = none) (x : Bits K)
    (Y : Bits K → Prop) (e : Bool) :
    A.allow i e * A.hit c Y xs (put i e x) +
      (1-A.allow i e) * A.hit c Y xs (put i (!e) x) ≤
      A.hit c Y (i::xs) x := by
  have a := Rat.mul_le_mul_of_nonneg_left
    (A.restrict_hit c Y ni x false (some false) (by simp)) (A.pinned i false)
  have b := Rat.mul_le_mul_of_nonneg_left
    (A.restrict_hit c Y ni x true (some true) (by simp)) (A.pinned i true)
  have g := Rat.mul_le_mul_of_nonneg_left
    (A.restrict_hit c Y ni x e none (by simp)) (A.kept i)
  have h := sum_mono (sum_mono a b) g
  unfold hit
  rw [boxes_cons,ci,localLaw]
  apply Rat.le_trans _ h
  cases e <;> simp only [pin,keep,Bool.not_true,Bool.not_false,hit] <;> grind

theorem hit_pin (ni : i ∉ xs) (ci : c i = some e) (x : Bits K)
    (Y : Bits K → Prop) : A.hit c Y xs (put i e x) ≤ A.hit c Y (i::xs) x := by
  unfold hit
  rw [boxes_cons,ci,localLaw]
  exact A.restrict_hit c Y ni x e (some e) (by simp)

theorem combine (hn : 0 < n) (ni : i ∉ xs) (ci : c i = none)
    (x : Bits K) (Y : Bits K → Prop)
    (ih : ∀ y, (A.volume c Y xs y)^n ≤ (A.hit c Y xs y)^(n+1)) (e : Bool)
    (larger : A.hit c Y xs (put i (!e) x) ≤ A.hit c Y xs (put i e x)) :
    (A.volume c Y (i::xs) x)^n ≤ (A.hit c Y (i::xs) x)^(n+1) := by
  have sub : (A.f i e)^(n+1) + (A.f i (!e))^(n+1) ≤ 1 := by
    cases e
    · exact A.upper i
    · rw [Rat.add_comm]
      exact A.upper i
  have k := two_branches hn (A.pos i e) (A.le i e) (A.pos i (!e)) sub
    (A.hit_nn _ _ _ _) larger (A.volume_nn _ _ _ _) (A.volume_nn _ _ _ _) (ih _) (ih _)
  have z : A.volume c Y (i::xs) x =
      (A.f i e)^(n+1)*A.volume c Y xs (put i e x) +
      (A.f i (!e))^(n+1)*A.volume c Y xs (put i (!e) x) := by
    rw [volume,ci]
    cases e
    · rfl
    · exact Rat.add_comm _ _
  rw [z]
  refine Rat.le_trans k (pow_mon _ ?_ (A.hit_free ni ci x Y e))
  have a := Rat.mul_nonneg (Rat.pow_nonneg (n:=n) (A.pos i e))
    (A.hit_nn c Y xs (put i e x))
  have b := Rat.mul_nonneg (restrict_right (A.pos i e) (A.le i e) n)
    (A.hit_nn c Y xs (put i (!e) x))
  grind

/-- A subcube conditional on forcing c meets Y with probability at
least the n/(n+1) power of the product mass on the remaining coordinates. -/
theorem hitting (hn : 0 < n) (c : Mask K) (Y : Bits K → Prop)
    (nd : xs.Nodup) (x : Bits K) :
    (A.volume c Y xs x)^n ≤ (A.hit c Y xs x)^(n+1) := by
  induction xs generalizing x with
  | nil =>
    rw [volume]
    by_cases h : Y x
    · rw [ind_on h,opower]
      have z : (1:Rat) ≤ A.hit c Y [] x := by
        rw [← A.boxes_const c [] 1]
        apply (A.boxes c []).mono
        intro b
        rw [ind_on (show Meets [] x Y b from ⟨x,h,by simp [Outside],by simp [Inside]⟩)]
        exact Rat.le_refl
      simpa only [opower] using pow_mon (n+1) (show (0:Rat) ≤ 1 by decide) z
    · rw [ind_off h,zpower hn]
      exact Rat.pow_nonneg (A.hit_nn _ _ _ _)
  | cons i xs ih =>
    obtain ⟨ni,tail⟩ := List.nodup_cons.mp nd
    cases ci : c i with
    | some e =>
      rw [volume,ci]
      exact Rat.le_trans (ih tail _) (pow_mon _ (A.hit_nn _ _ _ _) (A.hit_pin ni ci x Y))
    | none =>
      rcases (Rat.le_total : A.hit c Y xs (put i true x) ≤ A.hit c Y xs (put i false x) ∨
          A.hit c Y xs (put i false x) ≤ A.hit c Y xs (put i true x)) with h | h
      · exact A.combine hn ni ci x Y (ih tail) false h
      · exact A.combine hn ni ci x Y (ih tail) true h

def force (c : Mask K) : List K → Rat
  | [] => 1
  | i :: xs => (match c i with | none => 1 | some e => A.pin i e) * force c xs

theorem force_nn (c : Mask K) (xs : List K) : 0 ≤ A.force c xs := by
  induction xs with
  | nil => rw [force]; decide
  | cons i xs ih =>
    rw [force]
    exact Rat.mul_nonneg (by split; exact Rat.le_of_lt (by decide); exact A.pinned _ _) ih

/-- Conditioning an independent box on forcing a given certificate.
No division is used, so zero-probability events are included. -/
theorem conditioning (c : Mask K) (nd : xs.Nodup) (F : Mask K → Rat) :
    (A.boxes blank xs fun b ↦ ind (Extends xs c b) * F b) =
      A.force c xs * (A.boxes c xs F) := by
  induction xs generalizing F with
  | nil =>
    have k (b : Mask K) : Extends [] c b := by simp [Extends]
    simp only [force,show ∀ b, ind (Extends [] c b) = 1 from fun b ↦ ind_on (k b),
      Rat.one_mul, boxes]
  | cons i xs ih =>
    obtain ⟨ni,rest⟩ := List.nodup_cons.mp nd
    rw [boxes_cons,boxes_cons,force]
    have step (d : Option Bool) :
        (A.boxes blank xs fun z ↦ ind (Extends (i::xs) c (put i d z)) * F (put i d z)) =
        ind (∀ e, c i = some e → d = some e) * (A.force c xs *
          A.boxes c xs (fun z ↦ F (put i d z))) := by
      by_cases h : ∀ e, c i = some e → d = some e
      · rw [ind_on h,Rat.one_mul,← ih rest]
        apply (A.boxes _ _).congr
        intro z
        rw [extend_step ni, and_iff_right h]
      · rw [ind_off h,Rat.zero_mul,← (A.boxes blank xs).zero]
        apply (A.boxes _ _).congr
        intro z
        rw [ind_off (show ¬ Extends (i::xs) c (put i d z) from
          fun p ↦ h ((extend_step ni).mp p).1),Rat.zero_mul]
    simp only [step,blank]
    cases k : c i with
    | none =>
      simp [localLaw,ind,Leaf.bit] <;> grind
    | some b =>
      cases b <;> simp [localLaw,ind,Leaf.bit] <;> grind

noncomputable def weight (xs : List K) (x : Bits K) (c : Mask K)
    (Y : Bits K → Prop) : Rat := A.force c xs * A.hit c Y xs x

theorem weight_nn (xs : List K) (x : Bits K) (c : Mask K) (Y : Bits K → Prop) :
    0 ≤ A.weight xs x c Y :=
  Rat.mul_nonneg (A.force_nn _ _) (A.hit_nn _ _ _ _)

theorem weight_power (hn : 0 < n) (nd : xs.Nodup) (x : Bits K) (c : Mask K)
    (Y : Bits K → Prop) : (A.force c xs)^(n+1) * (A.volume c Y xs x)^n ≤
      (A.weight xs x c Y)^(n+1) := by
  rw [weight,prod_pow]
  exact Rat.mul_le_mul_of_nonneg_left (A.hitting hn c Y nd x)
    (Rat.pow_nonneg (A.force_nn _ _))

end Profile

variable {I : Type}

def Satisfies (c : Mask K) (x : Bits K) : Prop :=
  ∀ i e, c i = some e → x i = e

def Captures (xs : List K) (x : Bits K) (c : Mask K) (Y : Bits K → Prop)
    (b : Mask K) : Prop := Extends xs c b ∧ Meets xs x Y b

/-- A later class cannot satisfy the certificate of an earlier one.
The coordinates outside the retained list are common to both witnesses. -/
theorem exclusive {d : Mask K} {Z : Bits K → Prop}
    (correct : ∀ u, Y u → Satisfies c u)
    (later : ∀ u, Z u → ¬ Satisfies c u)
    (h : Captures xs x c Y b) (k : Captures xs x d Z b) : False := by
  obtain ⟨a,u,hu,out,_⟩ := h
  obtain ⟨_,v,hv,ext,ins⟩ := k
  apply later v hv
  intro j e eq
  by_cases z : j ∈ xs
  · exact ins j z e (a j z e eq)
  · exact (ext j z).trans ((out j z).symm.trans (correct u hu j e eq))

theorem one_event (ls : List I) (E : I → Prop)
    (h : ls.Pairwise (fun i j ↦ E i → E j → False)) :
    Mass.count ls (fun i ↦ ind (E i)) ≤ 1 := by
  induction ls with
  | nil => rw [Mass.count_nil]; decide
  | cons i ls ih =>
    obtain ⟨a,p⟩ := List.pairwise_cons.mp h
    rw [Mass.count_cons]
    by_cases hi : E i
    · rw [ind_on hi]
      have g := Sample.count_agree ls (fun j ↦ ind (E j)) (fun _ ↦ 0)
        (fun j hj ↦ ind_off (a j hj hi))
      rw [g,Mass.zero,Rat.add_zero]
      exact Rat.le_refl
    · rw [ind_off hi,Rat.zero_add]
      exact ih p

theorem prod_ind (P Q : Prop) : ind P * ind Q = ind (P ∧ Q) := by
  by_cases h : P
  · rw [ind_on h,Rat.one_mul,and_iff_right h]
  · rw [ind_off h,Rat.zero_mul,ind_off (fun k ↦ h k.1)]

namespace Profile

variable (A : Profile K n)

theorem weight_event (nd : xs.Nodup) (x : Bits K) (c : Mask K) (Y : Bits K → Prop) :
    A.weight xs x c Y =
      (A.boxes blank xs fun b ↦ ind (Captures xs x c Y b)) := by
  rw [weight,hit,← A.conditioning c nd]
  exact (A.boxes _ _).congr (fun _ ↦ prod_ind _ _)

/-- Ordered certificates give weights of total mass at most one.
Empty classes cost zero automatically. -/
theorem kraft (nd : xs.Nodup) (x : Bits K) (ls : List I)
    (c : I → Mask K) (Y : I → Bits K → Prop)
    (ok : ∀ i u, Y i u → Satisfies (c i) u)
    (ord : ls.Pairwise (fun i j ↦ ∀ u, Y j u → ¬ Satisfies (c i) u)) :
    Mass.count ls (fun i ↦ A.weight xs x (c i) (Y i)) ≤ 1 := by
  simp only [A.weight_event nd]
  rw [← Mass.commute_count,← A.boxes_const blank xs 1]
  apply (A.boxes _ _).mono
  intro b
  apply one_event
  exact ord.imp (fun {i j} h ↦ exclusive (ok i) h)

end Profile
end Branching.Program.Certificate
