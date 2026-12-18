import FamilyBounds

/-! Expansion into the parity of a list of ordered monomials.
There are four bit inputs per term, with two slots allowed to coincide. -/
namespace Branching.Program.Family.Formula

open TraceBias TraceBias.Block Rename Finite Lean.Grind
open scoped Classical
variable {I J K : Type} {m N : Nat}

abbrev Slot (I : Type) := I × I × I × I
abbrev Term (I : Type) := Bool × Slot I

def gate (x : Bits I) (g : Term I) :=
  g.1 && x g.2.1 && x g.2.2.1 && x g.2.2.2.1 && x g.2.2.2.2

def parity : List I → (I → Bool) → Bool
  | [], _ => false
  | i::s, p => p i ^^ parity s p

def eval (l : List (Term I)) (x : Bits I) := parity l (gate x)

theorem parity_append (l u : List I) (p : I → Bool) :
    parity (l ++ u) p = (parity l p ^^ parity u p) := by
  induction l with
  | nil => simp [parity]
  | cons i s ih => simp [parity,ih]

theorem parity_map (l : List I) (f : I → J) (p : J → Bool) :
    parity (l.map f) p = parity l (fun i ↦ p (f i)) := by
  induction l with
  | nil => rfl
  | cons i s ih => simp [parity,ih]

theorem parity_cross (l : List I) (u : List J) (p : I × J → Bool) :
    parity (cross l u) p = parity l (fun i ↦ parity u (fun j ↦ p (i,j))) := by
  induction l with
  | nil => rfl
  | cons i s ih => rw [cross,parity_append,parity_map,ih,parity]

theorem parity_congr (l : List I) (p q : I → Bool) (h : ∀ i, p i = q i) :
    parity l p = parity l q := by rw [funext h]

variable [Field K] [IsCharP K 2]

theorem trace_sum (period : ∀ a : K, a^(2^m) = a) (s : List I) (v : I → K) :
    tr m (s.map v).sum = parity s (fun i ↦ tr m (v i)) := by
  induction s with
  | nil => exact tr_zero period
  | cons i s ih => rw [List.map_cons,List.sum_cons,tr_add period,ih,parity]

theorem trace_product (period : ∀ a : K, a^(2^m) = a) (s : List I) (v : I → K) (c : K) :
    tr m ((s.map v).sum*c) = parity s (fun i ↦ tr m (v i*c)) := by
  induction s with
  | nil => simpa [parity,Semiring.zero_mul] using (tr_zero period)
  | cons i s ih =>
    rw [List.map_cons,List.sum_cons,Semiring.right_distrib,tr_add period,ih,parity]

theorem square_sum (s : List I) (v : I → K) :
    (s.map v).sum^2 = (s.map (fun i ↦ (v i)^2)).sum := by
  induction s with
  | nil => rw [List.map_nil,List.sum_nil,List.map_nil,List.sum_nil]; grind
  | cons i s ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,←ih]
    grind

omit [IsCharP K 2] in
def weight (f : I → K) (i j : I) : K := 1/(f i + f j)

omit [IsCharP K 2] in
def part (f : I → K) (x : Bits I) (i j : I) : K :=
  if x j then weight f i j else 0

omit [IsCharP K 2] in
noncomputable def coeff (m : Nat) (f : I → K) (t : Slot I) : Bool :=
  tr m (weight f t.1 t.2.1 * (weight f t.1 t.2.2.1)^2 * weight f t.1 t.2.2.2)

omit [IsCharP K 2] in
noncomputable def terms (m : Nat) (f : I → K) (u y z : List I) : List (Term I) :=
  (cross y (cross z (cross u u))).map (fun t ↦ (coeff m f t,t))

omit [IsCharP K 2] in
theorem terms_count (m : Nat) (f : I → K) (u y z : List I) :
    (terms m f u y z).length = y.length * (z.length * (u.length*u.length)) := by
  simp only [terms,List.length_map,cross_length]

theorem bit_term (period : ∀ a : K, a^(2^m) = a) (f : I → K) (x : Bits I)
    (i j a b : I) :
    tr m (part f x i b * (part f x i a ^ 2 * (part f x i j * (if x i then 1 else 0)))) =
       gate x (coeff m f (i,j,a,b),i,j,a,b) := by
  have eq (u v w : K) : w * (v^2 * (u*1)) = u*v^2*w := by grind
  have zz : (0:K)^2 = 0 := by grind
  unfold part gate coeff
  cases x i <;> cases x j <;> cases x a <;> cases x b <;>
    simp [Semiring.mul_zero,Semiring.zero_mul,zz,tr_zero period,eq]

theorem full_row (period : ∀ a : K, a^(2^m) = a) (f : I → K) (x : Bits I)
    (i : I) (u z : List I) :
    tr m ((if x i then (z.map (part f x i)).sum else 0) * (u.map (part f x i)).sum^3) =
    parity z fun j ↦ parity u fun a ↦ parity u fun b ↦
        gate x (coeff m f (i,j,a,b),i,j,a,b) := by
  have p (r t : K) : (if x i then r else 0)*t^3 = r*((if x i then 1 else 0)*t*t^2) := by
    cases x i <;> simp <;> grind
  rw [p,trace_product period]
  apply parity_congr
  intro j
  have e (r t v : K) : r*(v*t*t^2) = t^2*(t*(r*v)) := by grind
  rw [e,square_sum,trace_product period]
  apply parity_congr
  intro a
  rw [show ∀ r t v : K, r*(t*v) = t*(r*v) by intros; grind,trace_product period]
  exact parity_congr _ _ _ (fun b ↦ bit_term period f x i j a b)

omit [IsCharP K 2] in
theorem part_sum {f : I → K} (inj : Function.Injective f) (x : Bits I) (i : I) (s : List I) :
    poles (s.map f) (extend f x) (f i) = (s.map (part f x i)).sum := by
  have h (j : I) : extend f x (f j) = x j := extend_on (f:=f) (fun h ↦ inj h) x j
  simp [poles,linear,List.map_map,Function.comp_def,h]
  rfl

theorem expansion (period : ∀ a : K, a^(2^m) = a) {f : I → K} (inj : Function.Injective f)
    (P : Parts K) (u y z : List I) (ru : P.u = u.map f) (ry : P.y = y.map f)
    (rz : P.z = z.map f) (x : Bits I) :
    P.output m (extend f x) = eval (terms m f u y z) x := by
  unfold Parts.output eval terms
  rw [ru,ry,rz,List.map_map,trace_sum period,parity_map,parity_cross]
  apply parity_congr
  intro i
  simp only [Function.comp_apply,part_sum inj,extend_on (f:=f) (fun h ↦ inj h),
    parity_cross]
  exact full_row period f x i u z

end Branching.Program.Family.Formula

namespace Branching.Program.Family.Formula

open Lean.Grind TraceBias

variable {K : Type} {N : Nat}

def rows (N : Nat) := (List.finRange N).take (N-2*(N/5))
def rest (N : Nat) := (List.finRange N).drop (N-2*(N/5))
def left (N : Nat) := (rest N).take (N/5)
def right (N : Nat) := (rest N).drop (N/5)

variable [Field K] (C : Chart N K)

noncomputable def gates := terms (degree N) C.point (rows N) (left N) (right N)

theorem gate_count :
    (gates C).length = (N/5)*((N/5)*((N-2*(N/5))*(N-2*(N/5)))) := by
  have a : (rows N).length = N-2*(N/5) := by
    rw [rows,List.length_take,List.length_finRange]
    omega
  have b : (left N).length = N/5 := by
    rw [left,List.length_take,rest,List.length_drop,List.length_finRange]
    omega
  have c : (right N).length = N/5 := by
    rw [right,rest,List.length_drop,List.length_drop,List.length_finRange]
    omega
  rw [gates,terms_count,a,b,c]

theorem gate_bound : (gates C).length ≤ N^4 := by
  have a := Nat.div_le_self N 5
  have b := Nat.sub_le N (2*(N/5))
  have t := Nat.mul_le_mul a (Nat.mul_le_mul a (Nat.mul_le_mul b b))
  rw [gate_count]
  exact Nat.le_trans t (by grind)

theorem bit_formula [IsCharP K 2] (period : ∀ x : K, x^(2^degree N) = x)
    (x : Bits (Fin N)) : C.bit x = eval (gates C) x := by
  apply expansion period C.inj
  · rw [rows,List.map_take]
    rfl
  · rw [left,rest,List.map_take,List.map_drop]
    rfl
  · rw [right,rest,List.map_drop,List.map_drop]
    rfl

end Branching.Program.Family.Formula
