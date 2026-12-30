import Canonical
import UnaryArithmetic

/-! Direct evaluation after the field and chart are chosen. The interpreter
counts each field addition, multiplication and inversion. It also records
the domain obligation of every inversion. -/
namespace Branching.Program.FieldOperations
open Branching.Weighted TraceBias TraceBias.Cube TraceBias.Block Family Rename
open scoped Classical

structure Count (A : Type) where
  val : A
  ops : ℕ
  safe : Prop

variable {A B K : Type}

def done (a : A) : Count A := ⟨a,0,True⟩
def bind (a : Count A) (f : A → Count B) : Count B :=
  let b := f a.val
  ⟨b.val,a.ops+b.ops,a.safe ∧ b.safe⟩

variable [Field K]

def add (x y : K) : Count K := ⟨x+y,1,True⟩
def mul (x y : K) : Count K := ⟨x*y,1,True⟩
def inv (x : K) : Count K := ⟨x⁻¹,1,x ≠ 0⟩

def tally (t : K → Count K) : List K → Count K
  | [] => done 0
  | a::xs => bind (t a) fun b ↦ bind (tally t xs) fun z ↦ add b z

theorem tally_eq (t : K → Count K) (f : K → K) (c : ℕ) (s : List K)
    (h : ∀ i ∈ s, t i = ⟨f i,c,True⟩) :
    tally t s = ⟨(s.map f).sum,s.length*(c+1),True⟩ := by
  induction s with
  | nil => simp [tally,done]
  | cons i s ih =>
    rw [tally,h i (by simp),ih (fun a ha ↦ h a (List.mem_cons_of_mem _ ha))]
    simp [bind,add,Nat.succ_mul]
    omega

def reciprocal (x : Bits K) (i a : K) :=
  bind (add i a) fun z ↦ bind (inv z) fun b ↦ done (if x a then b else 0)

variable [CharP K 2]

theorem sum_ne {i a : K} (h : i ≠ a) : i+a ≠ 0 := by
  have e : (2:K) = 0 := by simpa using CharP.cast_eq_zero K 2
  intro bad
  apply h
  apply add_right_cancel (b:=a)
  rw [bad,← two_mul,e,zero_mul]

theorem poles_eq (x : Bits K) (i : K) (s : List K) (hi : i ∉ s) :
    tally (reciprocal x i) s = ⟨poles s x i,s.length*3,True⟩ := by
  apply tally_eq _ (fun a ↦ if x a then 1/(i+a) else 0) 2
  intro a ha
  have e := sum_ne (show i ≠ a from fun r ↦ hi (r ▸ ha))
  simp [reciprocal,bind,inv,add,done,one_div,e]

def row (P : Parts K) (x : Bits K) (i : K) : Count K :=
  bind (tally (reciprocal x i) P.u) fun u ↦
  bind (tally (reciprocal x i) P.z) fun z ↦
  bind (mul u u) fun v ↦
  bind (mul v u) fun cube ↦
  mul (if x i then z else 0) cube

theorem rows (P : Parts K) (x : Bits K) :
    tally (row P x) P.y =
      ⟨(P.y.map (fun i ↦ (if x i then poles P.z x i else 0)*(poles P.u x i)^3)).sum,
        P.y.length*((P.u.length+P.z.length)*3+4),True⟩ := by
  apply tally_eq _ (fun i ↦ (if x i then poles P.z x i else 0)*(poles P.u x i)^3)
    ((P.u.length+P.z.length)*3+3)
  intro i hi
  rw [row,poles_eq x i _ (P.yu i hi),poles_eq x i _ (P.yz i hi)]
  simp [bind,mul,pow_succ]
  omega

/-- After j steps the second component is the next Frobenius power.
It is shared by the running sum and the next squaring. -/
def frob (z : K) : ℕ → Count (K × K)
  | 0 => done (0,z)
  | m+1 => bind (frob z m) fun t ↦
    bind (add t.1 t.2) fun u ↦ bind (mul t.2 t.2) fun v ↦ done (u,v)

omit [CharP K 2] in
theorem frob_eq (z : K) (m : ℕ) :
    frob z m = ⟨(trace m z,z^(2^m)),2*m,True⟩ := by
  induction m with
  | zero => simp [frob,trace,tot,done]
  | succ m ih =>
    rw [frob,ih,show 2^(m+1) = 2^m*2 from pow_succ _ _,pow_mul,pow_two]
    simp [bind,done,trace,tot,add,mul]
    omega

noncomputable def direct (P : Parts K) (m : ℕ) (x : Bits K) :=
  bind (tally (row P x) P.y) fun z ↦
  bind (frob z m) fun t ↦ done (decide (t.1 = 1))

theorem direct_eq (P : Parts K) (m : ℕ) (x : Bits K) :
    direct P m x =
      ⟨P.output m x,P.y.length*((P.u.length+P.z.length)*3+4)+2*m,True⟩ := by
  rw [direct,rows]
  simp [bind,frob_eq,done,Parts.output,tr]

attribute [local instance] Canonical.irr Canonical.charTwo

noncomputable def evaluate (N : ℕ) (x : Fin N → Bool) : Count Bool :=
  if 5 ≤ N then direct (Canonical.table N).parts (degree N)
    (extend (Canonical.table N).point x) else done false

def operations (N : ℕ) :=
  if 5 ≤ N then N/5*((N-N/5)*3+4)+2*degree N else 0

theorem exact_cost (N : ℕ) (x : Fin N → Bool) :
    evaluate N x = ⟨Canonical.quartic N x,operations N,True⟩ := by
  by_cases h : 5 ≤ N
  · rw [evaluate,ite_eq_left h,direct_eq,Canonical.formula h,Chart.bit,operations,
      ite_eq_left h,Chart.left_count,Chart.right_count,Chart.row_count]
    rw [show N-2*(N/5)+N/5=N-N/5 by omega]
  · simp [evaluate,operations,Canonical.quartic,h,done]

theorem quadratic (N : ℕ) (x : Fin N → Bool) :
    (evaluate N x).val = Canonical.quartic N x ∧ (evaluate N x).safe ∧
      (evaluate N x).ops ≤ 2*N^2 := by
  rw [exact_cost]
  refine ⟨rfl,trivial,?_⟩
  change operations N ≤ _
  unfold operations
  split
  · have f := Nat.log2_le_self (N-1)
    have d : degree N ≤ N := by unfold degree; omega
    have q := Nat.mul_le_mul (show 5*(N/5) ≤ N by omega)
      (show (N-N/5)*3+4 ≤ 4*N by omega)
    nlinarith
  · exact Nat.zero_le _

end Branching.Program.FieldOperations
