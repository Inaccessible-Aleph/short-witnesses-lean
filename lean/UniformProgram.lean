import UniformRows
import UniformWork

/-! One fixed expression suffices for all input lengths. -/
namespace Branching.Program.Family.Uniform

open Code

def fifthTest (N i : Nat) := decide (N-5*i < 5)

theorem fifth_spec (N : Nat) : least (fifthTest N) N = N/5 := by
  by_cases h : N = 0
  · subst N
    rfl
  · have hit : fifthTest N (N/5) = true := by unfold fifthTest; simp; omega
    have le := least_min _ N _ (by omega) hit
    have hi := least_spec (fifthTest N) N (by omega)
    unfold fifthTest at hi
    have := of_decide_eq_true hi
    change N - 5 * least (fifthTest N) N < 5 at this
    omega

def five (G : Source) : Real G (fun _ ↦ 5) := by
  refine number G 5 (fun a ↦ ?_)
  have t : 3 ≤ width (G.n a) := by have := size_pos (G.n a); unfold width; omega
  exact Nat.le_trans (show 5 ≤ 2^3 by decide) (Nat.pow_le_pow_right (by decide) t)

def fifth (G : Source) : Real G (fun a ↦ G.n a / 5) := by
  let p := fun a ↦ fifthTest (G.n a)
  refine (search (G:=G) p (length G) ?_).congr (fun _ ↦ fifth_spec _)
  let i := counter (length G) (fun a ↦ least (p a))
  let len := length (during G G.n (fun a ↦ least (p a)))
  let diff := ((((len.minus i).minus i).minus i).minus i).minus i
  refine (diff.less (five _)).congr ?_
  intro s
  unfold p fifthTest
  have eq : G.n s.arg-s.i-s.i-s.i-s.i-s.i = G.n s.arg-5*s.i := by omega
  change digit (decide (G.n s.arg-s.i-s.i-s.i-s.i-s.i < 5)) = _
  rw [eq]

def firstLength (G : Source) : Real G (fun a ↦ rowCount (G.n a)) :=
  (((length G).minus (fifth G)).minus (fifth G)).congr
    (fun a ↦ by unfold rowCount; omega)

def lastStart (G : Source) : Real G (fun a ↦ rightStart (G.n a)) :=
  (length G).minus (fifth G)

variable {G : Source} {f : G.A → Nat}

def rowCode (p : Mod G) (i : Real G f) (hi : Small G f) :
    Real G (fun a ↦ row (G.x a) (f a)) := by
  let u := rowSumCode p i hi (zero G) (firstLength G) (by intro; unfold rowCount; omega)
  let z := rowSumCode p i hi (lastStart G) (fifth G) (by intro; unfold rightStart; omega)
  let c := cubeCode p u (fun _ ↦ rowSum_small _ _ _ _)
  exact i.input.choose (Real.multiply p z c (fun _ ↦ rowSum_small _ _ _ _)
    (fun _ ↦ times_fit _ _ _)) (zero G)

def sumCode (p : Mod G) : Real G (fun a ↦ mainSum (G.x a)) := by
  let l := fun a ↦ G.n a / 5
  let term := fun a ↦ row (G.x a)
  let y := fun a ↦ accum (term a) (rowCount (G.n a))
  have b : ∀ a, rowCount (G.n a)+l a ≤ G.n a := by intro; unfold rowCount l; omega
  let i := index (firstLength G) (fifth G) b y
  let body := rowCode (p.lift l y) i (fun s ↦ in_range (G:=G) b s)
  exact accumulate term (firstLength G) (fifth G) b (fun _ ↦ row_small _) body

def answerCode (p : Mod G) : Real G (fun a ↦ digit (answer (G.x a))) := by
  let s := sumCode p
  let tr := Real.traceCode (p.keep _) s.savedValue (fun _ ↦ mainSum_small _)
  exact s.bind (tr.equal (one _))

def evaluator (G : Source) : Real G (fun a ↦ digit (answer (G.x a))) :=
  (useModulus G).bind (answerCode (useModulus G).savedValue)

def root : Source where
  A := (N : Nat) × (Fin N → Bool)
  n a := a.1
  x a := a.2
  d := 0
  r _ _ := 0

def fixedProgram := (evaluator root).code

theorem fixed_eval {N : Nat} (x : Fin N → Bool) (r : Env) :
    fixedProgram.eval x r = digit (answer x) :=
  (evaluator root).sound (⟨N,x⟩ : (n : Nat) × (Fin n → Bool)) r
    (fun _ h ↦ False.elim (Nat.not_lt_zero _ h))

theorem fixed_steps {N : Nat} (x : Fin N → Bool) (r : Env) :
    fixedProgram.steps x r ≤ (2*(2*(N+1))^4+4)^fixedProgram.depth :=
  polynomial_steps _ _ _

end Branching.Program.Family.Uniform
