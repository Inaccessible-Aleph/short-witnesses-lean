import UniformRanges

/-! The factored expression is evaluated in two nested input loops.
The arithmetic in each row uses the smaller loops from UniformField. -/
namespace Branching.Program.Family.Uniform

open Code

variable {N : Nat}

def summand (x : Fin N → Bool) (i j : Nat) :=
  if bit x j = 0 then 0 else weight (degree N) (chosen N) i j

def rowSum (x : Fin N → Bool) (i : Nat) (start count : Nat) :=
  accum (summand x i) start count

def cube (N v : Nat) := times (chosen N) (times (chosen N) v v) v

def row (x : Fin N → Bool) (i : Nat) :=
  if bit x i = 0 then 0 else
  times (chosen N) (rowSum x i (rightStart N) (N/5)) (cube N (rowSum x i 0 (rowCount N)))

def mainSum (x : Fin N → Bool) := accum (row x) (rowCount N) (N/5)

def answer (x : Fin N → Bool) : Bool :=
  decide (traceSteps (chosen N) (mainSum x) (degree N) = 1)

theorem summand_small (x : Fin N → Bool) (i j : Nat) :
    summand x i j < 2^degree N := by
  unfold summand
  split
  · exact Nat.two_pow_pos _
  · exact inverse_fit _ _

theorem rowSum_small (x : Fin N → Bool) (i b c : Nat) :
    rowSum x i b c < 2^degree N :=
  accum_small (summand_small x i) _ _

theorem row_small (x : Fin N → Bool) (i : Nat) : row x i < 2^degree N := by
  unfold row
  split
  · exact Nat.two_pow_pos _
  · exact times_fit _ _ _

theorem mainSum_small (x : Fin N → Bool) : mainSum x < 2^degree N :=
  accum_small (row_small x) _ _

variable {G : Source} {f g l : G.A → Nat}

def rowSumCode (p : Mod G) (i : Real G f) (hi : Small G f)
    (o : Real G g) (c : Real G l) (b : ∀ a, g a + l a ≤ G.n a) :
    Real G (fun a ↦ rowSum (G.x a) (f a) (g a) (l a)) := by
  let term := fun a ↦ summand (G.x a) (f a)
  let y := fun a ↦ accum (term a) (g a)
  let j := index o c b y
  let poleCode := Real.pole (p.lift l y) (i.lift l y) j
    (fun s ↦ hi s.arg) (fun s ↦ in_range (G:=G) b s)
  exact accumulate term o c b (fun _ ↦ summand_small _ _) (j.input.choose poleCode (zero _))

def cubeCode (p : Mod G) (v : Real G f) (hv : Small G f) :
    Real G (fun a ↦ cube (G.n a) (f a)) :=
  v.bind (Real.multiply (p.keep _) (Real.square (p.keep _) v.savedValue hv)
    v.savedValue (fun _ ↦ times_fit _ _ _) hv)

end Branching.Program.Family.Uniform
