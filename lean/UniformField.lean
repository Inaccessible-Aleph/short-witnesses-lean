import UniformModulus

/-! Inversion, iterated squaring and trace at the chosen modulus. -/
namespace Branching.Program.Family.Uniform

open Code

theorem square_fit (N : Nat) {a : Nat} (h : a < 2^degree N) (i : Nat) :
    squares (chosen N) a i < 2^degree N :=
  squares_small (chosen_size N).1 (chosen_size N).2 h i

theorem invSteps_fit (N a i : Nat) :
    inverseSteps (chosen N) a i < 2^degree N :=
  inv_steps_small (chosen_size N).1 (chosen_size N).2 (size_pos N) a i

theorem inverse_fit (N a : Nat) :
    inverse (degree N) (chosen N) a < 2^degree N :=
  inverse_small (chosen_size N).1 (chosen_size N).2 (size_pos N) a

theorem trace_fit (N : Nat) {a : Nat} (h : a < 2^degree N) (i : Nat) :
    traceSteps (chosen N) a i < 2^degree N :=
  trace_small (chosen_size N).1 (chosen_size N).2 h i

variable {G : Source} {f g : G.A → Nat}

def Real.squaresCode (p : Mod G) (x : Real G f) (hf : Small G f) (c : Real G g) :
    Real G (fun a ↦ squares (chosen (G.n a)) (f a) (g a)) := by
  let z := fun a ↦ squares (chosen (G.n a)) (f a)
  let r := register (G:=G) g z (fun a i _ ↦ cap_pow (square_fit _ (hf a) i) (degree_le _))
  refine iterate (G:=G) z c x ?_
  exact Real.square (p.lift g z) r (fun s ↦ square_fit _ (hf s.arg) s.i)

def Real.reciprocal (p : Mod G) (x : Real G f) (hf : Small G f) :
    Real G (fun a ↦ inverse (degree (G.n a)) (chosen (G.n a)) (f a)) := by
  let l := fun a ↦ degree (G.n a)-1
  let c := (fieldDegree G).minus (one G)
  let z := fun a ↦ inverseSteps (chosen (G.n a)) (f a)
  let r := register (G:=G) l z (fun a i _ ↦ cap_pow (invSteps_fit _ _ _) (degree_le _))
  let pp : Mod (during G l z) := p.lift l z
  let t := Real.multiply pp r (x.lift l z) (fun _ ↦ invSteps_fit _ _ _)
    (fun s ↦ hf s.arg)
  let body := Real.square pp t (fun _ ↦ times_fit _ _ _)
  let ans := iterate (G:=G) z c (one G) body
  exact x.choose ans (zero G)

def Real.traceCode (p : Mod G) (x : Real G f) (hf : Small G f) :
    Real G (fun a ↦ traceSteps (chosen (G.n a)) (f a) (degree (G.n a))) := by
  let l := fun a ↦ degree (G.n a)
  let c := fieldDegree G
  let z := fun a ↦ traceSteps (chosen (G.n a)) (f a)
  let r := register (G:=G) l z (fun a i _ ↦ cap_pow (trace_fit _ (hf a) i) (degree_le _))
  let s := Real.squaresCode (p.lift l z) (x.lift l z) (fun w ↦ hf w.arg) (counter c z)
  refine iterate (G:=G) z c (zero G) ?_
  exact r.exclusive s (fun w ↦ cap_pow
    (Nat.xor_lt_two_pow (trace_fit _ (hf w.arg) w.i) (square_fit _ (hf w.arg) w.i))
    (degree_le _))

def Real.pole (p : Mod G) (x : Real G f) (y : Real G g)
    (hf : Small G f) (hg : Small G g) :
    Real G (fun a ↦ weight (degree (G.n a)) (chosen (G.n a)) (f a) (g a)) := by
  have b : Small G (fun a ↦ f a ^^^ g a) :=
    fun a ↦ Nat.xor_lt_two_pow (hf a) (hg a)
  exact Real.reciprocal p (x.exclusive y (fun a ↦ cap_pow (b a) (degree_le _))) b

end Branching.Program.Family.Uniform
