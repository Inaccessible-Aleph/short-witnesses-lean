import UniformDivision
import UniformPredicates

/-! Trial division and the bounded search for the first modulus. -/
namespace Branching.Program.Family.Uniform

open Code

theorem width_room (N : Nat) : degree N+1 ≤ width N ∧ degree N/2+1 ≤ width N := by
  have := size_pos N
  unfold width
  omega

def two (G : Source) : Real G (fun _ ↦ 2) :=
  number G 2 (fun a ↦ cap_index (by have := size_pos (G.n a); unfold width; omega))

def limit (G : Source) : Real G (fun a ↦ 2^(degree (G.n a)+1)) :=
  ((fieldDegree G).plus (one G) (fun _ ↦ cap_index (width_room _).1)).pow
    (fun _ ↦ (width_room _).1)

def divisorLimit (G : Source) : Real G (fun a ↦ 2^(degree (G.n a)/2+1)) :=
  ((fieldDegree G).half.plus (one G) (fun _ ↦ cap_index (width_room _).2)).pow
    (fun _ ↦ (width_room _).2)

variable {G : Source} {f : G.A → Nat}

def Real.divisorCheck (x : Real G f) (h : Double G f) :
    Real G (fun a ↦ digit ((List.range (2^(degree (G.n a)/2+1))).all
      (fun b ↦ decide (b < 2) || decide (rem (f a) b ≠ 0)))) := by
  let p := fun a b ↦ decide (b < 2) || decide (rem (f a) b ≠ 0)
  let l := fun a ↦ 2^(degree (G.n a)/2+1)
  let acc := checks (G:=G) p
  refine checkAll (G:=G) p (divisorLimit G) ?_
  let i := counter (divisorLimit G) acc
  let z := (x.lift l acc).remCode i (fun s ↦ h s.arg)
    (fun s ↦ Nat.lt_of_lt_of_le s.lt (Nat.pow_le_pow_right (by decide) (by
      change degree (G.n s.arg)/2+1 ≤ 2*degree (G.n s.arg)
      have := size_pos (G.n s.arg)
      omega)))
  exact (i.less (two _)).either z.nonzero

def Real.checkCode (x : Real G f) (h : Double G f) :
    Real G (fun a ↦ digit (candidate (degree (G.n a)) (f a))) := by
  refine ((x.nonzero.both (x.log.equal (fieldDegree G))).both
    (x.divisorCheck h)).congr ?_
  intro a
  apply congrArg digit
  rw [Bool.eq_iff_iff]
  simp [candidate]

def modulusProgram (G : Source) : Real G (fun a ↦ modulusCode (degree (G.n a))) := by
  let p := fun a ↦ candidate (degree (G.n a))
  refine search (G:=G) p (limit G) ?_
  let i := counter (limit G) (fun a ↦ least (p a))
  exact i.checkCode (fun s ↦ Nat.lt_of_lt_of_le s.lt
    (Nat.pow_le_pow_right (by decide) (by
      change degree (G.n s.arg)+1 ≤ 2*degree (G.n s.arg)
      have := size_pos (G.n s.arg)
      omega)))

end Branching.Program.Family.Uniform
