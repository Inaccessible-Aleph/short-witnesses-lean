import UniformOps

/-! Boolean tests, universal checks over a range, and the first successful code. -/
namespace Branching.Program.Family.Uniform

variable {G : Source} {f g : G.A → Nat} {u v : G.A → Bool}

def Real.nonzero (a : Real G f) : Real G (fun s ↦ digit (decide (f s ≠ 0))) :=
  (a.choose (one G) (zero G)).congr (fun s ↦ by by_cases h : f s = 0 <;> simp [digit,h])

def Real.less (a : Real G f) (b : Real G g) :
    Real G (fun s ↦ digit (decide (f s < g s))) :=
  (a.lt b).congr (fun s ↦ by simp [digit])

def Real.equal (a : Real G f) (b : Real G g) :
    Real G (fun s ↦ digit (decide (f s = g s))) :=
  (a.same b).congr (fun s ↦ by simp [digit])

def Real.both (x : Real G (fun s ↦ digit (u s))) (y : Real G (fun s ↦ digit (v s))) :
    Real G (fun s ↦ digit (u s && v s)) :=
  (x.choose y (zero G)).congr (fun s ↦ by cases u s <;> simp [digit])

def Real.either (x : Real G (fun s ↦ digit (u s))) (y : Real G (fun s ↦ digit (v s))) :
    Real G (fun s ↦ digit (u s || v s)) :=
  (x.choose (one G) y).congr (fun s ↦ by cases u s <;> simp [digit])

def checks (p : G.A → Nat → Bool) (a : G.A) (i : Nat) :=
  digit ((List.range i).all (p a))

def checkAll (p : G.A → Nat → Bool) (c : Real G f)
    (body : Real (during G f (checks (G:=G) p)) (fun s ↦ digit (p s.arg s.i))) :
    Real G (fun s ↦ digit ((List.range (f s)).all (p s))) := by
  let acc := checks (G:=G) p
  let prev := register (G:=G) f acc
    (fun _ _ _ ↦ Nat.le_trans (digit_small _) (cap_one _))
  refine iterate (G:=G) acc c (one G) ?_
  refine (prev.choose body (zero _)).congr ?_
  intro s
  simp only [acc,checks,List.range_succ,List.all_append,List.all_cons,List.all_nil,
    Bool.and_true]
  cases (List.range s.i).all (p s.arg) <;> simp [digit]

def search (p : G.A → Nat → Bool) (c : Real G f)
    (body : Real (during G f (fun a ↦ Code.least (p a))) (fun s ↦ digit (p s.arg s.i))) :
    Real G (fun a ↦ Code.least (p a) (f a)) := by
  let y := fun a ↦ Code.least (p a)
  let z := register (G:=G) f y (fun a i h ↦
    Nat.le_trans (Code.least_le _ _) (Nat.le_trans (Nat.le_of_lt h) (c.bound a)))
  let i := counter c y
  let next := i.plus (one _) (fun s ↦ Nat.le_trans s.lt (c.bound s.arg))
  refine iterate (G:=G) y c (zero _) ?_
  refine (z.ifLT i z (body.choose i next)).congr ?_
  intro s
  simp only [y,Code.least]
  cases p s.arg s.i <;> simp [digit]

end Branching.Program.Family.Uniform
