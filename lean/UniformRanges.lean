import UniformField

/-! Intervals of actual input positions and bounded XOR loops. -/
namespace Branching.Program.Family.Uniform

open Code Formula

def rowCount (N : Nat) := N-2*(N/5)
def rightStart (N : Nat) := N-N/5

theorem row_length (N : Nat) : (rows N).length = rowCount N := by
  rw [rows,List.length_take,List.length_finRange,rowCount]
  omega

theorem rest_length (N : Nat) : (rest N).length = 2*(N/5) := by
  rw [rest,List.length_drop,List.length_finRange]
  omega

theorem left_length (N : Nat) : (left N).length = N/5 := by
  rw [left,List.length_take,rest_length]
  omega

theorem right_length (N : Nat) : (right N).length = N/5 := by
  rw [right,List.length_drop,rest_length]
  omega

theorem row_vals (N : Nat) : (rows N).map Fin.val = List.range' 0 (rowCount N) := by
  apply List.ext_getElem
  · rw [List.length_map,row_length,List.length_range']
  · intro i hi ht
    simp [rows]

theorem left_vals (N : Nat) : (left N).map Fin.val = List.range' (rowCount N) (N/5) := by
  apply List.ext_getElem
  · rw [List.length_map,left_length,List.length_range']
  · intro i hi ht
    simp [left,rest,rowCount]

theorem right_vals (N : Nat) :
    (right N).map Fin.val = List.range' (rightStart N) (N/5) := by
  apply List.ext_getElem
  · rw [List.length_map,right_length,List.length_range']
  · intro i hi ht
    simp [right,rest,rightStart]
    omega

def accum (f : Nat → Nat) (a : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => accum f a k ^^^ f (a+k)

theorem accum_small {m : Nat} {f : Nat → Nat} (h : ∀ i, f i < 2^m) (a k : Nat) :
    accum f a k < 2^m := by
  induction k with
  | zero => exact Nat.two_pow_pos _
  | succ k ih => exact Nat.xor_lt_two_pow ih (h _)

variable {G : Source} {f g : G.A → Nat}

def accumulate (term : G.A → Nat → Nat) (_offset : Real G f) (cnt : Real G g)
    (_bound : ∀ a, f a + g a ≤ G.n a)
    (small : ∀ a i, term a i < 2^degree (G.n a))
    (body : Real (during G g (fun a ↦ accum (term a) (f a)))
      (fun s ↦ term s.arg (f s.arg+s.i))) :
    Real G (fun a ↦ accum (term a) (f a) (g a)) := by
  let y := fun a ↦ accum (term a) (f a)
  let r := register (G:=G) g y (fun a i _ ↦
    cap_pow (accum_small (small a) _ i) (degree_le _))
  refine iterate (G:=G) y cnt (zero _) ?_
  exact r.exclusive body (fun s ↦ cap_pow (Nat.xor_lt_two_pow
    (accum_small (small s.arg) _ s.i) (small s.arg _)) (degree_le _))

theorem in_range (b : ∀ a, f a + g a ≤ G.n a) (s : Frame G g) :
    f s.arg+s.i < 2^degree (G.n s.arg) :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left s.lt _) (Nat.le_trans (b _) (needed _))

def index (x : Real G f) (c : Real G g) (b : ∀ a, f a+g a ≤ G.n a)
    (y : G.A → Nat → Nat) :
    Real (during G g y) (fun s ↦ f s.arg+s.i) :=
  (x.lift g y).plus (counter c y)
    (fun s ↦ cap_pow (in_range (G:=G) b s) (degree_le _))

end Branching.Program.Family.Uniform
