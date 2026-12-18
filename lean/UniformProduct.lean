import UniformLocal
import WordSizes

/-! Compiling carryless multiplication into bounded loops. -/
namespace Branching.Program.Family.Uniform

open Code

def Small (G : Source) (f : G.A → Nat) := ∀ a, f a < 2^degree (G.n a)
def Double (G : Source) (f : G.A → Nat) := ∀ a, f a < 2^(2*degree (G.n a))

variable {G : Source} {f g : G.A → Nat}

theorem Small.double (h : Small G f) : Double G f :=
  fun a ↦ Nat.lt_of_lt_of_le (h a) (Nat.pow_le_pow_right (by decide) (by omega))

theorem Double.length (h : Double G f) (a : G.A) : (f a).log2 + 1 ≤ 2*degree (G.n a) :=
  bits_bound (h a) (by have := size_pos (G.n a); omega)

theorem Small.length (h : Small G f) (a : G.A) : (f a).log2 + 1 ≤ degree (G.n a) :=
  bits_bound (h a) (size_pos _)

def Real.widthCode (x : Real G f) (h : Double G f) :
    Real G (fun a ↦ (f a).log2+1) :=
  x.log.plus (one G) (fun a ↦ cap_index (Nat.le_trans (h.length a) (by unfold width; omega)))

def Real.productCode (x : Real G f) (y : Real G g) (hf : Small G f) (hg : Small G g) :
    Real G (fun a ↦ product (f a) (g a)) := by
  let l := fun a ↦ (g a).log2+1
  let acc := fun a ↦ productSteps (f a) (g a)
  let cnt := y.widthCode hg.double
  refine iterate (G:=G) acc cnt (zero G) ?_
  let k := counter cnt acc
  have ki (s : Frame G l) : s.i < degree (G.n s.arg) :=
    Nat.lt_of_lt_of_le s.lt (hg.length s.arg)
  have fits (s : Frame G l) : degree (G.n s.arg)+s.i ≤ width (G.n s.arg) := by
    have := ki s
    unfold width
    omega
  let z := register (G:=G) l acc (fun a i hi ↦
    cap_pow (productSteps_bound (hf a) (g a) i) (fits ⟨a,i,hi⟩))
  let sh := (x.lift l acc).shift k
    (fun s ↦ Nat.le_trans (Nat.le_add_left _ _) (fits s))
    (fun s ↦ cap_pow (shift_bound (hf s.arg) s.i) (fits s))
  let sum := z.exclusive sh (fun s ↦ cap_pow
    (Nat.xor_lt_two_pow (productSteps_bound (hf s.arg) (g s.arg) s.i)
      (shift_bound (hf s.arg) s.i)) (fits s))
  exact (y.lift l acc).ifBit k sum z

end Branching.Program.Family.Uniform
