import UniformProduct

/-! The loop counter advances while the polynomial shifts decrease. -/
namespace Branching.Program.Family.Uniform

open Code

def divSteps (a b : Nat) : Nat → Nat
  | 0 => a
  | i+1 => cancel b (a.log2-i) (divSteps a b i)

theorem remaining (a b i : Nat) (h : i ≤ a.log2+1) :
    reduce b (a.log2+1-i) (divSteps a b i) = rem a b := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have e := ih (by omega)
    rw [show a.log2+1-i=(a.log2-i)+1 by omega,reduce] at e
    rw [divSteps,show a.log2+1-(i+1)=a.log2-i by omega]
    exact e

theorem divSteps_result (a b : Nat) : divSteps a b (a.log2+1) = rem a b := by
  have h := remaining a b (a.log2+1) (Nat.le_refl _)
  rw [Nat.sub_self,reduce] at h
  exact h

variable {G : Source} {f g : G.A → Nat}

theorem shift_ok (hf : Double G f) (hg : Double G g) (a : G.A) (i : Nat) :
    g a <<< ((f a).log2-i) < 2^width (G.n a) := by
  have e := hf.length a
  exact Nat.lt_of_lt_of_le (shift_bound (hg a) ((f a).log2-i))
    (Nat.pow_le_pow_right (by decide) (by unfold width; omega))

theorem divSteps_bound (hf : Double G f) (hg : Double G g) (a : G.A) (i : Nat) :
    divSteps (f a) (g a) i < 2^width (G.n a) := by
  induction i with
  | zero =>
    exact Nat.lt_of_lt_of_le (hf a)
      (Nat.pow_le_pow_right (by decide) (by unfold width; omega))
  | succ i ih =>
    rw [divSteps,cancel]
    split
    · exact Nat.xor_lt_two_pow ih (shift_ok hf hg a i)
    · exact ih

def Real.remCode (x : Real G f) (y : Real G g) (hf : Double G f) (hg : Double G g) :
    Real G (fun a ↦ rem (f a) (g a)) := by
  let l := fun a ↦ (f a).log2+1
  let acc := fun a ↦ divSteps (f a) (g a)
  let cnt := x.widthCode hf
  refine (iterate (G:=G) acc cnt x ?_).congr (fun _ ↦ divSteps_result _ _)
  let z := register (G:=G) l acc
    (fun a i _ ↦ Nat.le_of_lt (divSteps_bound hf hg a i))
  let k := (x.log.lift l acc).minus (counter cnt acc)
  let atBit := (y.log.lift l acc).plus k (fun s ↦
    cap_index (N:=G.n s.arg) (by
      have a := hf.length s.arg
      have b := hg.length s.arg
      unfold width
      omega))
  let sh := (y.lift l acc).shift k
    (fun s ↦ by
      change (f s.arg).log2 - s.i ≤ width (G.n s.arg)
      have h := hf.length s.arg
      unfold width
      omega)
    (fun s ↦ Nat.le_of_lt (shift_ok hf hg s.arg s.i))
  let sum := z.exclusive sh (fun s ↦ Nat.le_of_lt
    (Nat.xor_lt_two_pow (divSteps_bound hf hg s.arg s.i) (shift_ok hf hg s.arg s.i)))
  exact z.ifBit atBit sum z

end Branching.Program.Family.Uniform
