import UniformSearch

/-! The compiler is total even in the absence of field-existence facts.
The last line of the bounded search is a sentinel. The Mathlib proof
shows that the word-size fallback can never be reached. -/
namespace Branching.Program.Family.Uniform

open Code

def chosen (N : Nat) :=
  let m := degree N
  let p := modulusCode m
  if p < 2^(m+1) then p else 2^m

theorem chosen_eq {N : Nat} (h : modulusCode (degree N) < 2^(degree N+1)) :
    chosen N = modulusCode (degree N) := by simp only [chosen,h,ite_true]

theorem chosen_size (N : Nat) : chosen N ≠ 0 ∧ (chosen N).log2 = degree N := by
  dsimp only [chosen]
  split
  next e =>
    have a : candidate (degree N) (modulusCode (degree N)) = true :=
      least_spec _ _ e
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp a).1
  · have t := Nat.ne_of_gt (Nat.two_pow_pos (degree N))
    refine ⟨t,(Nat.log2_eq_iff t).mpr ⟨Nat.le_refl _,?_⟩⟩
    rw [Nat.pow_succ]
    have := Nat.two_pow_pos (degree N)
    omega

theorem chosen_double (N : Nat) : chosen N < 2^(2*degree N) := by
  have b := (Nat.log2_eq_iff (chosen_size N).1).mp (chosen_size N).2
  exact Nat.lt_of_lt_of_le b.2
    (Nat.pow_le_pow_right (by decide) (by have := size_pos N; omega))

def useModulus (G : Source) : Real G (fun a ↦ chosen (G.n a)) := by
  let p := modulusProgram G
  exact p.bind (p.savedValue.ifLT (limit _) p.savedValue (wordBase _))

abbrev Mod (G : Source) := Real G (fun a ↦ chosen (G.n a))

variable {G : Source} {f g : G.A → Nat}

def Real.multiply (p : Mod G) (x : Real G f) (y : Real G g)
    (hf : Small G f) (hg : Small G g) :
    Real G (fun a ↦ times (chosen (G.n a)) (f a) (g a)) := by
  let prod := x.productCode y hf hg
  exact prod.bind (prod.savedValue.remCode (p.keep _)
    (fun a ↦ product_bound (hf a) (hg a) (size_pos _)) (fun _ ↦ chosen_double _))

theorem times_fit (N a b : Nat) : times (chosen N) a b < 2^degree N :=
  times_small (chosen_size N).1 (chosen_size N).2 _ _

def Real.square (p : Mod G) (x : Real G f) (hf : Small G f) :
    Real G (fun a ↦ times (chosen (G.n a)) (f a) (f a)) :=
  x.bind (Real.multiply (p.keep _) x.savedValue x.savedValue hf hf)

end Branching.Program.Family.Uniform
