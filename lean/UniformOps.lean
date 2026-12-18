import UniformRegisters

/-! Operations on small natural values in the loop language. -/
namespace Branching.Program.Family.Uniform

variable {G : Source} {f g h v : G.A → Nat}

def Real.plus (x : Real G f) (y : Real G g) (bound : ∀ a, f a+g a ≤ cap (G.n a)) :
    Real G (fun a ↦ f a+g a) :=
  operation .add x y (fun _ ↦ rfl) bound

def Real.minus (x : Real G f) (y : Real G g) : Real G (fun a ↦ f a-g a) :=
  operation .sub x y (fun _ ↦ rfl) (fun a ↦ Nat.le_trans (Nat.sub_le _ _) (x.bound a))

def Real.half (x : Real G f) : Real G (fun a ↦ f a/2) :=
  operation .half x (zero G) (fun _ ↦ rfl)
    (fun a ↦ Nat.le_trans (Nat.div_le_self _ _) (x.bound a))

def Real.log (x : Real G f) : Real G (fun a ↦ (f a).log2) :=
  operation .log x (zero G) (fun _ ↦ rfl)
    (fun a ↦ Nat.le_trans (Nat.log2_le_self _) (x.bound a))

def Real.exclusive (x : Real G f) (y : Real G g)
    (bound : ∀ a, f a ^^^ g a ≤ cap (G.n a)) :
    Real G (fun a ↦ f a ^^^ g a) :=
  operation .xor x y (fun _ ↦ rfl) bound

def Real.shift (x : Real G f) (y : Real G g) (hi : ∀ a, g a ≤ width (G.n a))
    (bound : ∀ a, f a <<< g a ≤ cap (G.n a)) : Real G (fun a ↦ f a <<< g a) :=
  operation .shift x y (fun a ↦ by simp only [Op.doOp,hi a,ite_true]) bound

def Real.pow (x : Real G f) (hi : ∀ a, f a ≤ width (G.n a)) :
    Real G (fun a ↦ 2^f a) := by
  refine ((one G).shift x hi ?_).congr (fun a ↦ ?_)
  · intro a
    rw [Nat.shiftLeft_eq,Nat.one_mul]
    exact Nat.pow_le_pow_right (by decide) (hi a)
  · rw [Nat.shiftLeft_eq,Nat.one_mul]

def Real.lt (x : Real G f) (y : Real G g) :
    Real G (fun a ↦ if f a < g a then 1 else 0) :=
  operation .lt x y (fun _ ↦ rfl)
    (fun _ ↦ by split <;> first | exact cap_one _ | exact Nat.zero_le _)

def Real.same (x : Real G f) (y : Real G g) :
    Real G (fun a ↦ if f a = g a then 1 else 0) :=
  operation .eq x y (fun _ ↦ rfl)
    (fun _ ↦ by split <;> first | exact cap_one _ | exact Nat.zero_le _)

def Real.test (x : Real G f) (y : Real G g) :
    Real G (fun a ↦ digit ((f a).testBit (g a))) :=
  operation .test x y (fun _ ↦ rfl)
    (fun _ ↦ Nat.le_trans (digit_small _) (cap_one _))

def Real.ifLT (x : Real G f) (y : Real G g) (u : Real G h) (w : Real G v) :
    Real G (fun a ↦ if f a < g a then h a else v a) :=
  ((x.lt y).choose u w).congr (fun a ↦ by by_cases e : f a < g a <;> simp [e])

def Real.ifBit (x : Real G f) (y : Real G g) (u : Real G h) (w : Real G v) :
    Real G (fun a ↦ if (f a).testBit (g a) then h a else v a) :=
  ((x.test y).choose u w).congr
    (fun a ↦ by cases (f a).testBit (g a) <;> simp [digit])

theorem width_le (N : Nat) : width N ≤ cap N :=
  Nat.le_of_lt (Nat.lt_two_pow_self)

theorem size_pos (N : Nat) : 0 < degree N := Nat.succ_pos _

theorem degree_le (N : Nat) : degree N ≤ width N := by unfold width; omega

def fieldDegree (G : Source) : Real G (fun a ↦ degree (G.n a)) :=
  ((length G).minus (one G)).log.plus (one G)
    (fun _ ↦ Nat.le_trans (degree_le _) (width_le _))

def wordBase (G : Source) : Real G (fun a ↦ 2^degree (G.n a)) :=
  (fieldDegree G).pow (fun _ ↦ degree_le _)

end Branching.Program.Family.Uniform
