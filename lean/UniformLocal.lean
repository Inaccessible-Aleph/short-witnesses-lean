import UniformOps

/-! Saving intermediate values is a one-iteration loop. This makes the
computational meaning of shared subexpressions explicit. -/
namespace Branching.Program.Family.Uniform

def saved (G : Source) (f : G.A → Nat) : Source where
  A := G.A
  n := G.n
  x := G.x
  d := G.d+2
  r a := put (G.r a) G.d 0 (f a)

variable {G : Source} {f g : G.A → Nat}

def Real.keep (v : Real G g) (f : G.A → Nat) : Real (saved G f) g where
  code := v.code
  sound a r h := by
    apply v.sound a r
    intro i hi
    rw [h _ (by change i < G.d+2; omega)]
    change put _ G.d _ _ i = _
    simp [put,Nat.ne_of_lt hi,show i ≠ G.d+1 by omega]

def Real.savedValue (x : Real G f) : Real (saved G f) f where
  code := .reg (G.d+1)
  sound a r h := by
    rw [Expr.eval,h (G.d+1) (by change G.d+1 < G.d+2; omega)]
    change clip (G.n a) (put _ G.d _ (f a) (G.d+1)) = _
    simp only [put,Nat.succ_ne_self,ite_false,ite_true]
    exact clip_eq (x.bound a)

def Real.bind (x : Real G f) (b : Real (saved G f) g) : Real G g where
  code := .loop G.d (.const 1) x.code b.code
  sound a r h := by
    rw [Expr.eval,Expr.eval,clip_eq (cap_one _),x.sound a r h,fold,fold]
    refine b.sound a _ ?_
    intro i hi
    change i < G.d+2 at hi
    change put _ G.d 0 _ i = put (G.r a) G.d 0 _ i
    unfold put
    split
    · rfl
    · split
      · rfl
      · exact h i (by omega)

theorem cap_pow {N w a : Nat} (h : a < 2^w) (b : w ≤ width N) :
    a ≤ cap N :=
  Nat.le_trans (Nat.le_of_lt h) (Nat.pow_le_pow_right (by decide) b)

theorem cap_index {N i : Nat} (h : i ≤ width N) : i ≤ cap N := Nat.le_trans h (width_le _)

end Branching.Program.Family.Uniform
