import BoundedLoop

/-! A verified compiler interface. A context consists of the input length,
the input bits, and a fixed number of local registers. A realization is an
actual syntax tree and a proof that the tree works in every such context. -/
namespace Branching.Program.Family.Uniform

structure Source where
  A : Type
  n : A → Nat
  x : (a : A) → Fin (n a) → Bool
  d : Nat
  r : A → Env

def Source.ok (G : Source) (a : G.A) (r : Env) : Prop :=
  ∀ i, i < G.d → r i = G.r a i

structure Real (G : Source) (f : G.A → Nat) where
  code : Expr
  sound : ∀ a r, G.ok a r → code.eval (G.x a) r = f a

variable {G : Source} {f g : G.A → Nat}

def Real.congr (u : Real G f) (eq : ∀ a, f a = g a) : Real G g :=
  ⟨u.code,fun a r hr ↦ (u.sound a r hr).trans (eq a)⟩

theorem Real.bound (u : Real G f) (a : G.A) : f a ≤ cap (G.n a) := by
  rw [←u.sound a (G.r a) (fun _ _ ↦ rfl)]
  exact eval_le _ _ _

theorem clip_eq {N a : Nat} (h : a ≤ cap N) : clip N a = a := Nat.min_eq_left h

def number (G : Source) (k : Nat) (h : ∀ a, k ≤ cap (G.n a)) :
    Real G (fun _ ↦ k) :=
  ⟨.const k,fun a _ _ ↦ clip_eq (h a)⟩

def zero (G : Source) := number G 0 (fun _ ↦ Nat.zero_le _)
def one (G : Source) := number G 1 (fun _ ↦ cap_one _)
def length (G : Source) : Real G G.n := ⟨.size,fun _ _ _ ↦ rfl⟩

def operation (o : Op) (u : Real G f) (v : Real G g) {h : G.A → Nat}
    (eq : ∀ a, o.doOp (G.n a) (f a) (g a) = h a) (small : ∀ a, h a ≤ cap (G.n a)) :
    Real G h where
  code := .apply o u.code v.code
  sound a r hr := by
    rw [Expr.eval,u.sound a r hr,v.sound a r hr,eq,clip_eq (small a)]

def Real.choose {h : G.A → Nat} (u : Real G f) (v : Real G g) (w : Real G h) :
    Real G (fun a ↦ if f a = 0 then h a else g a) where
  code := .branch u.code v.code w.code
  sound a r hr := by
    rw [Expr.eval,u.sound a r hr,v.sound a r hr,w.sound a r hr]

def Real.input (u : Real G f) : Real G (fun a ↦ bit (G.x a) (f a)) where
  code := .read u.code
  sound a r hr := by rw [Expr.eval,u.sound a r hr]

structure Frame (G : Source) (l : G.A → Nat) where
  arg : G.A
  i : Nat
  lt : i < l arg

def during (G : Source) (l : G.A → Nat) (y : G.A → Nat → Nat) : Source where
  A := Frame G l
  n s := G.n s.arg
  x s := G.x s.arg
  d := G.d+2
  r s := put (G.r s.arg) G.d s.i (y s.arg s.i)

variable {l : G.A → Nat} {y : G.A → Nat → Nat}

theorem outer {s : Frame G l} {r : Env} (h : (during G l y).ok s r) : G.ok s.arg r := by
  intro i hi
  rw [h i (by change i < G.d+2; omega)]
  change put _ G.d _ _ i = _
  simp [put,Nat.ne_of_lt hi,show i ≠ G.d+1 by omega]

def Real.lift (u : Real G f) (l : G.A → Nat) (y : G.A → Nat → Nat) :
    Real (during G l y) (fun s ↦ f s.arg) :=
  ⟨u.code,fun s r h ↦ u.sound s.arg r (outer h)⟩

def counter (cnt : Real G l) (y : G.A → Nat → Nat) :
    Real (during G l y) (fun s ↦ s.i) where
  code := .reg G.d
  sound s r h := by
    rw [Expr.eval,h G.d (by change G.d < G.d+2; omega)]
    change clip (G.n s.arg) (put _ G.d _ _ G.d) = _
    simp only [put,ite_true]
    exact clip_eq (Nat.le_trans (Nat.le_of_lt s.lt) (cnt.bound _))

def register (l : G.A → Nat) (y : G.A → Nat → Nat)
    (bound : ∀ a i, i < l a → y a i ≤ cap (G.n a)) :
    Real (during G l y) (fun s ↦ y s.arg s.i) where
  code := .reg (G.d+1)
  sound s r h := by
    rw [Expr.eval,h (G.d+1) (by change G.d+1 < G.d+2; omega)]
    change clip (G.n s.arg) (put _ G.d _ _ (G.d+1)) = _
    simp only [put,Nat.succ_ne_self,ite_false,ite_true]
    exact clip_eq (bound _ _ s.lt)

def iterate (y : G.A → Nat → Nat) (cnt : Real G l) (z : Real G (fun a ↦ y a 0))
    (body : Real (during G l y) (fun s ↦ y s.arg (s.i+1))) :
    Real G (fun a ↦ y a (l a)) where
  code := .loop G.d cnt.code z.code body.code
  sound a r h := by
    rw [Expr.eval,cnt.sound a r h,z.sound a r h]
    suffices ∀ j, j ≤ l a →
        fold (y a 0) (fun i c ↦ body.code.eval (G.x a) (put r G.d i c)) j = y a j from
      this _ (Nat.le_refl _)
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [fold,ih (by omega)]
      refine body.sound (⟨a,j,hj⟩ : Frame G l) _ ?_
      intro i hi
      change i < G.d + 2 at hi
      change put _ G.d j _ i = put (G.r a) G.d j _ i
      unfold put
      split
      · rfl
      · split
        · rfl
        · exact h i (by omega)

end Branching.Program.Family.Uniform
