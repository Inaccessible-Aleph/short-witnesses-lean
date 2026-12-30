import UnaryArithmetic

/-! A finite control language. Tape zero carries the input and all tapes have
a permanent origin mark. Every atomic move changes just one head by one cell. -/
namespace Branching.Program.TuringSimulation

structure Input where
  n : ℕ
  x : Fin n → Bool

def Input.cell (w : Input) (i : ℕ) : Option Bool :=
  if h : i < w.n then some (w.x ⟨i,h⟩) else none

abbrev Store := ℕ → ℕ

def put (s : Store) (j a : ℕ) : Store := fun i ↦ if i = j then a else s i

@[simp] theorem here (s : Store) (j a : ℕ) : put s j a j = a := by simp [put]
theorem away {i j : ℕ} (s : Store) (a : ℕ) (h : i ≠ j) : put s j a i = s i := by
  simp [put,h]

@[simp] theorem again (s : Store) (i a b : ℕ) : put (put s i a) i b = put s i b := by
  funext j
  unfold put
  grind

@[simp] theorem restore (s : Store) (i : ℕ) : put s i (s i) = s := by
  funext j
  unfold put
  grind

theorem swap {i j : ℕ} (h : i ≠ j) (s : Store) (a b : ℕ) :
    put (put s i a) j b = put (put s j b) i a := by
  funext u
  unfold put
  split_ifs <;> grind

inductive Test
  | off (j : ℕ)
  | data
  | one

def Test.on (w : Input) (s : Store) : Test → Bool
  | .off j => decide (s j ≠ 0)
  | .data => (w.cell (s 0)).isSome
  | .one => (w.cell (s 0)).getD false

inductive Code
  | move (j : ℕ) (right : Bool)
  | skip
  | seq (a b : Code)
  | fork (t : Test) (a b : Code)
  | loop (t : Test) (a : Code)

infixr:65 " ;;ₕ " => Code.seq

def slide (a : ℕ) (b : Bool) := if b then a+1 else a-1
def up (i : ℕ) := Code.move i true
def down (i : ℕ) := Code.move i false

/-- The time index is an upper bound. Entering a sequence and every guard
test cost a transition, including the last test of a loop. -/
inductive Run (w : Input) : Code → Store → Store → ℕ → Prop where
  | move (s : Store) (i : ℕ) (b : Bool) :
      Run w (.move i b) s (put s i (slide (s i) b)) 1
  | skip (s : Store) : Run w .skip s s 1
  | seq {a b s r v t u} : Run w a s r t → Run w b r v u → Run w (.seq a b) s v (t+u+1)
  | yes {g a b s r t} : Test.on w s g = true → Run w a s r t → Run w (.fork g a b) s r (t+1)
  | no {g a b s r t} : Test.on w s g = false → Run w b s r t → Run w (.fork g a b) s r (t+1)
  | stop {g a s} : Test.on w s g = false → Run w (.loop g a) s s 1
  | next {g a s r v t u} : Test.on w s g = true → Run w a s r t →
      Run w (.loop g a) r v u → Run w (.loop g a) s v (t+u+1)
  | mono {a s r t u} : Run w a s r t → t ≤ u → Run w a s r u

variable {w : Input} {s : Store} {i a : ℕ}

theorem inc (h : s i = a) : Run w (up i) s (put s i (a+1)) 1 := by
  subst a
  exact Run.move s _ true

theorem dec (h : s i = a) : Run w (down i) s (put s i (a-1)) 1 := by
  subst a
  exact Run.move s _ false

/-- Run a loop along a proposed sequence of stores. The exit store and all
continuation tests are checked, including the empty case. -/
theorem repeat_run {g : Test} {body : Code} {t n : ℕ} (S : ℕ → Store)
    (finish : Test.on w (S n) g = false)
    (step : ∀ j < n, Test.on w (S j) g = true ∧ Run w body (S j) (S (j+1)) t) :
    Run w (.loop g body) (S 0) (S n) (n*(t+1)+1) := by
  induction n generalizing S with
  | zero => simpa using Run.stop (a:=body) finish
  | succ n ih =>
    have q := ih (fun j ↦ S (j+1)) finish (fun j h ↦ step (j+1) (by omega))
    have r := step 0 (Nat.succ_pos _)
    exact (Run.next r.1 r.2 q).mono (by rw [Nat.succ_mul]; omega)

end Branching.Program.TuringSimulation
