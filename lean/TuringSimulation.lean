import RegisterCompiler
import InstructionSimulation
import UniformMain

/-! Uniform polynomial time in actual head moves and finite-control transitions. -/
namespace Branching.Program.TuringSimulation
open Family Family.Uniform

def build (e : Expr) := compile e source (fun _ _ ↦ 0)
  (fun _ ↦ (zero source).eq (by intro w; simp [clip])) 1 le_rfl

def machine (e : Expr) := (build e).code
def budget (e : Expr) := (build e).time

theorem instruction (e : Expr) (w : Input) :
    ∃ j ≤ (build e).time w.n,
      (tick (p:=(build e).code) w)^[j] (boot (build e).code) =
        (stop (build e).code,restrict (build e).code
          (put (fun _ ↦ 0) 1 (e.eval w.x (fun _ ↦ 0)))) := by
  have h := ((build e).spec w).2 (fun _ ↦ 0) ⟨rfl,fun _ _ _ ↦ rfl,fun _ _ ↦ rfl⟩
  obtain ⟨_,j,le,eq⟩ := simulate h (build e).code [] (start (build e).code).property
  exact ⟨j,le,eq⟩

/-- The blank-tape left-end marker distinguishes zero from one. -/
def answer {p : Code} (c : Config p) : Option Bool :=
  if c.1.val.isEmpty then some (decide (c.2 (out p) ≠ 0)) else none

abbrev Full (p : Code) := Config p × Option Bool

def transition {p : Code} (w : Input) (c : Full p) : Full p :=
  (tick w c.1,answer c.1)

theorem first_component {p : Code} (w : Input) (c : Full p) (j : ℕ) :
    ((transition w)^[j] c).1 = (tick w)^[j] c.1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',transition,ih]

def final (p : Code) (b : Bool) : Full p :=
  ((stop p,restrict p (put (fun _ ↦ 0) 1 (digit b))),some b)

theorem readout (p : Code) (b : Bool) :
    answer (final p b).1 = some b := by cases b <;> rfl

theorem absorbing (p : Code) (w : Input) (b : Bool) :
    transition w (final p b) = final p b :=
  Prod.ext (halt w _) (readout _ _)

/-- A halt includes the transition which reports the result. -/
def Halts (p : Code) (w : Input) (b : Bool) (t : ℕ) :=
  ∃ j ≤ t, (transition (p:=p) w)^[j] (boot p,none) = final p b

theorem report (e : Expr) (w : Input) (b : Bool)
    (h : e.eval w.x (fun _ ↦ 0) = digit b) :
    Halts (machine e) w b (budget e w.n + 1) := by
  unfold machine budget
  obtain ⟨i,le,eq⟩ := instruction e w
  rw [h] at eq
  refine ⟨i+1,Nat.succ_le_succ le,?_⟩
  have u : (tick (p:=(build e).code) w)^[i] (boot (build e).code) =
      (final (build e).code b).1 := eq
  rw [Function.iterate_succ_apply',transition,first_component]
  change (tick w ((tick (p:=(build e).code) w)^[i] (boot (build e).code)),
    answer ((tick (p:=(build e).code) w)^[i] (boot (build e).code))) = _
  rw [u]
  exact absorbing _ _ _

theorem exact_time (w : Input) :
    Halts (machine fixedProgram) w (Canonical.quartic w.n w.x) (budget fixedProgram w.n + 1) :=
  report fixedProgram w (Canonical.quartic w.n w.x) (uniform_time w.x (fun _ ↦ 0)).1

theorem Halts.mono {p : Code} {w : Input} {b : Bool} {i j : ℕ}
    (h : Halts p w b i) (le : i ≤ j) : Halts p w b j := by
  obtain ⟨k,hk,e⟩ := h
  exact ⟨k,hk.trans le,e⟩

theorem uniform_bound (p : Code) (b : Budget) (f : Input → Bool)
    (h : ∀ w : Input, Halts p w (f w) (b w.n + 1)) :
    ∃ d : ℕ, ∀ (N : ℕ) (x : Fin N → Bool), Halts p ⟨N,x⟩ (f ⟨N,x⟩) ((N+2)^d) := by
  obtain ⟨d,hd⟩ := (b+1).good.power
  exact ⟨d,fun N x ↦ (h ⟨N,x⟩).mono (hd N)⟩

/-- One fixed transition table and one exponent for all inputs. -/
theorem polynomial_time :
    ∃ d : ℕ, ∀ (N : ℕ) (x : Fin N → Bool),
      Halts (machine fixedProgram) ⟨N,x⟩ (Canonical.quartic N x) ((N+2)^d) :=
  uniform_bound (machine fixedProgram) (budget fixedProgram)
    (fun w ↦ Canonical.quartic w.n w.x) exact_time

end Branching.Program.TuringSimulation
