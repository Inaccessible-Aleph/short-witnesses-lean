import TapeEncoding

/-! Explicit polynomial budgets and an interface with reusable zeroed workspace. -/
namespace Branching.Program.TuringSimulation

inductive Poly : (ℕ → ℕ) → Prop
  | const (c : ℕ) : Poly (fun _ ↦ c)
  | var : Poly id
  | add {a b} : Poly a → Poly b → Poly (fun n ↦ a n + b n)
  | mul {a b} : Poly a → Poly b → Poly (fun n ↦ a n * b n)

theorem Poly.power {f} (h : Poly f) : ∃ k : ℕ, ∀ n, f n ≤ (n+2)^k := by
  induction h with
  | const c =>
    exact ⟨c,fun n ↦ (Nat.lt_two_pow_self (n:=c)).le.trans
      (Nat.pow_le_pow_left (by omega) c)⟩
  | var => exact ⟨1,by simp⟩
  | @add a b _ _ ha hb =>
    obtain ⟨i,hi⟩ := ha
    obtain ⟨j,hj⟩ := hb
    refine ⟨max i j + 1,fun n ↦ ?_⟩
    have u := (hi n).trans (Nat.pow_le_pow_right (by omega : 0 < n+2) (Nat.le_max_left i j))
    have v := (hj n).trans (Nat.pow_le_pow_right (by omega : 0 < n+2) (Nat.le_max_right i j))
    rw [pow_succ]
    exact (Nat.add_le_add u v).trans (by rw [← Nat.mul_two]; exact Nat.mul_le_mul_left _ (by omega))
  | mul _ _ ha hb =>
    obtain ⟨i,hi⟩ := ha
    obtain ⟨j,hj⟩ := hb
    exact ⟨i+j,fun n ↦ by rw [pow_add]; exact Nat.mul_le_mul (hi n) (hj n)⟩

structure Budget where
  val : ℕ → ℕ
  good : Poly val

instance : CoeFun Budget (fun _ ↦ ℕ → ℕ) := ⟨Budget.val⟩
instance : Add Budget := ⟨fun a b ↦ ⟨_,a.good.add b.good⟩⟩
instance : Mul Budget := ⟨fun a b ↦ ⟨_,a.good.mul b.good⟩⟩
def num (a : ℕ) : Budget := ⟨_,Poly.const a⟩
instance (n : ℕ) : OfNat Budget n := ⟨num n⟩
def size : Budget := ⟨_,Poly.var⟩

@[simp] theorem add_val (a b : Budget) (n : ℕ) : (a+b) n = a n + b n := rfl
@[simp] theorem mul_val (a b : Budget) (n : ℕ) : (a*b) n = a n * b n := rfl
@[simp] theorem num_val (a n : ℕ) : num a n = a := rfl
@[simp] theorem val0 (n : ℕ) : (0 : Budget) n = 0 := rfl
@[simp] theorem val1 (n : ℕ) : (1 : Budget) n = 1 := rfl
@[simp] theorem val2 (n : ℕ) : (2 : Budget) n = 2 := rfl
@[simp] theorem val3 (n : ℕ) : (3 : Budget) n = 3 := rfl
@[simp] theorem val4 (n : ℕ) : (4 : Budget) n = 4 := rfl
@[simp] theorem val5 (n : ℕ) : (5 : Budget) n = 5 := rfl
@[simp] theorem val6 (n : ℕ) : (6 : Budget) n = 6 := rfl
@[simp] theorem val7 (n : ℕ) : (7 : Budget) n = 7 := rfl
@[simp] theorem val8 (n : ℕ) : (8 : Budget) n = 8 := rfl
@[simp] theorem val9 (n : ℕ) : (9 : Budget) n = 9 := rfl
@[simp] theorem val10 (n : ℕ) : (10 : Budget) n = 10 := rfl
@[simp] theorem val16 (n : ℕ) : (16 : Budget) n = 16 := rfl
@[simp] theorem size_val (n : ℕ) : size n = n := rfl

structure World (X : Type) where
  input : X → Input
  base : ℕ
  pos : 0 < base
  bank : X → Store

variable {X Y : Type} {W : World X} {f g : X → ℕ}

structure Ready (W : World X) (m : ℕ) (x : X) (s : Store) : Prop where
  home : s 0 = 0
  fixed : ∀ j, 0 < j → j < W.base → s j = W.bank x j
  free : ∀ j, m ≤ j → s j = 0

theorem Ready.push {m x s} (r : Ready W m x s) (h : W.base ≤ m) (u : ℕ) :
    Ready W (m+1) x (put s m u) := by
  have := W.pos
  exact ⟨(away s u (by omega)).trans r.home,
    fun j a b ↦ (away s u (by omega)).trans (r.fixed j a b),
    fun j a ↦ (away s u (by omega)).trans (r.free j (by omega))⟩

def Small (W : World X) (f : X → ℕ) := { b : Budget // ∀ x, f x ≤ b (W.input x).n }

/-- Each subroutine starts on the input origin. It returns to the origin,
places the result on head m and restores every other head. -/
structure Routine (W : World X) (f : X → ℕ) (m : ℕ) where
  code : Code
  time : Budget
  spec : ∀ x,
    f x ≤ time (W.input x).n ∧ ∀ s, Ready W m x s →
      Run (W.input x) code s (put s m (f x)) (time (W.input x).n)

def P (W : World X) (f : X → ℕ) := ∀ m, W.base ≤ m → Routine W f m

def P.small (h : P W f) : Small W f := by
  obtain ⟨_,b,q⟩ := h W.base le_rfl
  exact ⟨b,fun x ↦ (q x).1⟩

def P.eq (h : P W f) (e : ∀ x, f x = g x) : P W g := funext e ▸ h

structure Ext (V : World Y) (W : World X) (u : Y → X) : Prop where
  input : ∀ y, V.input y = W.input (u y)
  room : W.base ≤ V.base
  old : ∀ y j, 0 < j → j < W.base → V.bank y j = W.bank (u y) j

def P.lift {V : World Y} {u : Y → X} (h : P W f) (e : Ext V W u) :
    P V (fun y ↦ f (u y)) := by
  intro m hm
  obtain ⟨p,b,q⟩ := h m (e.room.trans hm)
  refine ⟨p,b,fun y ↦ ?_⟩
  rw [e.input]
  exact ⟨(q _).1,fun s r ↦ (q _).2 s ⟨r.home,fun j a c ↦
    (r.fixed j a (lt_of_lt_of_le c e.room)).trans (e.old y j a c),r.free⟩⟩

end Branching.Program.TuringSimulation
