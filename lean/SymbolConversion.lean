import CycleDeletion
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sets

/-! Conversion of the cutoff predicate to a nondeterministic symbol program.
A bit position specifies a symbol address and a Boolean function of that symbol.
Only the reachable part of the displayed state set is retained. -/
noncomputable section
namespace Branching.Program.Symbol
open TraceBias Witness
open scoped Classical
variable {M n k : ℕ} {Q A : Type}

structure Code (M n : ℕ) (A : Type) where
  dummy : Fin n
  addr : Fin M → Fin n
  read : Fin M → A → Bool

abbrev Node (Q : Type) (M k : ℕ) := Option (Bool ⊕ (Q × Fin M × Fin k))

def rank : Node Q M k → ℕ
  | none => k+1
  | some (.inl _) => 0
  | some (.inr (_,_,j)) => j.val+1

variable (C : Code M n A) (G : Graph (Fin M) Q)

def encode (x : Fin n → A) : Bits (Fin M) := fun i ↦ C.read i (x (C.addr i))

def address : Node Q M k → Fin n
  | some (.inr (_,i,_)) => C.addr i
  | _ => C.dummy

def next (q : Q) (t : ℕ) : Node Q M k → Prop
  | none => False
  | some (.inl true) => G.Walk q [] G.sink
  | some (.inl false) => True
  | some (.inr (r,_,j)) => q = r ∧ t = j.val+1

def arc : Node Q M k → A → Node Q M k → Prop
  | none, _, v => next G G.source k v
  | some (.inl _), _, _ => False
  | some (.inr (q,i,j)), a, v => v = some (.inl false) ∨
      ∃ r, G.Walk q [(i,C.read i a)] r ∧ next G r j.val v

theorem next_rank {q t} {v : Node Q M k} (e : next G q t v) : rank v ≤ t := by
  rcases v with _|(_|⟨r,i,j⟩)
  · exact False.elim e
  · exact Nat.zero_le _
  exact e.2.ge

theorem decreases {v w : Node Q M k} {a : A} (e : arc C G v a w) :
    rank w < rank v := by
  rcases v with _|(_|⟨q,i,j⟩)
  · exact Nat.lt_succ_of_le (next_rank G e)
  · exact False.elim e
  rcases e with rfl|⟨r,_,f⟩
  · exact Nat.succ_pos _
  exact Nat.lt_succ_of_le (next_rank G f)

inductive Run (x : Fin n → A) : Node Q M k → Prop where
  | accept : Run x (some (.inl true))
  | step {v w} : arc C G v (x (address C v)) w → Run x w → Run x v

variable {C G} {x : Fin n → A}
theorem sound {v : Node Q M k} (h : Run C G x v) (q : Q) (t : ℕ)
    (go : next G q t v) :
    ∃ u, G.Walk q u G.sink ∧ Fits (encode C x) u ∧ u.length ≤ t := by
  induction h generalizing q t with
  | accept => exact ⟨[],go,by simp [Fits],Nat.zero_le _⟩
  | @step v w arc₀ e ih =>
    rcases v with _|(_|⟨s,i,j⟩)
    · exact False.elim go
    · exact False.elim arc₀
    obtain ⟨rfl,rfl⟩ := go
    rcases arc₀ with rfl|⟨r,walk,h⟩
    · cases e with
      | step f _ => exact False.elim f
    obtain ⟨u,path,f,l⟩ := ih r j.val h
    refine ⟨_ ,walk.join path, fits_append.mpr ⟨?_,f⟩,by simp [l]⟩
    simp [Fits,encode,address]

theorem complete {u} {q : Q} (path : G.Walk q u G.sink) (f : Fits (encode C x) u)
    (t : ℕ) (bound : t ≤ k) (l : u.length ≤ t) :
    ∃ v : Node Q M k, next G q t v ∧ Run C G x v := by
  induction u generalizing q t with
  | nil => exact ⟨some (.inl true),path,.accept⟩
  | cons a u ih =>
    rcases a with ⟨i,b⟩
    have eq : C.read i (x (C.addr i)) = b := f _ List.mem_cons_self
    subst b
    obtain ⟨r,first,rest⟩ := path.cut 1
    simp only [List.length_cons] at l
    obtain ⟨w,go,h⟩ := ih rest (fun e he ↦ f e (List.mem_cons_of_mem _ he))
      (t-1) (by omega) (by omega)
    let j : Fin k := ⟨t-1,by omega⟩
    exact ⟨some (.inr (q,i,j)),⟨rfl,by change t=t-1+1; omega⟩,
      .step (Or.inr ⟨r,first,go⟩) h⟩

theorem simulation (C : Code M n A) (G : Graph (Fin M) Q) (x : Fin n → A) (k : ℕ) :
    Run (k:=k) C G x none ↔ G.Short k (encode C x) := by
  constructor
  · rintro (_|⟨go,h⟩)
    exact sound h _ _ go
  rintro ⟨u,path,f,l⟩
  obtain ⟨w,go,h⟩ := complete path f k le_rfl l
  exact .step go h

variable (C G)

inductive Live : Node Q M k → Prop where
  | source : Live none
  | step {v w} {a : A} : Live v → arc C G v a w → Live w

theorem trimmed {v : Node Q M k} (l : Live C G v) :
    v = none ∨ ∃ u a, Live C G u ∧ arc C G u a v := by
  cases l with
  | source => exact Or.inl rfl
  | step h e => exact Or.inr ⟨_,_,h,e⟩

theorem halts [Nonempty A] (v : Node Q M k) :
    (¬ ∃ a w, arc C G v a w) ↔ ∃ b : Bool, v = some (.inl b) := by
  obtain ⟨a⟩ := (inferInstance : Nonempty A)
  rcases v with _|(b|⟨q,i,j⟩)
  · exact iff_of_false (fun f ↦ f ⟨a,some (.inl false),trivial⟩) (by simp)
  · exact iff_of_true (by simp [arc]) ⟨b,rfl⟩
  · exact iff_of_false (fun f ↦ f ⟨a,some (.inl false),Or.inl rfl⟩) (by simp)

inductive Path : Node Q M k → ℕ → Prop where
  | stop (v) : Path v 0
  | step {v w a j} : arc C G v a w → Path w j → Path v (j+1)

/-- The bound applies even to inconsistent paths. -/
theorem length_bound {v : Node Q M k} {j : ℕ} (h : Path C G v j) : j ≤ k+1 := by
  have le : j ≤ rank v := by
    induction h with
    | stop => exact Nat.zero_le _
    | step a _ ih => exact Nat.lt_of_le_of_lt ih (decreases C G a)
  apply le.trans
  rcases v with _|(_|⟨q,i,t⟩)
  · exact le_rfl
  · exact Nat.zero_le _
  exact Nat.succ_le_succ t.isLt.le

theorem nodes [Fintype Q] (k : ℕ) :
    Fintype.card {v : Node Q M k // Live C G v} ≤ 3+Fintype.card Q*M*k := by
  apply (Fintype.card_subtype_le _).trans
  simp only [Node,Fintype.card_option,Fintype.card_sum,Fintype.card_bool,Fintype.card_prod,Fintype.card_fin]
  exact le_of_eq (by ring)

/-- Removing nodes unreachable from the source cannot remove a successful run. -/
inductive Restricted (x : Fin n → A) : Node Q M k → Prop where
  | accept : Live C G (some (.inl true)) → Restricted x (some (.inl true))
  | step {v w} : Live C G v → arc C G v (x (address C v)) w → Restricted x w → Restricted x v

theorem restrict {v : Node Q M k} (h : Live C G v) :
    Restricted C G x v ↔ Run C G x v := by
  constructor
  · intro r
    clear h
    induction r with
    | accept => exact .accept
    | step _ a _ ih => exact .step a ih
  intro r
  induction r with
  | accept => exact .accept h
  | step a _ ih => exact .step h a (ih (.step h a))

theorem capped [Fintype Q] (x : Fin n → A) (T : ℕ) :
    Restricted (k:=min T (Fintype.card Q - 1)) C G x none ↔ G.Short T (encode C x) := by
  rw [restrict C G .source,simulation,Time.cap]

end Branching.Program.Symbol
end
