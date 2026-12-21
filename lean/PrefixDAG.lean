import WitnessGraph
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Finset.Card

/-! A width-four deterministic acyclic program, with early acceptance.
The remaining instruction list is a suffix of a fixed public list. -/
namespace Branching.Program.Paper.Example
open TraceBias Witness Witness.Graph
open scoped Classical

abbrev Reg := Bool × Bool

structure Instr (I : Type) where
  index : I
  stop : Reg → Bool
  step : Reg → Bool → Reg

variable {I : Type}
abbrev Code (I : Type) := List (Instr I)
abbrev Tail (c : Code I) := ↥(c.tails.toFinset)
abbrev Node (c : Code I) := Option (Tail c × Reg)

variable {c : Code I}

theorem own (c : Code I) : c ∈ c.tails.toFinset := by simp

theorem next {o : Instr I} {s : Code I} (h : o::s ∈ c.tails.toFinset) :
    s ∈ c.tails.toFinset := by
  simp only [List.mem_toFinset,List.mem_tails] at h ⊢
  obtain ⟨l,rfl⟩ := h
  exact ⟨l ++ [o], by simp⟩

inductive Link (c : Code I) (b : Bool) : Node c → Option (I × Bool) → Node c → Prop
  | halt (h : [] ∈ c.tails.toFinset) (z : Reg) (ok : z.1 = b) :
      Link c b (some (⟨[],h⟩,z)) none none
  | early (o : Instr I) (s : Code I) (h : o::s ∈ c.tails.toFinset) (z : Reg)
      (ok : o.stop z = true) :
      Link c b (some (⟨o::s,h⟩,z)) none none
  | test (o : Instr I) (s : Code I) (h : o::s ∈ c.tails.toFinset) (z : Reg)
      (ok : o.stop z = false) (e : Bool) :
      Link c b (some (⟨o::s,h⟩,z)) (some (o.index,e)) (some (⟨s,next h⟩,o.step z e))

noncomputable def graph (c : Code I) (b : Bool) : Graph I (Node c) :=
  ⟨Link c b,some (⟨c,own c⟩,false,true),none⟩

def rank : Node c → ℕ
  | none => 0
  | some (s,_) => s.val.length+1

theorem dag {a d : Node c} {b : Bool} {l : Option (I × Bool)}
    (h : (graph c b).edge a l d) : rank d < rank a := by
  change Link c b a l d at h
  cases h <;> simp [rank]

theorem capacity (c : Code I) : Fintype.card (Node c) ≤ 4*(c.length+1)+1 := by
  rw [Fintype.card_option,Fintype.card_prod,Fintype.card_coe]
  have a := List.toFinset_card_le c.tails
  rw [List.length_tails] at a
  have b : Fintype.card Reg = 4 := by simp [Reg]
  rw [b,mul_comm]
  omega

def yes (b : Bool) (x : Bits I) : Code I → Reg → Prop
  | [],z => z.1 = b
  | o::s,z => o.stop z = true ∨ yes b x s (o.step z (x o.index))

def valid (b : Bool) (x : Bits I) : Node c → Prop
  | none => True
  | some (s,z) => yes b x s.val z

variable {x : Bits I} {b : Bool}

theorem back {a d : Node c} {w : Word I} (p : (graph c b).Walk a w d)
    (ok : Fits x w) (endok : valid b x d) : valid b x a := by
  induction p with
  | empty => exact endok
  | @silent a t u w e _ ih =>
    change Link c b a none t at e
    cases e with
    | halt _ _ h => exact h
    | early _ _ _ _ h => exact Or.inl h
  | @query a t u w l e _ ih =>
    change Link c b a (some l) t at e
    cases e with
    | test o s h z st r =>
      have hr : x o.index = r := ok (o.index,r) (by simp)
      subst r
      exact Or.inr (ih (fun i hi ↦ ok i (List.mem_cons_of_mem _ hi)) endok)

def reaches (c : Code I) (b : Bool) (x : Bits I) (s : Code I)
    (h : s ∈ c.tails.toFinset) (z : Reg) (m : ℕ) :=
  ∃ w, (graph c b).Walk (some (⟨s,h⟩,z)) w none ∧ Fits x w ∧ w.length ≤ m

theorem query {o : Instr I} {s : Code I} {h : o::s ∈ c.tails.toFinset}
    {z : Reg} {m : ℕ} (st : o.stop z = false)
    (after : reaches c b x s (next h) (o.step z (x o.index)) m) :
    reaches c b x (o::s) h z (m+1) := by
  obtain ⟨w,p,f,le⟩ := after
  exact ⟨(o.index,x o.index)::w,.query (Link.test o s h z st _) p,
    by simpa [Fits] using f,Nat.succ_le_succ le⟩

theorem forward (s : Code I) (h : s ∈ c.tails.toFinset) (z : Reg)
    (ok : yes b x s z) : reaches c b x s h z s.length := by
  induction s generalizing z with
  | nil => exact ⟨[],.silent (Link.halt h z ok) (.empty _),by simp [Fits],by simp⟩
  | cons o s ih =>
    cases st : o.stop z with
    | true => exact ⟨[],.silent (Link.early o s h z st) (.empty _),by simp [Fits],by simp⟩
    | false =>
      rw [yes,st] at ok
      exact query st (ih (next h) _ (ok.resolve_left (by decide)))

theorem accepts : (graph c b).Accepts x ↔ yes b x c (false,true) := by
  constructor
  · rintro ⟨w,p,f⟩
    exact back p f (show valid b x (none : Node c) from trivial)
  · intro h
    obtain ⟨w,p,f,_⟩ := forward c (own c) (false,true) h
    exact ⟨w,p,f⟩

end Branching.Program.Paper.Example
