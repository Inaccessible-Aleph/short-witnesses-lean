import PrefixCode

/-! Acyclic register programs for evaluating a selected row. The program counter is
a suffix of a fixed instruction list. The two field registers and the two control
bits are charged in the vertex count. -/
namespace Branching.Program.Paper.Fast
open TraceBias Witness Witness.Graph
open scoped Classical

abbrev Reg (A : Type) := Example.Reg × A × A

structure Instr (I A : Type) where
  index : I
  stop : Reg A → Bool
  step : Reg A → Bool → Reg A

variable {I A : Type}
abbrev Code (I A : Type) := List (Instr I A)
abbrev Tail (c : Code I A) := ↥(c.tails.toFinset)
abbrev Node (c : Code I A) := Option (Tail c × Reg A)

variable {c : Code I A}

theorem own (c : Code I A) : c ∈ c.tails.toFinset := by simp

theorem next {o : Instr I A} {s : Code I A} (h : o::s ∈ c.tails.toFinset) :
    s ∈ c.tails.toFinset := by
  simp only [List.mem_toFinset,List.mem_tails] at h ⊢
  obtain ⟨l,rfl⟩ := h
  exact ⟨l ++ [o], by simp⟩

inductive Link (c : Code I A) (b : Bool) : Node c → Option (I × Bool) → Node c → Prop
  | halt (h : [] ∈ c.tails.toFinset) (z : Reg A) (ok : z.1.1 = b) :
      Link c b (some (⟨[],h⟩,z)) none none
  | early (o : Instr I A) (s : Code I A) (h : o::s ∈ c.tails.toFinset) (z : Reg A)
      (ok : o.stop z = true) :
      Link c b (some (⟨o::s,h⟩,z)) none none
  | test (o : Instr I A) (s : Code I A) (h : o::s ∈ c.tails.toFinset) (z : Reg A)
      (ok : o.stop z = false) (e : Bool) :
      Link c b (some (⟨o::s,h⟩,z)) (some (o.index,e)) (some (⟨s,next h⟩,o.step z e))

variable [Zero A]

noncomputable def graph (c : Code I A) (b : Bool) : Graph I (Node c) :=
  ⟨Link c b,some (⟨c,own c⟩,(false,true),0,0),none⟩

def rank : Node c → ℕ
  | none => 0
  | some (s,_) => s.val.length+1

theorem dag {a d : Node c} {b : Bool} {l : Option (I × Bool)}
    (h : (graph c b).edge a l d) : rank d < rank a := by
  change Link c b a l d at h
  cases h <;> simp [rank]

omit [Zero A] in
theorem capacity [Fintype A] (c : Code I A) :
    Fintype.card (Node c) ≤ (c.length+1)*(4*(Fintype.card A)^2)+1 := by
  rw [Fintype.card_option,Fintype.card_prod,Fintype.card_coe]
  have a := List.toFinset_card_le c.tails
  rw [List.length_tails] at a
  have b : Fintype.card (Reg A) = 4*(Fintype.card A)^2 := by
    simp [Reg,Example.Reg,pow_two]
  rw [b]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ a) _

def yes (b : Bool) (x : Bits I) : Code I A → Reg A → Prop
  | [],z => z.1.1 = b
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

def reaches (c : Code I A) (b : Bool) (x : Bits I) (s : Code I A)
    (h : s ∈ c.tails.toFinset) (z : Reg A) (m : ℕ) :=
  ∃ w, (graph c b).Walk (some (⟨s,h⟩,z)) w none ∧ Fits x w ∧ w.length ≤ m

theorem query {o : Instr I A} {s : Code I A} {h : o::s ∈ c.tails.toFinset}
    {z : Reg A} {m : ℕ} (st : o.stop z = false)
    (after : reaches c b x s (next h) (o.step z (x o.index)) m) :
    reaches c b x (o::s) h z (m+1) := by
  obtain ⟨w,p,f,le⟩ := after
  exact ⟨(o.index,x o.index)::w,.query (Link.test o s h z st _) p,
    by simpa [Fits] using f,Nat.succ_le_succ le⟩

theorem forward (s : Code I A) (h : s ∈ c.tails.toFinset) (z : Reg A)
    (ok : yes b x s z) : reaches c b x s h z s.length := by
  induction s generalizing z with
  | nil => exact ⟨[],.silent (Link.halt h z ok) (.empty _),by simp [Fits],by simp⟩
  | cons o s ih =>
    cases st : o.stop z with
    | true => exact ⟨[],.silent (Link.early o s h z st) (.empty _),by simp [Fits],by simp⟩
    | false =>
      rw [yes,st] at ok
      exact query st (ih (next h) _ (ok.resolve_left (by decide)))

theorem accepts : (graph c b).Accepts x ↔ yes b x c ((false,true),0,0) := by
  constructor
  · rintro ⟨w,p,f⟩
    exact back p f (show valid b x (none : Node c) from trivial)
  · intro h
    obtain ⟨w,p,f,_⟩ := forward c (own c) ((false,true),0,0) h
    exact ⟨w,p,f⟩

def play (x : Bits I) : Code I A → Reg A → Reg A
  | [],s => s
  | o::l,s => play x l (o.step s (x o.index))

def plain (l : Code I A) := ∀ o ∈ l, ∀ s, o.stop s = false

omit [Zero A] in
theorem play_append (l u : Code I A) (s : Reg A) :
    play x (l++u) s = play x u (play x l s) := by
  induction l generalizing s with
  | nil => rfl
  | cons o l ih => simp only [List.cons_append,play,ih]

omit [Zero A] in
theorem pass (l u : Code I A) (s : Reg A) (d : plain l) :
    yes b x (l++u) s ↔ yes b x u (play x l s) := by
  induction l generalizing s with
  | nil => rfl
  | cons o l ih =>
    rw [List.cons_append,yes,d o (by simp),play,ih _ (fun k e ↦ d k (List.mem_cons_of_mem o e))]
    simp

theorem early (l : Code I A) (o : Instr I A) (u : Code I A) (s : Reg A)
    (h : l++o::u ∈ c.tails.toFinset) (d : plain l) (ok : o.stop (play x l s) = true) :
    reaches c b x (l++o::u) h s l.length := by
  induction l generalizing s with
  | nil =>
    exact ⟨[],.silent (Link.early o _ h _ ok) (.empty _),by simp [Fits],by simp⟩
  | cons k l ih =>
    exact query (h:=h) (d k (by simp) s)
      (ih _ (next h) (fun j e ↦ d j (List.mem_cons_of_mem k e)) ok)

def lift (o : Example.Instr I) : Instr I A :=
  ⟨o.index,fun z ↦ o.stop z.1,fun z e ↦ (o.step z.1 e,z.2)⟩

omit [Zero A] in
theorem fallback (u : Example.Code I) (v : Reg A) :
    yes b x (u.map lift) v ↔ Example.yes b x u v.1 := by
  induction u generalizing v with
  | nil => rfl
  | cons o u ih =>
    rw [List.map_cons,yes,Example.yes,ih]
    rfl

end Branching.Program.Paper.Fast
