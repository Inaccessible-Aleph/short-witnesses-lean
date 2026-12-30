import FiniteControl

/-! A deterministic multitape Turing machine using only read-only tapes.
Tape 0 holds the word followed by blanks. All other tapes are blank.
The first cell on every tape carries an additional permanent end marker.
The finite transition table inspects the current input symbol and one
end marker. It moves at most one head, leaving all symbols unchanged. -/
namespace Branching.Program.TuringSimulation

abbrev PC (p : Code) := {l : Label // l ∈ labels p}
abbrev Tape (p : Code) := Fin (tapes p)
abbrev Heads (p : Code) := Tape p → ℕ
abbrev Config (p : Code) := PC p × Heads p

variable {p : Code}

theorem finite_control (p : Code) : ∃ qs : List (PC p), ∀ q, q ∈ qs :=
  ⟨(labels p).attach,fun q ↦ List.mem_attach _ q⟩

def first (p : Code) : Tape p := ⟨0,by unfold tapes; omega⟩
def out (p : Code) : Tape p := ⟨1,by unfold tapes; omega⟩
def selected (q : PC p) : Tape p := ⟨addr q.val,room q.property⟩

def Test.eval (mark : Bool) (sym : Option Bool) : Test → Bool
  | .off _ => mark
  | .data => sym.isSome
  | .one => sym.getD false

def flag (mark : Bool) (sym : Option Bool) : Label → Bool
  | .fork g _ _ :: _ | .loop g _ :: _ => g.eval mark sym
  | _ => false

def motion : Label → Option Bool
  | .move _ b :: _ => some b
  | _ => none

def table (q : PC p) (mark : Bool) (sym : Option Bool) : PC p × Option Bool :=
  (⟨jump (flag mark sym q.val) q.val,closed _ q.property⟩,motion q.val)

def shift (s : Heads p) (j : Tape p) : Option Bool → Heads p
  | none => s
  | some b => fun i ↦ if i = j then slide (s j) b else s i

def tick (w : Input) (c : Config p) : Config p :=
  let j := selected c.1
  let v := table c.1 (decide (c.2 j ≠ 0)) (w.cell (c.2 (first p)))
  (v.1,shift c.2 j v.2)

def start (p : Code) : PC p :=
  ⟨[p],List.mem_cons_of_mem _ (entry p [])⟩

def stop (p : Code) : PC p := ⟨[],List.mem_cons_self⟩

theorem halt (w : Input) (s : Heads p) :
    tick w (stop p,s) = (stop p,s) := rfl

def restrict (p : Code) (s : Store) : Heads p := fun i ↦ s i.val

/-- A journey ends in the specified configuration in at most t ordinary
transitions. The finite control membership proof is carried between blocks. -/
def Trip (p : Code) (w : Input) (l : Label) (s : Store) (k : Label) (r : Store) (t : ℕ) :=
  ∀ h : l ∈ labels p, ∃ (g : k ∈ labels p) (j : ℕ), j ≤ t ∧
    (tick (p:=p) w)^[j] (⟨l,h⟩,restrict p s) = (⟨k,g⟩,restrict p r)

variable {w : Input} {l k u : Label} {s r v : Store} {a b : ℕ}

theorem Trip.trans (x : Trip p w l s k r a) (y : Trip p w k r u v b) :
    Trip p w l s u v (a+b) := by
  intro h
  obtain ⟨g,i,hi,e⟩ := x h
  obtain ⟨f,j,hj,d⟩ := y g
  exact ⟨f,j+i,by omega,by rw [Function.iterate_add_apply,e,d]⟩

theorem Trip.mono (x : Trip p w l s k r a) (le : a ≤ b) : Trip p w l s k r b := by
  intro h
  obtain ⟨g,i,hi,e⟩ := x h
  exact ⟨g,i,hi.trans le,e⟩

theorem Trip.unit {z : Bool}
    (fl : flag (decide (s (addr l) ≠ 0)) (w.cell (s 0)) l = z)
    (mv : motion l = none) : Trip p w l s (jump z l) s 1 := by
  intro h
  subst z
  refine ⟨closed _ h,1,le_rfl,?_⟩
  change tick w (⟨l,h⟩,restrict p s) = _
  apply Prod.ext
  · rfl
  · simp only [tick,table,mv,shift]

theorem Trip.move (i : ℕ) (b : Bool) :
    Trip p w (.move i b :: k) s k (put s i (slide (s i) b)) 1 := by
  intro h
  refine ⟨show jump false (.move i b :: k) ∈ labels p from closed false h,1,le_rfl,?_⟩
  change tick w (⟨_,h⟩,restrict p s) = _
  apply Prod.ext
  · rfl
  · funext j
    simp only [tick,table,selected,restrict,motion,shift,addr,put,Fin.ext_iff]

end Branching.Program.TuringSimulation
