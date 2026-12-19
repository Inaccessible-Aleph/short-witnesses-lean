import PaperHeadTime

/- The output flag adds finite control. When control is empty, inspect
   the output head instead of the unused ordinary marker input. -/
namespace Branching.Program.Paper.Head
variable {p : Code}

def inspectTape (q : PC p) : Tape p :=
  if q.val.isEmpty then out p else selected q

def controller (q : PC p) (off : Bool) (sym : Option Bool) :
    (PC p × Option Bool) × Option Bool :=
  if q.val.isEmpty then ((q, none), some off)
  else (table q off sym, none)

theorem localTransition (w : Input) (q : PC p) (a : Heads p) (b : Option Bool) :
    let r := controller q (decide (a (inspectTape q) ≠ 0)) (w.cell (a (first p)))
    transition w ((q,a),b) = ((r.1.1, shift a (inspectTape q) r.1.2), r.2) := by
  rcases q with ⟨l,hl⟩
  cases l with
  | nil => rfl
  | cons c l => rfl

#check localTransition
#print axioms localTransition
end Branching.Program.Paper.Head
