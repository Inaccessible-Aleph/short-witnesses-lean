import PrefixDAG
import QuarticExpansion

/-! Compile a prefix comparison and an exact polynomial fallback into a DAG. -/
namespace Branching.Program.Paper.Example
open TraceBias Family.Formula Witness
open scoped Classical

variable {I : Type}

def check (a : I × Bool) : Instr I :=
  ⟨a.1,fun _ ↦ false,fun z e ↦ (z.1,z.2 && (e == a.2))⟩

def finish (i : I) : Instr I :=
  ⟨i,Prod.snd,fun _ _ ↦ (false,false)⟩

def read (i : I) (f : Bool → Bool → Bool) : Instr I :=
  ⟨i,fun _ ↦ false,fun z e ↦ (z.1,f z.2 e)⟩

def put (t : Term I) : Code I :=
  [read t.2.1 (fun _ e ↦ t.1 && e),
   read t.2.2.1 (fun d e ↦ d && e),
   read t.2.2.2.1 (fun d e ↦ d && e),
   ⟨t.2.2.2.2,fun _ ↦ false,fun z e ↦ (z.1 ^^ (z.2 && e),false)⟩]

def compile (w : Word I) (i : I) (l : List (Term I)) : Code I :=
  w.map check ++ finish i :: l.flatMap put

theorem put_length (l : List (Term I)) : (l.flatMap put).length = 4*l.length := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
    change 4 + _ = _
    omega

theorem program_size (w : Word I) (i : I) (l : List (Term I)) :
    Fintype.card (Node (compile w i l)) ≤ 4*(w.length+4*l.length+2)+1 := by
  apply (capacity _).trans
  rw [compile,List.length_append,List.length_map,List.length_cons,put_length]
  omega

variable (x : Bits I) (b : Bool)

theorem evaluate (l : List (Term I)) (p : Bool) :
    yes b x (l.flatMap put) (p,false) ↔ (p ^^ eval l x) = b := by
  induction l generalizing p with
  | nil => simp [eval,parity,yes]
  | cons t l ih =>
    rw [List.flatMap_cons]
    simp only [put,List.cons_append,List.nil_append,yes,read,Bool.false_eq_true,false_or]
    rw [ih]
    simp only [eval,parity,gate,Bool.xor_assoc]

theorem prefix_eval (w : Word I) (i : I) (l : List (Term I)) (d : Bool) :
    yes b x (compile w i l) (false,d) ↔
      (d = true ∧ Fits x w) ∨ eval l x = b := by
  induction w generalizing d with
  | nil =>
    simp [compile,yes,finish,evaluate,Fits]
  | cons a w ih =>
    change yes b x (check a :: compile w i l) _ ↔ _
    rw [yes]
    change (false = true ∨ yes b x (compile w i l) (false,d && (x a.1 == a.2))) ↔ _
    rw [ih]
    simp [Fits,and_assoc]

theorem computes (w : Word I) (i : I) (l : List (Term I)) :
    (graph (compile w i l) b).Accepts x ↔ Fits x w ∨ eval l x = b := by
  rw [accepts,prefix_eval]
  simp

theorem hit {w : Word I} {i : I} {l : List (Term I)}
    (ok : Fits x w) {c : Code I} (h : compile w i l ∈ c.tails.toFinset) :
    reaches c b x (compile w i l) h (false,true) w.length := by
  induction w with
  | nil =>
    exact ⟨[],.silent (Link.early (finish i) _ h _ rfl) (.empty _),by simp [Fits],by simp⟩
  | cons a w ih =>
    change check a :: compile w i l ∈ c.tails.toFinset at h
    have eq : (check a).step (false,true) (x (check a).index) = (false,true) := by
      simp [check,ok a (by simp)]
    have f : Fits x w := fun u hu ↦ ok u (List.mem_cons_of_mem _ hu)
    apply query (h:=h) (by rfl)
    rw [eq]
    exact ih f (next h)

theorem quick (w : Word I) (i : I) (l : List (Term I)) (ok : Fits x w) :
    (graph (compile w i l) b).Short w.length x :=
  hit x b ok (own (compile w i l))

end Branching.Program.Paper.Example
