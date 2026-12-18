import TripleTests
import ProbeTrade

/-!
# Distinguishing the output from a fresh fair bit given a machine state

Change only the final output table. The best table chooses the majority
of the function in each state. The resulting correlation dominates
every bounded real-valued readout represented here by rational weights.
-/
namespace Branching.Program.Readout
open TraceBias TraceBias.Cube Finite Family Three
open scoped Classical
variable {Q : Type} {N : Nat} (A : Machine (Fin N) Q) (f : Boolean N) (T : Nat)

def setReport (r : Q → Bool) : Machine (Fin N) Q := ⟨A.entry,A.ask,r⟩

theorem same_run (r : Q → Bool) (x : Bits (Fin N)) (t : Nat) (q : Q) :
    (setReport A r).run x t q = A.run x t q := by
  induction t generalizing q with
  | zero => rfl
  | succ t ih => rw [Machine.run,Machine.run,ih]; rfl

noncomputable def watch (g : Q → Rat) :=
  law (List.finRange N) fun x ↦ g (A.run x T A.entry) * Polar.sign (f x)

theorem watch_report (r : Q → Bool) :
    watch A f T (fun q ↦ Polar.sign (r q)) = 2*successRate (setReport A r) f T-1 := by
  unfold watch successRate Rename.accuracy
  simp only [same_run,sign_agree,Mass.sub,Mass.scale,(law_avg _).one]
  rfl

noncomputable def advantage (q : Q) :=
  law (List.finRange N) fun x ↦ if q = A.run x T A.entry then Polar.sign (f x) else 0

def magnitude (a : Rat) := if a < 0 then -a else a

noncomputable def best (q : Q) := decide (advantage A f T q < 0)

noncomputable def stateBias (qs : List Q) :=
  Mass.count (uniqueList qs) fun q ↦ magnitude (advantage A f T q)

theorem by_state (qs : List Q) (cover : ∀ q, q ∈ qs) (g : Q → Rat) :
    watch A f T g = Mass.count (uniqueList qs) (fun q ↦ g q * advantage A f T q) := by
  let F := fun (x : Bits (Fin N)) (q : Q) ↦
    if q = A.run x T A.entry then g (A.run x T A.entry) * Polar.sign (f x) else 0
  have h (x : Bits (Fin N)) : Mass.count (uniqueList qs) (F x) =
      g (A.run x T A.entry) * Polar.sign (f x) :=
    Control.count_one _ _ _ ((unique_mem ..).mpr (cover _)) (unique_data _).1
  have eq : watch A f T g = (law (List.finRange N) fun x ↦ Mass.count (uniqueList qs) (F x)) :=
    (law _).congr fun x ↦ (h x).symm
  rw [eq,Mass.commute_count]
  apply Mass.congr
  intro q
  rw [advantage, ← Mass.scale]
  apply Mass.congr
  intro x
  unfold F
  split <;> grind

theorem optimal (qs : List Q) (cover : ∀ q, q ∈ qs) :
    stateBias A f T qs = 2*successRate (setReport A (best A f T)) f T-1 := by
  rw [← watch_report,by_state A f T qs cover]
  apply Mass.congr
  intro q
  unfold magnitude best Polar.sign
  split <;> simp_all only [decide_true,decide_false,Bool.false_eq_true,↓reduceIte] <;> grind

theorem scalar (a b : Rat) (h : -1 ≤ a ∧ a ≤ 1) :
    a*b ≤ magnitude b := by
  unfold magnitude
  split
  · have := Rat.mul_le_mul_of_nonneg_right h.1 (show 0 ≤ -b by grind)
    grind
  · have := Rat.mul_le_mul_of_nonneg_right h.2 (show 0 ≤ b by grind)
    grind

theorem bounded (qs : List Q) (cover : ∀ q, q ∈ qs) (g : Q → Rat)
    (unit : ∀ q, -1 ≤ g q ∧ g q ≤ 1) :
    -stateBias A f T qs ≤ watch A f T g ∧ watch A f T g ≤ stateBias A f T qs := by
  rw [by_state A f T qs cover]
  unfold stateBias
  constructor
  · have a := (Mass.count (uniqueList qs)).mono
      (fun q ↦ (-1)*(g q * advantage A f T q))
      (fun q ↦ magnitude (advantage A f T q)) (fun q ↦ by
        rw [← Rat.mul_assoc]
        apply scalar
        have := unit q
        grind)
    rw [Mass.scale] at a
    grind
  · exact Mass.mono _ _ _ (fun q ↦ scalar _ _ (unit q))

noncomputable def fast (T : Nat) := law (List.finRange N) fun x ↦
  if A.ask (A.run x T A.entry) = none then 1 else 0

noncomputable def haltedSignal (q : Q) :=
  if A.ask q = none then Polar.sign (A.report q) else 0

theorem filter (qs : List Q) (cover : ∀ q, q ∈ qs) :
    -stateBias A f T qs ≤ watch A f T (haltedSignal A) ∧
      watch A f T (haltedSignal A) ≤ stateBias A f T qs := by
  apply bounded A f T qs cover
  intro q
  unfold haltedSignal
  split
  · cases A.report q <;> decide +kernel
  · decide

theorem fast_le (qs : List Q) (cover : ∀ q, q ∈ qs)
    (truth : ∀ x, A.ask (A.run x T A.entry) = none → A.report (A.run x T A.entry) = f x) :
    fast A T ≤ stateBias A f T qs := by
  have h : fast A T = watch A f T (haltedSignal A) := by
    apply Mass.congr
    intro x
    unfold haltedSignal
    split
    · rename_i hx
      rw [truth x hx]
      cases f x <;> decide +kernel
    · grind
  rw [h]
  exact (filter A f T qs cover).2

end Branching.Program.Readout

namespace Branching.Program.Three
open TraceBias Family Branching.Program.Dyadic Readout
variable {N S T k B : Nat} {Q : Type} {f : Boolean N}

theorem AdditiveTrade.observe (tr : AdditiveTrade f) (hn : 4 ≤ N.log2) (hb : 0 < B)
    (h : 2^(196*k+975)*(k+1)*(S+B) ≤ side N*width N)
    (A : Machine (Fin N) Q) (qs : List Q) (all : ∀ q, q ∈ qs) (size : qs.length ≤ 2^S)
    (time : T ≤ k*(side N * side N)) :
    stateBias A f T qs ≤ 8*tiny B := by
  rw [optimal A f T qs all]
  exact (tr hn hb h _ qs all size time).2

theorem AdditiveTrade.fast (tr : AdditiveTrade f) (hn : 4 ≤ N.log2) (hb : 0 < B)
    (h : 2^(196*k+975)*(k+1)*(S+B) ≤ side N*width N)
    (A : Machine (Fin N) Q) (qs : List Q) (all : ∀ q, q ∈ qs) (size : qs.length ≤ 2^S)
    (time : T ≤ k*(side N * side N))
    (truth : ∀ x, A.ask (A.run x T A.entry) = none → A.report (A.run x T A.entry) = f x) :
    Readout.fast A T ≤ 8*tiny B := by
  have h₁ := fast_le A f T qs all truth
  have h₂ := tr.observe hn hb h A qs all size time
  grind

end Branching.Program.Three
