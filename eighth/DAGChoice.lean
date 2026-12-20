import JointBounds
import WitnessGraph
import UnitDAG

/- Disjoint union of finite witness DAGs with one silent choice and exit. -/
noncomputable section
namespace Branching.Program.Paper.ChoiceDAG
open TraceBias Witness
open scoped Classical
variable {I K : Type} {Q : I → Type} (G : ∀ i, Graph K (Q i))

abbrev State (Q : I → Type) := Option (Option (Sigma Q))
def tag (i : I) (v : Q i) : State Q := some (some ⟨i,v⟩)

inductive Link : State Q → Option (K × Bool) → State Q → Prop where
  | start (i : I) : Link none none (tag i (G i).source)
  | step (i : I) {v w : Q i} {l} : (G i).edge v l w → Link (tag i v) l (tag i w)
  | stop (i : I) : Link (tag i (G i).sink) none (some none)

def union : Graph K (State Q) := ⟨Link G,none,some none⟩

theorem liftWalk (i : I) {a d : Q i} {w : Word K} (p : (G i).Walk a w d) :
    (union G).Walk (tag i a) w (tag i d) := by
  induction p with
  | empty => exact .empty _
  | silent e _ ih => exact .silent (Link.step i e) ih
  | query e _ ih => exact .query (Link.step i e) ih

theorem full (i : I) {w : Word K} (p : (G i).Walk (G i).source w (G i).sink) :
    (union G).Walk (union G).source w (union G).sink := by
  apply Graph.Walk.silent (Link.start i)
  change (union G).Walk (tag i (G i).source) w (some none)
  simpa only [List.append_nil] using
    (liftWalk G i p).join (Graph.Walk.silent (Link.stop i) (.empty _))

def reaches (x : Bits K) : State Q → Prop
  | none => ∃ i, (G i).Accepts x
  | some none => True
  | some (some ⟨i,v⟩) => ∃ w, (G i).Walk v w (G i).sink ∧ Fits x w

theorem backward {a d : State Q} {w : Word K} (p : (union G).Walk a w d)
    (x : Bits K) (ok : Fits x w) (h : reaches G x d) : reaches G x a := by
  induction p with
  | empty => exact h
  | @silent a t u w e _ ih =>
    have z := ih ok h
    change Link G a none t at e
    cases e with
    | start i => exact ⟨i,z⟩
    | stop i => exact ⟨[],.empty _,by simp [Fits]⟩
    | step i e =>
      obtain ⟨v,q,f⟩ := z
      exact ⟨v,.silent e q,f⟩
  | @query a t u w l e _ ih =>
    have z := ih (fun i hi ↦ ok i (List.mem_cons_of_mem _ hi)) h
    change Link G a (some l) t at e
    cases e with
    | step i e =>
      obtain ⟨v,q,f⟩ := z
      refine ⟨l::v,.query e q,?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl|hj
      · exact ok j (by simp)
      · exact f j hj

theorem correct (x : Bits K) : (union G).Accepts x ↔ ∃ i, (G i).Accepts x := by
  constructor
  · rintro ⟨w,p,f⟩
    exact backward G p x f trivial
  · rintro ⟨i,w,p,f⟩
    exact ⟨w,full G i p,f⟩

theorem short (i : I) {x : Bits K} {t : ℕ} (h : (G i).Short t x) :
    (union G).Short t x := by
  obtain ⟨w,p,f,l⟩ := h
  exact ⟨w,full G i p,f,l⟩

variable [Fintype I]

theorem acyclic (ρ : ∀ i, Q i → ℕ) (dag : ∀ i a l d, (G i).edge a l d → ρ i d < ρ i a) :
    ∃ r : State Q → ℕ, ∀ a l d, (union G).edge a l d → r d < r a := by
  let top := Finset.univ.sup (fun i ↦ ρ i (G i).source)
  let r : State Q → ℕ
    | none => top + 2
    | some none => 0
    | some (some ⟨i,v⟩) => ρ i v + 1
  refine ⟨r,?_⟩
  intro a l d e
  change Link G a l d at e
  cases e with
  | start i =>
    have h : ρ i (G i).source ≤ top :=
      Finset.le_sup (f:=fun j ↦ ρ j (G j).source) (Finset.mem_univ i)
    change ρ i (G i).source + 1 < top + 2
    omega
  | stop i => exact Nat.zero_lt_succ _
  | step i e => exact Nat.succ_lt_succ (dag i _ _ _ e)

theorem capacity [∀ i, Fintype (Q i)] {s : ℕ} (sz : ∀ i, Fintype.card (Q i) ≤ s) :
    Fintype.card (State Q) ≤ Fintype.card I * s + 2 := by
  have b := Finset.sum_le_card_nsmul Finset.univ (fun i ↦ Fintype.card (Q i)) s
    (fun i _ ↦ sz i)
  rw [Finset.card_univ,smul_eq_mul] at b
  unfold State
  rw [Fintype.card_option,Fintype.card_option,Fintype.card_sigma]
  omega

end Branching.Program.Paper.ChoiceDAG
end
