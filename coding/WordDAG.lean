import LinearBits

/-! Finite unions of partial assignments, with a decreasing natural rank.
    The construction also bounds every accepting path, consistent or not. -/
noncomputable section
namespace Branching.Program.Paper.Encoded.Coding
open Finset Witness TraceBias Real Filter
open scoped Classical Topology

variable {B J : Type}
abbrev State (B J : Type) := Option (Option (B × Finset J))

inductive Link (S : B → Finset J) (v : B → J → Bool) :
    State B J → Option (J × Bool) → State B J → Prop where
  | start (b : B) : Link S v none none (some (some (b,S b)))
  | done (b : B) : Link S v (some (some (b,∅))) none (some none)
  | ask (b : B) (s : Finset J) (j : J) (hj : j ∈ s) :
      Link S v (some (some (b,s))) (some (j,v b j)) (some (some (b,s.erase j)))

variable (S : B → Finset J) (v : B → J → Bool)
def machine : Graph J (State B J) := ⟨Link S v,none,some none⟩

def DAG {V : Type} (G : Graph J V) : Prop :=
  ∃ rank : V → ℕ, ∀ a l b, G.edge a l b → rank b < rank a

theorem acyclic [Fintype J] : DAG (machine S v) := by
  let rank : State B J → ℕ
    | none => Fintype.card J + 2
    | some none => 0
    | some (some (_,s)) => s.card+1
  refine ⟨rank,fun a l b e ↦ ?_⟩
  change Link S v a l b at e
  cases e with
  | start i => exact Nat.succ_lt_succ (Nat.lt_succ_of_le (card_le_univ _))
  | done => exact Nat.zero_lt_succ _
  | ask i s j hj => exact Nat.succ_lt_succ (card_erase_lt_of_mem hj)

def holds (x : Bits J) : State B J → Prop
  | none => ∃ b, ∀ j ∈ S b, x j = v b j
  | some none => True
  | some (some (b,s)) => ∀ j ∈ s, x j = v b j

theorem back (x : Bits J) {a d w} (h : (machine S v).Walk a w d)
    (fit : Fits x w) (ok : holds S v x d) : holds S v x a := by
  induction h with
  | empty => exact ok
  | @silent a t u w e _ ih =>
    have z := ih fit ok
    change Link S v a none t at e
    cases e with
    | start i => exact ⟨i,z⟩
    | done => simp [holds]
  | @query a t u w l e _ ih =>
    have z := ih (fun j hj ↦ fit j (List.mem_cons_of_mem _ hj)) ok
    change Link S v a (some l) t at e
    cases e with
    | ask b s j hj =>
      intro i hi
      by_cases r : i = j
      · subst i; exact fit _ (List.mem_cons_self ..)
      · exact z i (mem_erase.mpr ⟨r,hi⟩)

theorem finish (x : Bits J) (b : B) (s : Finset J) (ok : ∀ j ∈ s, x j = v b j) :
    ∃ w, (machine S v).Walk (some (some (b,s))) w (some none) ∧ Fits x w ∧ w.length = s.card := by
  induction s using Finset.induction_on with
  | empty => exact ⟨[],.silent (Link.done b) (.empty _),by simp [Fits],by simp⟩
  | @insert j s hj ih =>
    obtain ⟨w,path,fit,len⟩ := ih (fun i hi ↦ ok i (mem_insert_of_mem hi))
    refine ⟨(j,v b j)::w,.query (Link.ask b _ j (mem_insert_self ..)) ?_,?_,by simp [len,hj]⟩
    · simpa [hj] using path
    · intro l hl
      rcases List.mem_cons.mp hl with rfl|hh
      · exact ok j (mem_insert_self ..)
      · exact fit _ hh

theorem accepts {T : ℕ} (budget : ∀ b, (S b).card ≤ T) (x : Bits J) :
    (machine S v).Short T x ↔ ∃ b, ∀ j ∈ S b, x j = v b j := by
  constructor
  · rintro ⟨w,path,fit,_⟩
    exact back S v x path fit trivial
  · rintro ⟨b,ok⟩
    obtain ⟨w,path,fit,len⟩ := finish S v x b _ ok
    exact ⟨w,.silent (Link.start b) path,fit,len.le.trans (budget b)⟩

end Branching.Program.Paper.Encoded.Coding
end
