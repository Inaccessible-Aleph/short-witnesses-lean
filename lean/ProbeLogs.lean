import TripleRate
import FiniteMachine

/-!
# Verification of public sample logs

A profile records only which of the public positions were tested in
each segment. Any two inputs with the same profile agree on which
sample positions were missed after choosing the segment colors.
-/
namespace Branching.Program.Three.Probe
open TraceBias TraceBias.Cube Finite Color
open scoped Classical

variable {K Q X : Type}

abbrev Card := List (List Bool)

noncomputable def note (s l : List K) := s.map fun i ↦ decide (i ∈ l)

noncomputable def profile (s : List K) (ls : List (List K)) : Card :=
  ls.map (note s)

theorem note_at (s l l' : List K) (h : note s l = note s l') {i : K} (hi : i ∈ s) :
    i ∈ l ↔ i ∈ l' := by
  induction s with
  | nil => contradiction
  | cons a s ih =>
    simp only [note,List.map_cons,List.cons.injEq] at h
    rcases List.mem_cons.mp hi with rfl | ht
    · simpa only [decide_eq_decide] using h.1
    · exact ih h.2 ht

theorem same_seen (s : List K) {ls rs : List (List K)}
    (h : profile s ls = profile s rs) (b : Bool) (cs : List Bool) {i : K} (hi : i ∈ s) :
    i ∈ seen b ls cs ↔ i ∈ seen b rs cs := by
  induction ls generalizing rs cs with
  | nil => cases rs <;> simp_all [profile]
  | cons l ls ih =>
    cases rs with
    | nil => simp [profile] at h
    | cons r rs =>
      simp only [profile,List.map_cons,List.cons.injEq] at h
      have a := note_at s l r h.1 hi
      have t := ih h.2 cs.tail
      simp only [seen]
      split <;> (try simp only [List.mem_append]) <;> grind

noncomputable def sheet (D : Machine K Q) (s : List K) (ns : List Nat)
    (q : Q) (x : Bits K) := profile s (logs D x ns q)

theorem words_cover (xs ys : List X) (h : ∀ i ∈ ys, i ∈ xs) :
    ys ∈ words xs ys.length := by
  induction ys with
  | nil => simp [words]
  | cons y ys ih =>
    rw [List.length_cons, words]
    exact List.mem_map.mpr ⟨(y,ys),(mem_cross ..).mpr
      ⟨h y (List.mem_cons_self ..), ih (fun i hi ↦ h i (List.mem_cons_of_mem _ hi))⟩, rfl⟩

def cards (n p : Nat) := words (words [false,true] n) p

theorem cards_length (n p : Nat) : (cards n p).length = 2^(n*p) := by
  rw [cards,words_length,words_length,Nat.pow_mul]
  rfl

theorem sheet_mem (D : Machine K Q) (s : List K) (ns : List Nat) (q : Q) (x : Bits K) :
    sheet D s ns q x ∈ cards s.length ns.length := by
  have a : (sheet D s ns q x).length = ns.length := by
    rw [sheet,profile,List.length_map,log_size]
  rw [cards, ← a]
  apply words_cover
  intro i hi
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp hi
  have t := words_mem [false,true] (fun i ↦ by cases i <;> simp) (note s l)
  rw [note,List.length_map] at t
  exact t

variable (D : Machine K Q)

end Branching.Program.Three.Probe
