import TripleTests

/-!
# Verification of public sample logs

A profile records only which of the public positions were tested in
each segment. Any two inputs with the same profile agree on which
sample positions were missed after choosing the segment colors.
-/
namespace Branching.Program.Three.Probe
open TraceBias TraceBias.Cube Finite Color Tint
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

/-- Only the selected segments need to match. -/
def matchAt (i : Tint) : List Tint → Card → Card → Prop
  | _, [], [] => True
  | cs, u::us, v::vs =>
    (pick i (cs.headD shared) = true → u = v) ∧ matchAt i cs.tail us vs
  | _, _, _ => False

theorem match_all {cs : List Tint} {u v : Card} (ha : matchAt a cs u v)
    (hb : matchAt b cs u v) (hc : matchAt c cs u v) : u = v := by
  induction u generalizing cs v with
  | nil => cases v <;> simp_all [matchAt]
  | cons l u ih =>
    cases v with
    | nil => simp [matchAt] at ha
    | cons r v =>
      rw [matchAt] at ha hb hc
      have e := ih ha.2 hb.2 hc.2
      have m : pick a (cs.headD shared) = true ∨ pick b (cs.headD shared) = true ∨
          pick c (cs.headD shared) = true := by cases cs.headD shared <;> decide
      grind

variable (D : Machine K Q)

theorem aligned (s : List K) (x y : Bits K) (i : Tint) (ns : List Nat)
    (cs : List Tint) (q : Q) (ends : record D x ns cs q = record D y ns cs q)
    (agree : ∀ j ∈ D.reads true x (route i ns cs) q, y j = x j) :
    matchAt i cs (sheet D s ns q x) (sheet D s ns q y) := by
  induction ns generalizing cs q with
  | nil => simp [sheet,profile,logs,matchAt]
  | cons n ns ih =>
    simp only [record, route, Machine.stops, List.cons.injEq] at ends
    simp only [route, Machine.reads] at agree
    simp only [sheet,profile, logs, List.map_cons, matchAt]
    constructor
    · intro hp
      have eq := (D.unroll n q).replay x y (by
        intro j hj
        apply agree
        simp only [hp, ↓reduceIte, List.mem_append]
        exact Or.inl hj)
      rw [eq]
    · rw [← ends.1]
      refine ih cs.tail (D.run x n q) ?_ ?_
      · rw [record, record]
        exact ends.2.trans (by rw [ends.1])
      · intro j hj
        apply agree
        split
        · exact List.mem_append.mpr (Or.inr hj)
        · exact hj

end Branching.Program.Three.Probe
