import TapeEncoding

/-! Finite controller. A list in 'sites' is a single label, never a stack
stored on an input-dependent tape. -/
namespace Branching.Program.TuringSimulation

abbrev Label := List Code

def sites : Code → Label → List Label
  | .seq a b, k => (.seq a b :: k) :: (sites a (b::k) ++ sites b k)
  | .fork g a b, k => (.fork g a b :: k) :: (sites a k ++ sites b k)
  | .loop g a, k => (.loop g a :: k) :: sites a (.loop g a :: k)
  | p, k => [p::k]

theorem entry (p : Code) (k : Label) : p::k ∈ sites p k := by
  cases p <;> simp [sites]

def jump (t : Bool) : Label → Label
  | [] => []
  | .seq a b :: k => a :: b :: k
  | .fork _ a b :: k => (if t then a else b) :: k
  | .loop g a :: k => if t then a :: .loop g a :: k else k
  | _ :: k => k

theorem stays (p : Code) (k l : Label) (t : Bool) (h : l ∈ sites p k) :
    jump t l ∈ sites p k ∨ jump t l = k := by
  induction p generalizing k l with
  | move | skip => simp [sites] at h; subst l; simp [jump]
  | seq a b ha hb =>
    simp only [sites,List.mem_cons,List.mem_append] at h ⊢
    rcases h with rfl|h|h
    · exact Or.inl (Or.inr (Or.inl (entry _ _)))
    · have := entry b k
      rcases ha _ _ h with z|z <;> grind
    · rcases hb _ _ h with z|z <;> grind
  | fork g a b ha hb =>
    simp only [sites,List.mem_cons,List.mem_append] at h ⊢
    rcases h with rfl|h|h
    · cases t
      · exact Or.inl (Or.inr (Or.inr (entry _ _)))
      · exact Or.inl (Or.inr (Or.inl (entry _ _)))
    · rcases ha _ _ h with z|z <;> grind
    · rcases hb _ _ h with z|z <;> grind
  | loop g a ha =>
    simp only [sites,List.mem_cons] at h ⊢
    rcases h with rfl|h
    · cases t
      · exact Or.inr rfl
      · exact Or.inl (Or.inr (entry _ _))
    · rcases ha _ _ h with z|z <;> grind

def labels (p : Code) := [] :: sites p []

theorem closed {p : Code} {l : Label} (t : Bool) (h : l ∈ labels p) :
    jump t l ∈ labels p := by
  simp only [labels,List.mem_cons] at h ⊢
  rcases h with rfl|h
  · exact Or.inl rfl
  exact (stays p [] _ t h).symm

def Test.addr : Test → ℕ
  | .off i => i
  | _ => 0

def addr : Label → ℕ
  | .move i _ :: _ => i
  | .fork g _ _ :: _ | .loop g _ :: _ => g.addr
  | _ => 0

def tapes (p : Code) := ((labels p).map addr).sum + 2

theorem room {p : Code} {l : Label} (h : l ∈ labels p) : addr l < tapes p := by
  have e : ∀ a : ℕ, ∀ u : List ℕ, a ∈ u → a ≤ u.sum := by
    intro a u
    induction u with
    | nil => simp
    | cons b u ih =>
      simp only [List.mem_cons,List.sum_cons]
      rintro (rfl|v)
      · omega
      · have := ih v; omega
  have := e (addr l) ((labels p).map addr) (List.mem_map.mpr ⟨l,h,rfl⟩)
  unfold tapes
  omega

end Branching.Program.TuringSimulation
