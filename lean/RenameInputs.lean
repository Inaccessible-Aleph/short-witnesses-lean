import ShortEdges

/-! Transport the deterministic state machine, nondeterministic graph, and uniform
input distribution along an injective renaming of Boolean variables. -/
namespace Branching.Program.Rename

open TraceBias TraceBias.Cube
open Witness Witness.Graph Information
open scoped Classical

variable {I K Q : Type} {f : I → K}

noncomputable def extend (f : I → K) (x : Bits I) : Bits K :=
  fun j ↦ decide (∃ i, f i = j ∧ x i = true)

theorem extend_on (inj : ∀ {i j}, f i = f j → i = j) (x : Bits I) (i : I) :
    extend f x (f i) = x i := by
  have e : (∃ j, f j = f i ∧ x j = true) ↔ x i = true :=
    ⟨fun ⟨j,h,b⟩ ↦ inj h ▸ b, fun h ↦ ⟨i,rfl,h⟩⟩
  simp [extend,e]

theorem extend_off {j : K} (h : ¬ ∃ i, f i = j) (x : Bits I) : extend f x j = false := by
  have e : ¬ ∃ i, f i = j ∧ x i = true := fun ⟨i,a,_⟩ ↦ h ⟨i,a⟩
  simp [extend,e]

theorem extend_restrict (y : Bits K) (s : List I)
    (zero : ∀ j, j ∉ s.map f → y j = false) : extend f (y ∘ f) = y := by
  funext j
  by_cases h : ∃ i, f i = j
  · obtain ⟨i,rfl⟩ := h
    have e : (∃ j, f j = f i ∧ y (f j) = true) ↔ y (f i) = true :=
      ⟨fun ⟨j,h,b⟩ ↦ h ▸ b, fun h ↦ ⟨i,rfl,h⟩⟩
    simp [extend,e]
  · rw [extend_off h,zero j]
    exact fun a ↦ h (let ⟨i,_,b⟩ := List.mem_map.mp a; ⟨i,b⟩)

theorem extend_turn (inj : ∀ {i j}, f i = f j → i = j) (i : I) (b : Bool) (x : Bits I) :
    turn (f i) b (extend f x) = extend f (turn i b x) := by
  cases b
  · rfl
  · funext j
    by_cases h : ∃ a, f a = j
    · obtain ⟨a,rfl⟩ := h
      have e : f a = f i ↔ a = i := ⟨inj,congrArg f⟩
      simp [turn,Cube.flip,e,extend_on inj]
    · have ne : j ≠ f i := fun e ↦ h ⟨i,e.symm⟩
      simp [turn,Cube.flip,ne,extend_off h]

theorem law_map (inj : ∀ {i j}, f i = f j → i = j) (s : List I) (g : Bits K → Rat) :
    law (s.map f) g = law s (fun x ↦ g (extend f x)) := by
  induction s generalizing g with
  | nil =>
    have e : extend f (fun _ ↦ false) = (fun _ ↦ false) := by
      funext j
      simp [extend]
    change (coin fun _ ↦ g (fun _ ↦ false)) = (coin fun _ ↦ g (extend f (fun _ ↦ false)))
    rw [e]
  | cons i s ih =>
    rw [List.map_cons,law_cons,law_cons]
    apply coin.congr
    intro b
    rw [ih]
    simp only [extend_turn inj]

def machine (f : I → K) (A : Machine I Q) : Machine K Q where
  entry := A.entry
  ask q := (A.ask q).map fun u ↦ (f u.1, u.2)
  report := A.report

theorem machine_step (f : I → K) (A : Machine I Q) (y : Bits K) (q : Q) :
    (machine f A).step y q = A.step (y ∘ f) q := by
  cases h : A.ask q <;> simp [Machine.step,machine,h]

theorem machine_run (f : I → K) (A : Machine I Q) (y : Bits K) (t : Nat) (q : Q) :
    (machine f A).run y t q = A.run (y ∘ f) t q := by
  induction t generalizing q with
  | zero => rfl
  | succ t ih => rw [Machine.run,Machine.run,machine_step,ih]

noncomputable def accuracy (s : List I) (F : Bits I → Bool) (A : Machine I Q) (T : Nat) : Rat :=
  law s fun x ↦ if A.report (A.run x T A.entry) = F x then 1 else 0

open Lean.Grind in
theorem machine_success [Field K] (inj : ∀ {i j}, f i = f j → i = j) (P : Parts K)
    (s : List I) (hp : P.all = s.map f) (m T : Nat) (A : Machine I Q) :
    Dyadic.success (machine f A) P m T =
      accuracy s (fun x ↦ P.output m (extend f x)) A T := by
  unfold Dyadic.success Finite.answer accuracy
  rw [hp,law_map inj]
  apply (law s).congr
  intro x
  have e : extend f x ∘ f = x := funext (extend_on inj x)
  rw [machine_run,e]
  rfl

def letter (f : I → K) (e : I × Bool) : K × Bool := (f e.1,e.2)

def graph (f : I → K) (G : Graph I Q) : Graph K Q where
  source := G.source
  sink := G.sink
  edge q e t := ∃ a, G.edge q a t ∧ e = a.map (letter f)

def relabel (f : I → K) (e : Edge I Q) : Edge K Q :=
  (e.1,e.2.1.map (letter f),e.2.2)

theorem graph_edges (f : I → K) (G : Graph I Q) (es : List (Edge I Q))
    (cover : ∀ q e t, G.edge q e t → (q,e,t) ∈ es) :
    ∀ q e t, (graph f G).edge q e t → (q,e,t) ∈ es.map (relabel f) := by
  rintro q e t ⟨a,h,rfl⟩
  exact List.mem_map.mpr ⟨(q,a,t),cover _ _ _ h,rfl⟩

theorem graph_legal (G : Graph I Q) (P : Parts K) (h : ∀ i, f i ∈ P.all) :
    (graph f G).Legal P := by
  rintro q t j b ⟨a,_,e⟩
  cases a with
  | none => contradiction
  | some l =>
    obtain ⟨rfl,_⟩ := Prod.mk.inj (Option.some.inj e)
    exact h _

theorem graph_walk (f : I → K) {G : Graph I Q} {q t : Q} {w : Word I}
    (h : G.Walk q w t) : (graph f G).Walk q (w.map (letter f)) t := by
  induction h with
  | empty => exact .empty _
  | silent a _ ih => exact .silent ⟨none,a,rfl⟩ ih
  | query a _ ih => exact .query ⟨some _,a,rfl⟩ ih

theorem graph_back {G : Graph I Q} {q t : Q} {w : Word K}
    (h : (graph f G).Walk q w t) :
    ∃ v, G.Walk q v t ∧ w = v.map (letter f) := by
  induction h with
  | empty => exact ⟨[],.empty _,rfl⟩
  | silent a _ ih =>
    obtain ⟨v,h,rfl⟩ := ih
    obtain ⟨e,z,r⟩ := a
    cases e with
    | none => exact ⟨v,.silent z h,rfl⟩
    | some => contradiction
  | query a _ ih =>
    obtain ⟨v,h,rfl⟩ := ih
    obtain ⟨e,z,r⟩ := a
    cases e with
    | none => contradiction
    | some l =>
      have eq := Option.some.inj r
      exact ⟨l::v,.query z h,by rw [eq]; rfl⟩

theorem graph_fits (f : I → K) (y : Bits K) (v : Word I) :
    Fits y (v.map (letter f)) ↔ Fits (y ∘ f) v := by
  constructor
  · intro h p hp
    exact h (letter f p) (List.mem_map.mpr ⟨p,hp,rfl⟩)
  · intro h p hp
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
    exact h a ha

theorem graph_accepts (f : I → K) (G : Graph I Q) (y : Bits K) :
    (graph f G).Accepts y ↔ G.Accepts (y ∘ f) := by
  constructor
  · rintro ⟨w,h,g⟩
    obtain ⟨v,k,rfl⟩ := graph_back h
    exact ⟨v,k,(graph_fits f y _).mp g⟩
  · rintro ⟨v,h,g⟩
    exact ⟨_,graph_walk f h,(graph_fits f y _).mpr g⟩

theorem graph_short (f : I → K) (G : Graph I Q) (y : Bits K) (t : Nat) :
    (graph f G).Short t y ↔ G.Short t (y ∘ f) := by
  constructor
  · rintro ⟨w,h,g,l⟩
    obtain ⟨v,k,rfl⟩ := graph_back h
    exact ⟨v,k,(graph_fits f y _).mp g,by simpa using l⟩
  · rintro ⟨v,h,g,l⟩
    exact ⟨_,graph_walk f h,(graph_fits f y _).mpr g,by simpa using l⟩

end Branching.Program.Rename
