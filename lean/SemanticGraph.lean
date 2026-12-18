import UniformCube

/-!
# Semantic read twice and the first matching words in a graph

We work with arbitrary walks. A word records all its literal queries,
even repeated queries with the same sign. The read bound is required only
on words compatible with a single assignment.
-/
namespace Branching.Program.Information

open TraceBias TraceBias.Cube Certificate Sample Branching.Program.Dyadic
open Witness Witness.Graph
open scoped Classical

variable {K Q : Type} {x y : Bits K} {v : Word K} {i : K}
variable {p a : Nat} {ls : List (Bits K)} {ts : List Q} {q : Q}

noncomputable def uses (v : Word K) (i : K) :=
  Mass.count v (fun z ↦ ind (z.1 = i))

theorem uses_card (v : Word K) (i : K) :
    uses v i = ((v.filter (fun z ↦ decide (z.1 = i))).length : Rat) :=
  (card_filter v (fun z ↦ z.1 = i)).symm

theorem uses_nn (v : Word K) (i : K) : 0 ≤ uses v i :=
  (Mass.count _).nonneg (fun _ ↦ ind_pos _)

theorem used (h : i ∈ support v) : 1 ≤ uses v i := by
  obtain ⟨z,hz,e⟩ := List.mem_map.mp h
  exact on_list v (fun z ↦ z.1 = i) hz e

theorem uses_join (v w : Word K) (i : K) : uses (v++w) i = uses v i + uses w i :=
  count_join v w _

/-- Inconsistent paths are not restricted. -/
def SemanticTwo (G : Graph K Q) : Prop :=
  ∀ x v, G.Walk G.source v G.sink → Fits x v → ∀ i, uses v i ≤ 2

variable (P : Parts K) (G : Graph K Q)

theorem word_budget (ok : G.Legal P) (sem : SemanticTwo G)
    (w : G.Walk G.source v G.sink) (f : Fits x v) : v.length ≤ 2*P.all.length := by
  have a := G.letters P ok w
  have b := count_le v (fun _ ↦ 1)
    (fun z ↦ Mass.count P.all (fun i ↦ ind (z.1 = i)))
    (fun z hz ↦ on_list P.all (fun i ↦ z.1 = i) ((Finite.mem_cross ..).mp (a hz)).1 rfl)
  rw [Mass.commute_count,constant,Rat.mul_one] at b
  have c := count_le P.all (uses v) (fun _ ↦ 2) (fun i _ ↦ sem x v w f i)
  rw [constant] at c
  apply Rat.natCast_le_natCast.mp
  rw [Rat.natCast_mul,Rat.mul_comm]
  exact Rat.le_trans b c

theorem short_walk (ok : G.Legal P) (sem : SemanticTwo G)
    (h : 2*P.all.length ≤ p*a) (e : G.Accepts x) : G.Short (p*a) x := by
  obtain ⟨v,w,f⟩ := e
  exact ⟨v,w,f,Nat.le_trans (word_budget P G ok sem w f) h⟩

/-- The support can be taken directly from the chosen word.
It is enough to stamp the current values on this support. -/
noncomputable def fromBook (book : List (Word K)) : Test K where
  pick x := slot x book
  bound := book.length
  stamp x i := if i ∈ support (first x book) then some (x i) else none

theorem stamped (b : List (Word K)) (x : Bits K) :
    Satisfies ((fromBook b).stamp x) x := by
  intro i e h
  simp [fromBook] at h
  grind

theorem valid_book (b : List (Word K)) (ok : ∀ x ∈ ls, ∃ v ∈ b, Fits x v) :
    (fromBook b).Valid ls := by
  have w (x : Bits K) (hx : x ∈ ls) := first_fits x b (ok x hx)
  refine ⟨fun x hx ↦ (w x hx).2.2,fun x _ ↦ stamped b x,?_,?_⟩
  · intro x hx y hy e
    have eq := same_slot x y b e
    have fit : Fits x (first y b) := eq ▸ (w x hx).2.1
    funext i
    by_cases h : i ∈ support (first y b)
    · obtain ⟨z,hz,hz'⟩ := List.mem_map.mp h
      have a : x i = y i := by rw [←hz',fit _ hz,(w y hy).2.1 _ hz]
      simp [fromBook,eq,a]
    simp [fromBook,eq,h]
  intro x _ y hy h
  apply earlier x y b
  apply transfer (w y hy).2.1
  intro i hi
  apply h i (y i)
  simp [fromBook,hi]

theorem touch_le (b : List (Word K)) (x : Bits K) (i : K) :
    (fromBook b).touch x i ≤ uses (first x b) i := by
  by_cases e : i ∈ support (first x b)
  · simpa [Test.touch,fromBook,e] using used e
  simpa [Test.touch,fromBook,e] using uses_nn (first x b) i

/-- Segment numbers agree with the right-to-left convention of Graph.credit. -/
def indices : Nat → List Nat
  | 0 => []
  | n+1 => (n+1)::indices n

theorem length_indices (n : Nat) : (indices n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [indices,List.length_cons,ih]

theorem index_le {j n : Nat} (h : j ∈ indices n) : j ≤ n := by
  induction n with
  | zero => cases h
  | succ n ih =>
    rcases List.mem_cons.mp h with e|e
    · omega
    have := ih e
    omega

theorem indices_nodup (n : Nat) : (indices n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    rw [indices,List.nodup_cons]
    exact ⟨fun h ↦ by have := index_le h; omega, ih⟩

noncomputable def atStep (a : Nat) : Q → List Q → Nat → Test K
  | _, [], _ => fromBook []
  | q, t::ts, j =>
      if j=ts.length+1 then fromBook (G.book P a q t) else atStep a t ts j

theorem tailStep {t : Q} {j : Nat} (h : j ∈ indices ts.length) :
    atStep P G a q (t::ts) j = atStep P G a t ts j := by
  have n : j ≠ ts.length+1 := by have := index_le h; omega
  rw [atStep,ite_eq_right n]

theorem step_valid (ok : G.Legal P)
    (recOK : ∀ x ∈ ls, G.AtRecord a x q ts) :
    ∀ j ∈ indices ts.length, (atStep P G a q ts j).Valid ls := by
  induction ts generalizing q with
  | nil => simp [indices]
  | cons t ts ih =>
    intro j hj
    rw [List.length_cons,indices] at hj
    simp only [AtRecord] at recOK
    rcases List.mem_cons.mp hj with e|e
    · rw [atStep,ite_eq_left e]
      apply valid_book
      intro x hx
      obtain ⟨v,hv,f⟩ := (recOK x hx).1
      exact ⟨v,(G.book_iff P ok).mpr hv,f⟩
    rw [tailStep P G e]
    exact ih (fun x hx ↦ (recOK x hx).2) _ e

theorem full_walk (ok : G.Legal P) (h : G.AtRecord a x q ts) :
    G.Walk q (G.picked P a (fun _ ↦ true) true x q ts) G.sink ∧
    Fits x (G.picked P a (fun _ ↦ true) true x q ts) := by
  induction ts generalizing q with
  | nil =>
    rw [AtRecord] at h
    subst q
    rw [picked]
    exact ⟨.empty _,by simp [Fits]⟩
  | cons t ts ih =>
    rw [AtRecord] at h
    obtain ⟨v,w,f⟩ := h.1
    have e := first_fits x (G.book P a q t) ⟨v,(G.book_iff P ok).mpr w,f⟩
    have k := (G.book_iff P ok).mp e.1
    have u := ih h.2
    rw [picked,ite_eq_left rfl]
    exact ⟨k.1.join u.1, fits_append.mpr ⟨e.2.1,u.2⟩⟩

theorem test_cost (x : Bits K) (q : Q) (ts : List Q) (a : Nat) (i : K) :
    Mass.count (indices ts.length) (fun j ↦ (atStep P G a q ts j).touch x i) ≤
    uses (G.picked P a (fun _ ↦ true) true x q ts) i := by
  induction ts generalizing q with
  | nil =>
    rw [List.length_nil,indices,Mass.count_nil]
    exact uses_nn _ _
  | cons t ts ih =>
    have e := count_agree (indices ts.length)
      (fun j ↦ (atStep P G a q (t::ts) j).touch x i)
      (fun j ↦ (atStep P G a t ts j).touch x i)
      (fun _ hj ↦ by rw [tailStep P G hj])
    rw [List.length_cons,indices,Mass.count_cons,e,atStep,ite_eq_left rfl,picked,
      ite_eq_left rfl,uses_join]
    have z := touch_le (G.book P a q t) x i
    have b := ih t
    grind

theorem test_reads (ok : G.Legal P) (sem : SemanticTwo G)
    (fixed : ∀ x ∈ ls, G.AtRecord a x G.source ts) :
    Reads (atStep P G a G.source ts) (indices ts.length) ls := by
  intro x hx i
  obtain ⟨w,f⟩ := full_walk P G ok (fixed x hx)
  exact Rat.le_trans (test_cost P G x G.source ts a i) (sem x _ w f i)

noncomputable def shade (blue : List Nat) (i : Nat) := decide (i ∈ blue)

theorem credit_eq (blue : List Nat) (n : Nat) :
    credit (shade blue) true n =
      ((indices n).filter (shade blue)).length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [credit,ih,indices,List.filter_cons]
    split <;> simp <;> omega

theorem blue_cap (blue : List Nat) (n : Nat) :
    credit (shade blue) true n ≤ blue.length := by
  rw [credit_eq]
  have nod : ((indices n).filter (shade blue)).Nodup := (indices_nodup n).filter _
  apply nod.length_le_of_subset
  intro i hi
  exact of_decide_eq_true (List.mem_filter.mp hi).2

theorem same_by_color {rs blue : List Nat}
    (cover : ∀ i ∈ indices ts.length, i ∈ rs ∨ i ∈ blue)
    (h : Agree (atStep P G a q ts) rs y x) :
    G.Same P a (shade blue) x y q ts := by
  have b : ∀ i ∈ indices ts.length, shade blue i = false →
      (atStep P G a q ts i).pick x = (atStep P G a q ts i).pick y := by
    intro i hi col
    have u : i ∉ blue := by simpa [shade] using col
    exact (h i ((cover i hi).resolve_right u)).symm
  clear cover h
  induction ts generalizing q with
  | nil => trivial
  | cons t ts ih =>
    rw [Same]
    rw [List.length_cons,indices] at b
    constructor
    · intro e
      have z := b _ List.mem_cons_self e
      rw [atStep,ite_eq_left rfl] at z
      exact z
    apply ih
    intro i hi col
    have z := b i (List.mem_cons_of_mem _ hi) col
    rw [tailStep P G hi] at z
    exact z

end Branching.Program.Information
