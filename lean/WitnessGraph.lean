import WitnessPaths
import FiniteMachine

/-!
# Nondeterministic graphs, ordered certificates and arbitrary segment colors

Edges carry either a literal or no label. A walk records just its word of
literals. The proof works for all finite accepting walks, hence also for
paths in a directed acyclic graph. Empty pieces and repeated tests are allowed.
-/
namespace Branching.Program.Witness

open TraceBias TraceBias.Cube Sample
open scoped Classical

variable {K Q : Type} {m w p a : Nat}

/-- No restriction on the number of outgoing edges or accepting witnesses. -/
structure Graph (K Q : Type) where
  edge : Q → Option (K × Bool) → Q → Prop
  source : Q
  sink : Q

namespace Graph

variable (G : Graph K Q)

inductive Walk : Q → Word K → Q → Prop where
  | empty (q : Q) : Walk q [] q
  | silent {q t u : Q} {v : Word K} :
      G.edge q none t → Walk t v u → Walk q v u
  | query {q t u : Q} {v : Word K} {l : K × Bool} :
      G.edge q (some l) t → Walk t v u → Walk q (l :: v) u

def Accepts (x : Bits K) : Prop :=
  ∃ v, G.Walk G.source v G.sink ∧ Fits x v

def Short (n : Nat) (x : Bits K) : Prop :=
  ∃ v, G.Walk G.source v G.sink ∧ Fits x v ∧ v.length ≤ n

def Piece (a : Nat) (q t : Q) (v : Word K) : Prop :=
  G.Walk q v t ∧ v.length ≤ a

/-- The list contains the successive endpoints, including the last one. -/
def AtRecord (a : Nat) (x : Bits K) : Q → List Q → Prop
  | q, [] => q = G.sink
  | q, t::ts => (∃ v, G.Piece a q t v ∧ Fits x v) ∧ AtRecord a x t ts

variable {G} {q t u : Q} {v z : Word K}

theorem Walk.join (h : G.Walk q v t) (k : G.Walk t z u) : G.Walk q (v ++ z) u := by
  induction h with
  | empty => exact k
  | silent e _ ih => exact .silent e (ih k)
  | query e _ ih => exact .query e (ih k)

theorem Walk.cut (h : G.Walk q v t) (a : Nat) :
    ∃ r, G.Walk q (v.take a) r ∧ G.Walk r (v.drop a) t := by
  induction h generalizing a with
  | empty q => exact ⟨q, by simp; exact .empty _, by simp; exact .empty _⟩
  | silent e _ ih =>
    obtain ⟨r,h₁,h₂⟩ := ih a
    exact ⟨r,.silent e h₁,h₂⟩
  | @query q r t v l e h ih =>
    cases a with
    | zero => exact ⟨q,.empty _,.query e h⟩
    | succ a =>
      obtain ⟨s,h₁,h₂⟩ := ih a
      exact ⟨s,.query e h₁,h₂⟩

theorem Walk.segment {x : Bits K} (h : G.Walk q v G.sink) (f : Fits x v)
    (pos : 0 < p) (len : v.length ≤ p * a) :
    ∃ ts, ts.length = p ∧ G.AtRecord a x q ts := by
  induction p generalizing q v with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      exact ⟨[G.sink],rfl,⟨⟨v,⟨h,by simpa using len⟩,f⟩,rfl⟩⟩
    | succ n =>
      obtain ⟨r,v₁,v₂⟩ := h.cut a
      have f' : Fits x (v.take a ++ v.drop a) := by simpa using f
      have ok := fits_append.mp f'
      rw [Nat.succ_mul] at len
      have t : (v.drop a).length ≤ (n+1)*a := by rw [List.length_drop]; omega
      obtain ⟨ts,k,tb⟩ := ih v₂ ok.2 (by omega) t
      exact ⟨r::ts,by simp [k],⟨⟨_,⟨v₁,by rw [List.length_take]; omega⟩,ok.1⟩,tb⟩⟩

theorem endpoints (qs : List Q) (all : ∀ r, r ∈ qs) (pos : 0 < p)
    {x : Bits K} (h : G.Short (p*a) x) :
    ∃ ts ∈ Finite.words qs p, G.AtRecord a x G.source ts := by
  obtain ⟨v,walk,f,len⟩ := h
  obtain ⟨ts,k,rec'⟩ := walk.segment f pos len
  exact ⟨ts,by rw [← k]; exact Finite.words_mem qs all _,rec'⟩

variable (G) (P : Parts K)

/-- Every test is on the input tape. The field may contain extra points. -/
def Legal : Prop := ∀ q t i b, G.edge q (some (i,b)) t → i ∈ P.all

def alphabet := Finite.cross P.all [false,true]

theorem letters (ok : G.Legal P) (h : G.Walk q v t) :
    v ⊆ alphabet P := by
  induction h with
  | empty => simp
  | silent _ _ ih => exact ih
  | @query q r t v l e _ ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | m
    · exact (Finite.mem_cross ..).mpr ⟨ok q r _ _ e,by cases p.2 <;> simp⟩
    · exact ih m

theorem available {X : Type} {xs u : List X} (h : u ⊆ xs) :
    u ∈ Finite.words xs u.length := by
  induction u with
  | nil => simp [Finite.words]
  | cons x u ih =>
    rw [List.length_cons,Finite.words]
    exact List.mem_map.mpr ⟨(x,u),(Finite.mem_cross ..).mpr
      ⟨h (by simp), ih (fun _ k ↦ h (List.mem_cons_of_mem x k))⟩,rfl⟩

/-- It is enough to list words. Distinct paths with the same literals
have identical matching sets and the same endpoints. -/
noncomputable def book (a : Nat) (q t : Q) : List (Word K) :=
  ((List.range (a+1)).flatMap (Finite.words (alphabet P))).filter
    (fun v ↦ decide (G.Piece a q t v))

theorem book_iff (ok : G.Legal P) :
    v ∈ G.book P a q t ↔ G.Piece a q t v := by
  rw [book,List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right,fun h ↦ ⟨List.mem_flatMap.mpr ⟨_,List.mem_range.mpr
    (Nat.lt_succ_of_le h.2),available (G.letters P ok h.1)⟩,h⟩⟩

noncomputable def first (x : Bits K) : List (Word K) → Word K
  | [] => []
  | u::us => if Fits x u then u else first x us

noncomputable def slot (x : Bits K) : List (Word K) → Nat
  | [] => 0
  | u::us => if Fits x u then 0 else slot x us + 1

theorem first_fits (x : Bits K) (ls : List (Word K)) (h : ∃ v ∈ ls, Fits x v) :
    first x ls ∈ ls ∧ Fits x (first x ls) ∧ slot x ls < ls.length := by
  induction ls with
  | nil => simp at h
  | cons u us ih =>
    by_cases hu : Fits x u
    · simp [first,slot,hu]
    obtain ⟨v,hv,k⟩ := h
    have ht := ih ⟨v,(List.mem_cons.mp hv).resolve_left (fun e ↦ hu (e ▸ k)),k⟩
    simp [first,slot,hu,ht.1,ht.2.1,ht.2.2]

/-- Ordered certificates. Matching the selected word for y at x implies
that x is assigned a slot no later than y's. -/
theorem earlier (x y : Bits K) (ls : List (Word K)) (k : Fits x (first y ls)) :
    slot x ls ≤ slot y ls := by
  induction ls with
  | nil => simp [slot]
  | cons u us ih =>
    by_cases b : Fits y u
    · simp only [first,b,↓reduceIte] at k
      simp [slot,b,k]
    by_cases a : Fits x u
    · simp [slot,a]
    simp only [first,b,↓reduceIte] at k
    simpa [slot,a,b] using ih k

theorem same_slot (x y : Bits K) (ls : List (Word K)) (h : slot x ls = slot y ls) :
    first x ls = first y ls := by
  induction ls with
  | nil => rfl
  | cons u us ih =>
    by_cases a : Fits x u <;> by_cases b : Fits y u <;>
      simp [first,slot,a,b] at h ⊢
    exact ih h

/-- Number one starts at the right, so removing the first piece preserves
the colors of the remaining pieces. A true color is blue. -/
def credit (χ : Nat → Bool) (c : Bool) : Nat → Nat
  | 0 => 0
  | n+1 => (if χ (n+1) = c then 1 else 0) + credit χ c n

def Family (a : Nat) (χ : Nat → Bool) (c : Bool) : Q → List Q → Word K → Prop
  | q, [],v => q = G.sink ∧ v = []
  | q, t::ts,v =>
    if χ (ts.length+1) = c then
      ∃ r z, G.Piece a q t r ∧ v = r ++ z ∧ Family a χ c t ts z
    else Family a χ c t ts v

theorem assemble (x : Bits K) (χ : Nat → Bool) (ts : List Q)
    (hv : G.Family a χ false q ts v) (hz : G.Family a χ true q ts z)
    (fv : Fits x v) (fz : Fits x z) :
    ∃ u, G.Walk q u G.sink ∧ Fits x u := by
  induction ts generalizing q v z with
  | nil =>
    rw [Family] at hv
    exact ⟨[],hv.1 ▸ Walk.empty _, by simp [Fits]⟩
  | cons t ts ih =>
    cases b : χ (ts.length+1) <;> simp only [Family,b,Bool.true_eq_false,Bool.false_eq_true,
      ↓reduceIte] at hv hz
    · obtain ⟨r,y,p,rfl,g⟩ := hv
      obtain ⟨fr,fy⟩ := fits_append.mp fv
      obtain ⟨u,k,fu⟩ := ih g hz fy fz
      exact ⟨_,p.1.join k,fits_append.mpr ⟨fr,fu⟩⟩
    · obtain ⟨r,y,p,rfl,g⟩ := hz
      obtain ⟨fr,fy⟩ := fits_append.mp fz
      obtain ⟨u,k,fu⟩ := ih hv g fv fy
      exact ⟨_,p.1.join k,fits_append.mpr ⟨fr,fu⟩⟩

noncomputable def picked (a : Nat) (χ : Nat → Bool) (c : Bool) (x : Bits K) :
    Q → List Q → Word K
  | _, [] => []
  | q, t::ts =>
    if χ (ts.length+1) = c then
      first x (G.book P a q t) ++ picked a χ c x t ts
    else picked a χ c x t ts

variable {x y : Bits K} {ts : List Q}

theorem choose (ok : G.Legal P) (χ : Nat → Bool) (c : Bool)
    (h : G.AtRecord a x q ts) :
    G.Family a χ c q ts (G.picked P a χ c x q ts) ∧
      Fits x (G.picked P a χ c x q ts) ∧
      (G.picked P a χ c x q ts).length ≤ credit χ c ts.length * a := by
  induction ts generalizing q with
  | nil =>
    rw [AtRecord] at h
    simp [Family,picked,h,Fits]
  | cons t ts ih =>
    rw [AtRecord] at h
    obtain ⟨v,hv,kv⟩ := h.1
    have k := ih h.2
    have z := first_fits x (G.book P a q t) ⟨v,(G.book_iff P ok).mpr hv,kv⟩
    have v₁ := (G.book_iff P ok).mp z.1
    by_cases b : χ (ts.length+1) = c
    · simp only [Family,picked,b,↓reduceIte, List.length_cons,List.length_append,credit,
        Nat.add_mul,Nat.one_mul]
      exact ⟨⟨_,_,v₁,rfl,k.1⟩,fits_append.mpr ⟨z.2.1,k.2.1⟩,Nat.add_le_add v₁.2 k.2.2⟩
    · simpa [Family,picked,b,credit] using k

/-- The red and blue choices are made with exactly the same local order. -/
noncomputable def split (ok : G.Legal P) (a : Nat) (χ : Nat → Bool)
    (ts : List Q) (Ω : Bits K → Prop) (fixed : ∀ x, Ω x → G.AtRecord a x G.source ts) :
    Split K where
  accepts := G.Accepts
  red := G.Family a χ false G.source ts
  blue := G.Family a χ true G.source ts
  splice := fun _ _ x ↦ G.assemble x χ ts
  Ω := Ω
  chooseR := fun x ↦ G.picked P a χ false x G.source ts
  chooseB := fun x ↦ G.picked P a χ true x G.source ts
  actual x hx := by
    have r := G.choose P ok χ false (fixed x hx)
    have b := G.choose P ok χ true (fixed x hx)
    exact ⟨r.1,r.2.1,b.1,b.2.1⟩

theorem complement (xs l : List K) (nd : xs.Nodup) :
    xs.length ≤ (Parts.free xs l).length + l.length := by
  have h := Color.divide xs l (fun _ ↦ 1)
  simp only [Color.size_const,Rat.mul_one,← Rat.natCast_add] at h
  have k := Rat.natCast_le_natCast.mp (show (xs.length : Rat) ≤ (((Parts.free xs l).length + (Color.inside xs l).length : Nat) : Rat) by rw [h]; exact Rat.le_refl)
  have b := Color.inside_bound xs l nd
  omega

theorem enough (ok : G.Legal P) (χ : Nat → Bool) (Ω : Bits K → Prop)
    (fixed : ∀ x, Ω x → G.AtRecord a x G.source ts) (L : Sizes P)
    (hy : L.y + credit χ true ts.length * a ≤ P.y.length)
    (hz : L.z + credit χ true ts.length * a ≤ P.z.length) :
    (G.split P ok a χ ts Ω fixed).Enough P L := by
  intro x hx
  let u := G.picked P a χ true x G.source ts
  have h : (support u).length ≤ credit χ true ts.length * a := by
    rw [support,List.length_map]
    exact (G.choose P ok χ true (fixed x hx)).2.2
  have y := complement P.y (support u) P.hy
  have z := complement P.z (support u) P.hz
  change L.y ≤ (Parts.free P.y (support u)).length ∧
    L.z ≤ (Parts.free P.z (support u)).length
  omega

/-- Equality of each red slot, without a boundary assumption on where
one word ends inside a concatenated certificate. -/
noncomputable def Same (a : Nat) (χ : Nat → Bool) (x y : Bits K) : Q → List Q → Prop
  | _, [] => True
  | q, t::ts => (χ (ts.length+1) = false →
      slot x (G.book P a q t) = slot y (G.book P a q t)) ∧ Same a χ x y t ts

theorem same_red {χ : Nat → Bool} (h : G.Same P a χ x y q ts) :
    G.picked P a χ false x q ts = G.picked P a χ false y q ts := by
  induction ts generalizing q with
  | nil => rfl
  | cons t ts ih =>
    rw [Same] at h
    rw [picked,picked,ih h.2]
    split
    · rename_i b
      rw [same_slot x y _ (h.1 b)]
    · rfl

/-- Frequencies in this definition use the full cube and independent
uniform s-subsets. The event itself requires disjointness. -/
noncomputable def matching (a : Nat) (χ : Nat → Bool) (ts : List Q)
    (Ω : Bits K → Prop) (L : Sizes P) : Rat :=
  law P.all fun x ↦ L.A fun d ↦ L.A fun e ↦
    Leaf.bit (decide (Ω x ∧ Ω (P.shifted d e x) ∧ (∀ i ∈ d.val, i ∉ e.val) ∧
      G.Same P a χ x (P.shifted d e x) G.source ts))

theorem compare (ok : G.Legal P) (χ : Nat → Bool) (Ω : Bits K → Prop)
    (fixed : ∀ x, Ω x → G.AtRecord a x G.source ts) (L : Sizes P) :
    G.matching P a χ ts Ω L ≤ (G.split P ok a χ ts Ω fixed).freq P L := by
  unfold matching Split.freq
  apply (law _).mono
  intro x
  apply L.A.mono
  intro d
  apply L.A.mono
  intro e
  by_cases z : Ω x ∧ Ω (P.shifted d e x) ∧ (∀ i ∈ d.val, i ∉ e.val) ∧
      G.Same P a χ x (P.shifted d e x) G.source ts
  · have k : (G.split P ok a χ ts Ω fixed).Match P x d e :=
      ⟨z.1,z.2.1,z.2.2.1,G.same_red P z.2.2.2⟩
    simp only [Split.mark,Leaf.bit,decide_eq_true_eq,z,k,↓reduceIte]
    split <;> decide
  · simp only [Leaf.bit,decide_eq_true_eq,z,↓reduceIte]
    split <;> decide

noncomputable def ind (e : Prop) : Rat := Leaf.bit (decide e)

theorem ind_pos (e : Prop) : 0 ≤ ind e := Leaf.bit_pos _
theorem ind_on {e : Prop} (h : e) : ind e = 1 := by simp [ind,Leaf.bit,h]
theorem ind_off {e : Prop} (h : ¬ e) : ind e = 0 := by simp [ind,Leaf.bit,h]

noncomputable def mass (P : Parts K) (E : Bits K → Prop) : Rat :=
  law P.all fun x ↦ ind (E x)

theorem on_list {X : Type} (xs : List X) (E : X → Prop) {i : X} (hi : i ∈ xs)
    (e : E i) : 1 ≤ Mass.count xs (fun j ↦ ind (E j)) := by
  induction xs with
  | nil => simp at hi
  | cons x xs ih =>
    rw [Mass.count_cons]
    rcases List.mem_cons.mp hi with rfl | h
    · have b := (Mass.count xs).nonneg (fun j ↦ ind_pos (E j))
      rw [ind_on e]
      grind
    · have b := ind_pos (E x)
      have k := ih h
      grind

theorem maximize {X : Type} (xs : List X) (h : xs ≠ []) (f : X → Rat) :
    ∃ i ∈ xs, ∀ j ∈ xs, f j ≤ f i := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases k : xs = []
    · subst xs
      exact ⟨x,by simp,by simp⟩
    obtain ⟨i,hi,hf⟩ := ih k
    rcases (Rat.le_total : f x ≤ f i ∨ f i ≤ f x) with a | b
    · refine ⟨i,List.mem_cons_of_mem _ hi,?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | m
      · exact a
      · exact hf _ m
    · refine ⟨x,by simp,?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | m
      · exact Rat.le_refl
      · exact Rat.le_trans (hf _ m) b

theorem words_len {qs : List Q} (h : ts ∈ Finite.words qs p) : ts.length = p := by
  induction p generalizing ts with
  | zero => simpa [Finite.words] using h
  | succ p ih =>
    rw [Finite.words,List.mem_map] at h
    obtain ⟨⟨q,rs⟩,h,rfl⟩ := h
    rw [List.length_cons,ih (Finite.mem_cross .. |>.mp h).2]

/-- A dense set of short positive examples has a single large endpoint
class. One endpoint list per input suffices for the covering inequality. -/
theorem large_record (qs : List Q) (all : ∀ q, q ∈ qs) (pos : 0 < p) (a : Nat)
    (E : Bits K → Prop) (short : ∀ x, E x → G.Short (p*a) x) :
    ∃ ts : List Q, ts.length = p ∧ mass P E ≤
      ((qs.length^p : Nat) : Rat) * mass P (fun x ↦ E x ∧ G.AtRecord a x G.source ts) := by
  let ls := Finite.words qs p
  let f (l : List Q) (x : Bits K) := E x ∧ G.AtRecord a x G.source l
  have ne : ls ≠ [] := by
    have t := Finite.words_mem qs all (List.replicate p G.source)
    rw [List.length_replicate] at t
    intro z
    change _ ∈ ls at t
    simp [z] at t
  obtain ⟨ts,ht,hmax⟩ := maximize ls ne (fun l ↦ mass P (f l))
  refine ⟨ts,words_len ht,?_⟩
  have h (x : Bits K) : ind (E x) ≤
      Mass.count ls (fun j ↦ ind (f j x)) := by
    by_cases e : E x
    · obtain ⟨i,hi,ok⟩ := endpoints qs all pos (short x e)
      rw [ind_on e]
      exact on_list ls (fun l ↦ f l x) hi ⟨e,ok⟩
    · rw [ind_off e]
      exact (Mass.count ls).nonneg fun j ↦ ind_pos (f j x)
  have k := (law P.all).mono _ _ h
  rw [Mass.commute_count] at k
  have b := count_le ls (fun l ↦ mass P (f l)) (fun _ ↦ mass P (f ts)) hmax
  rw [Color.size_const,show ls.length = qs.length^p from Finite.words_length qs p] at b
  exact Rat.le_trans k b

open Lean.Grind

variable [Field K] [IsCharP K 2]

/-- Direct finite estimate for a graph, with arbitrary error away from
the chosen side. No path language, local acceptance weights or kernels
are parameters of this statement. -/
theorem graph_bound (ok : G.Legal P) (period : ∀ x : K, x^(2^m) = x)
    (lo : 64*2^m ≤ w*w) (hi : w ≤ 2^m) (c : Bool) (χ : Nat → Bool)
    (Ω : Bits K → Prop) (fixed : ∀ x, Ω x → G.AtRecord a x G.source ts)
    (L : Sizes P) (space : w+8*L.s ≤ L.r)
    (hy : L.y + credit χ true ts.length * a ≤ P.y.length)
    (hz : L.z + credit χ true ts.length * a ≤ P.z.length)
    {v : Rat} (vn : 0 ≤ v)
    (small : v ≤ G.matching P a χ ts Ω L * Split.chanceB L -
      2 * mass P (fun x ↦ G.Accepts x ∧ P.output m x ≠ c)) :
    sq (sq v) ≤ L.rareCost + ((2 : Rat)^((w+31)/32))⁻¹ := by
  let D := G.split P ok a χ ts Ω fixed
  have b : 0 ≤ Split.chanceB L :=
    Rat.mul_nonneg (Sizes.chance_nonneg L.y_len) (Sizes.chance_nonneg L.z_len)
  have d := Rat.mul_le_mul_of_nonneg_right (G.compare P ok χ Ω fixed L) b
  have h : mass P (fun x ↦ G.Accepts x ∧ P.output m x ≠ c) = D.error P m c := by
    apply (law P.all).congr
    intro x
    simp only [ind, Split.fp, Leaf.bit, decide_eq_true_eq]
    rfl
  rw [h] at small
  apply D.collision P L period lo hi space c (G.enough P ok χ Ω fixed L hy hz) vn
  change _ ≤ D.freq P L * _ at d
  grind

theorem exact_bound (ok : G.Legal P) (period : ∀ x : K, x^(2^m) = x)
    (lo : 64*2^m ≤ w*w) (hi : w ≤ 2^m) (c : Bool)
    (sound : ∀ x, G.Accepts x → P.output m x = c) (χ : Nat → Bool)
    (Ω : Bits K → Prop) (fixed : ∀ x, Ω x → G.AtRecord a x G.source ts)
    (L : Sizes P) (space : w+8*L.s ≤ L.r)
    (hy : L.y + credit χ true ts.length * a ≤ P.y.length)
    (hz : L.z + credit χ true ts.length * a ≤ P.z.length) :
    sq (sq (G.matching P a χ ts Ω L * Split.chanceB L)) ≤
      L.rareCost + ((2 : Rat)^((w+31)/32))⁻¹ := by
  have b : 0 ≤ Split.chanceB L :=
    Rat.mul_nonneg (Sizes.chance_nonneg L.y_len) (Sizes.chance_nonneg L.z_len)
  have u : 0 ≤ G.matching P a χ ts Ω L := (law _).nonneg fun _ ↦
    L.A.nonneg fun _ ↦ L.A.nonneg fun _ ↦ Leaf.bit_pos _
  have d := Rat.mul_le_mul_of_nonneg_right (G.compare P ok χ Ω fixed L) b
  exact Rat.le_trans (sq_mono (sq_nonneg _) (sq_mono (Rat.mul_nonneg u b) d))
    ((G.split P ok a χ ts Ω fixed).exact_collision P L period lo hi space c
      (G.enough P ok χ Ω fixed L hy hz) sound)

end Graph
end Branching.Program.Witness
