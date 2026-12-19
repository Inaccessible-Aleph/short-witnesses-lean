import PaperAverage

noncomputable section
namespace Branching.Program.Paper.ClockProof
open Finset Real Ordered History
open scoped Classical

/-! Ordered tuples on the original input domain. B is the set of surviving clocks. -/

abbrev W (n : ℕ) := Fin n → Bool

structure Model (n p : ℕ) where
  X : Finset (W n)
  U : Finset (Fin n)
  f : Fin p → W n → ℕ
  c : Fin p → ℕ → Fin n → Option Bool
  ne : X.Nonempty
  right : ∀ i, ∀ x ∈ X, ∀ v e, c i (f i x) v = some e → x v = e
  later : ∀ i, ∀ x ∈ X, ∀ y ∈ X, f i x < f i y →
    ∃ v e, c i (f i x) v = some e ∧ y v ≠ e

namespace Model
variable {n p : ℕ} (M : Model n p) {x y : W n}

def marks (x : W n) (k : Fin n) : Finset (Fin p) :=
  univ.filter fun i ↦ (M.c i (M.f i x) k).isSome

def Hit (B : List (Fin p)) (x : W n) (k : Fin n) : Prop :=
  ¬ ∀ i ∈ M.marks x k, i ∈ B

def rank : List (Fin p) → W n → ℕ
  | [], _ => 0
  | i::l, x => M.f i x * (M.X.sup (rank l) + 1) + rank l x

theorem rank_order (_hx : x ∈ M.X) (_hy : y ∈ M.X) (l : List (Fin p))
    (le : ∀ i ∈ l, M.f i x ≤ M.f i y) : M.rank l x ≤ M.rank l y := by
  induction l with
  | nil => exact le_rfl
  | cons i l ih =>
    rw [rank,rank]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (le i (by simp)))
      (ih fun j h ↦ le j (List.mem_cons_of_mem i h))

theorem rank_eq (hx : x ∈ M.X) (hy : y ∈ M.X) (l : List (Fin p)) :
    M.rank l x = M.rank l y ↔ ∀ i ∈ l, M.f i x = M.f i y := by
  refine ⟨?_,fun e ↦ le_antisymm (M.rank_order hx hy l (fun i h ↦ (e i h).le))
    (M.rank_order hy hx l (fun i h ↦ (e i h).ge))⟩
  induction l with
  | nil => simp
  | cons i l ih =>
    let b := M.X.sup (M.rank l) + 1
    have aux (z w : W n) (hz : z ∈ M.X) (e : M.f i z < M.f i w) :
        M.rank (i::l) z < M.rank (i::l) w := by
      have h : M.rank l z < b := Nat.lt_succ_of_le (le_sup (f:=M.rank l) hz)
      have u := Nat.mul_le_mul_right b e
      rw [Nat.succ_mul] at u
      rw [rank,rank]
      exact lt_of_lt_of_le (Nat.add_lt_add_left h _) (u.trans (Nat.le_add_right _ _))
    intro e
    have a := le_antisymm (le_of_not_gt fun h ↦ (aux y x hy h).ne e.symm)
      (le_of_not_gt fun h ↦ (aux x y hx h).ne e)
    rw [rank,rank,a] at e
    exact List.forall_mem_cons.mpr ⟨a,ih (Nat.add_left_cancel e)⟩

def active (B : List (Fin p)) := (List.finRange p).filter fun i ↦ decide (i ∉ B)
def tag (B : List (Fin p)) := M.rank (active B)
def Y (D : List (Fin n)) (B : List (Fin p)) := cell M.X (M.tag B) D

theorem tag_eq (hx : x ∈ M.X) (hy : y ∈ M.X) (B : List (Fin p)) :
    M.tag B x = M.tag B y ↔ ∀ i ∉ B, M.f i x = M.f i y := by
  simp [tag,M.rank_eq hx hy,active]

theorem memY {D : List (Fin n)} {B : List (Fin p)} (hx : x ∈ M.X) :
    y ∈ M.Y D B x ↔ y ∈ M.X ∧ (∀ i ∉ B, M.f i y = M.f i x) ∧
      ∀ k ∉ D, y k = x k := by
  unfold Y
  rw [cell_iff]
  exact and_congr_right fun hy ↦ and_congr (M.tag_eq hy hx B) Iff.rfl

theorem merge (hx : x ∈ M.X) (D : List (Fin n)) (B I : List (Fin p)) :
    (M.Y D B x).filter (fun y ↦ M.tag I y = M.tag I x) = M.Y D (meet B I) x := by
  ext y
  rw [mem_filter,M.memY hx,M.memY hx]
  by_cases h : y ∈ M.X
  · simp only [M.tag_eq h hx,in_meet]
    grind
  simp [h]

def rep (B : List (Fin p)) (j : ℕ) : W n :=
  if h : ∃ x ∈ M.X, M.tag B x = j then h.choose else fun _ ↦ false

def stamp (B : List (Fin p)) (j : ℕ) : Cert (Fin n) :=
  fun k ↦ if M.Hit B (M.rep B j) k then some (M.rep B j k) else none

theorem agreeHit {B : List (Fin p)} {k : Fin n} (hx : x ∈ M.X) (hy : y ∈ M.X)
    (e : M.tag B y = M.tag B x) (hit : M.Hit B x k) :
    M.Hit B y k ∧ y k = x k := by
  unfold Hit at *
  push Not at hit
  obtain ⟨i,hi,u⟩ := hit
  have a := (M.tag_eq hy hx B).mp e i u
  have b := (mem_filter.mp hi).2
  refine ⟨fun v ↦ u (v i (mem_filter.mpr ⟨mem_univ _,by rwa [a]⟩)),?_⟩
  obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp b
  exact (M.right i y hy k z (by rwa [a])).trans (M.right i x hx k z hz).symm

theorem stamp_eq (hx : x ∈ M.X) (B : List (Fin p)) (k : Fin n) :
    M.stamp B (M.tag B x) k = if M.Hit B x k then some (x k) else none := by
  have e : ∃ y ∈ M.X, M.tag B y = M.tag B x := ⟨x,hx,rfl⟩
  have r : M.rep B (M.tag B x) ∈ M.X ∧ M.tag B (M.rep B (M.tag B x)) = M.tag B x := by
    rw [rep,dite_eq_left e]
    exact e.choose_spec
  unfold stamp
  by_cases h : M.Hit B x k
  · obtain ⟨v,w⟩ := M.agreeHit hx r.1 r.2 h
    rw [ite_eq_left v,ite_eq_left h,w]
  · rw [ite_eq_right h,ite_eq_right (fun a ↦ h (M.agreeHit r.1 hx r.2.symm a).1)]

theorem ordered (B : List (Fin p)) {X : Cell (Fin n)} (sub : X ⊆ M.X) (S : Finset (Fin n))
    (fixed : ∀ x ∈ X, ∀ y ∈ X, ∀ k ∉ S, x k = y k) :
    OrderedOn S (fun j ↦ X.filter fun x ↦ M.tag B x = j) (M.stamp B) := by
  constructor
  · intro i x hx y hy e
    funext k
    by_cases h : k ∈ S
    · exact e k h
    exact fixed x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 k h
  · intro j x hx k _ b u
    obtain ⟨m,rfl⟩ := mem_filter.mp hx
    rw [M.stamp_eq (sub m)] at u
    split at u <;> simp_all only [Option.some.injEq,reduceCtorEq]
  intro i j lt x hx y hy
  obtain ⟨a,rfl⟩ := mem_filter.mp hx
  obtain ⟨b,rfl⟩ := mem_filter.mp hy
  have w : ∃ i ∈ active B, M.f i x < M.f i y := by
    by_contra! no
    exact lt.not_ge (M.rank_order (sub b) (sub a) _ no)
  obtain ⟨i,mi,h⟩ := w
  obtain ⟨k,z,c,bad⟩ := M.later i x (sub a) y (sub b) h
  have e := M.right i x (sub a) k z c
  have hit : M.Hit B x k := by
    intro no
    exact (show i ∉ B by simpa [active] using mi)
      (no i (mem_filter.mpr ⟨mem_univ _,by simp [c]⟩))
  refine ⟨k,Classical.byContradiction fun v ↦ bad ((fixed x a y b k v).symm.trans e),?_⟩
  rw [M.stamp_eq (sub a),ite_eq_left hit,e]
  revert bad
  cases z <;> cases y k <;> simp

end Model
end Branching.Program.Paper.ClockProof
