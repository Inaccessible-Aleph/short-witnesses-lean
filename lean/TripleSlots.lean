import TripleMachine

/-!
# Independent sampling of input positions with replacement

Every slot must avoid the other two logs, including a repeated slot whose
effect on the input cancels. The two tests use the same sampled list.
-/
namespace Branching.Program.Three

open TraceBias TraceBias.Cube Sample
open scoped Classical

variable {X K : Type}

def draws (P : Mass X) : Nat → Mass (List X)
  | 0 => ⟨fun f ↦ f [], by intros; rfl, by intros; rfl, fun _ _ h ↦ h []⟩
  | t+1 => push (P.pair (draws P t)) fun z ↦ z.1 :: z.2

theorem draws_step (P : Mass X) (t : Nat) (f : List X → Rat) :
    draws P (t+1) f = P fun i ↦ draws P t fun l ↦ f (i::l) := rfl

theorem draws_avg {P : Mass X} (p : IsAverage P) (t : Nat) : IsAverage (draws P t) := by
  induction t with
  | zero => exact ⟨rfl, by intros; rfl⟩
  | succ t ih => exact push_avg (p.pair ih) _

theorem draws_add (P : Mass X) (s t : Nat) (f : List X → Rat) :
    draws P (s+t) f = draws P s fun a ↦ draws P t fun b ↦ f (a ++ b) := by
  induction s generalizing f with
  | zero => rw [Nat.zero_add]; rfl
  | succ s ih =>
    rw [Nat.succ_add, draws_step, draws_step]
    exact P.congr fun i ↦ ih (fun l ↦ f (i::l))

theorem draws_only (P : Mass X) (t : Nat) (f g : List X → Rat)
    (h : ∀ l, l.length = t → f l ≤ g l) : draws P t f ≤ draws P t g := by
  induction t generalizing f g with
  | zero => exact h [] rfl
  | succ t ih =>
    rw [draws_step, draws_step]
    apply P.mono
    intro x
    exact ih _ _ fun l hl ↦ h (x::l) (by simp [hl])

theorem draws_product (P : Mass X) (t : Nat) (f : List X → Rat) (g : X → Rat)
    (h : ∀ i l, f (i::l) = g i * f l) :
    draws P t f = (P g)^t * f [] := by
  induction t with
  | zero => rw [Rat.pow_zero, Rat.one_mul]; rfl
  | succ t ih =>
    rw [draws_step]
    simp only [h, Mass.scale, ih, Mass.right, Rat.pow_succ]
    grind

noncomputable def mask (idx : X → K) : List X → Bits K
  | [], _ => false
  | a::l, i => decide (idx a = i) ^^ mask idx l i

theorem mask_off (idx : X → K) (l : List X) (i : K) (h : i ∉ l.map idx) :
    mask idx l i = false := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have t : idx a ≠ i := fun e ↦ h (by simp [e])
    have u := ih fun e ↦ h (by simp [e])
    simp [mask, t, u]

noncomputable def motion (idx : X → K) (P : Mass X) (p : IsAverage P) (t : Nat) :
    Move K (List X) where
  law := draws P t
  avg := draws_avg p t
  mask := mask idx
  avoids l seen := clear seen (l.map idx)
  off l _seen hl i hi := mask_off idx l i (of_decide_eq_true hl i hi)

theorem act_preserves (idx : X → K) (P : Mass X) (p : IsAverage P) (t : Nat)
    (all : List K) (ha : ∀ i, i ∈ all) (l : List X) :
    Preserves (law all) ((motion idx P p t).act l) := by
  have u : (motion idx P p t).act l = turnList all (mask idx l) := by
    funext x i
    simp only [Move.act, motion, turnList, ha, ↓reduceIte]
  rw [u]
  exact turnList_preserves all all (fun i _ ↦ ha i) _

theorem avoid_count (xs seen : List K) :
    (Mass.count xs fun i ↦ Leaf.bit (decide (i ∉ seen))) =
      ((Parts.free xs seen).length : Rat) := by
  induction xs with
  | nil => simp [Parts.free, Mass.count_nil]
  | cons i xs ih =>
    rw [Mass.count_cons, ih]
    by_cases h : i ∈ seen <;> simp [Parts.free, Leaf.bit, h, Rat.natCast_add] <;> grind

theorem motion_prob (idx : X → K) (xs : List X) (ne : xs ≠ []) (t : Nat) (u v : View K) :
    (motion idx (Mass.uniform xs ne) (Mass.uniform_avg xs ne) t).prob u v =
      ((xs.length : Rat)⁻¹ * ((Parts.free (xs.map idx) (u.1 ++ v.1)).length : Rat))^t := by
  let L := u.1 ++ v.1
  let f (l : List X) := Leaf.bit (clear L (l.map idx))
  let g (x : X) := Leaf.bit (decide (idx x ∉ L))
  have a (l : List X) : (clear u.1 (l.map idx) && clear v.1 (l.map idx)) =
      clear L (l.map idx) := by
    apply Bool.eq_iff_iff.mpr
    rw [Bool.and_eq_true, show L = u.1 ++ v.1 from rfl, Sizes.clear_join]
  have b (x : X) (l : List X) : f (x::l) = g x * f l := by
    simp only [f, g, List.map_cons, clear_cons, and_bit]
  have c : Mass.count xs g = ((Parts.free (xs.map idx) L).length : Rat) := by
    rw [← avoid_count, count_map]
  have d : f [] = 1 := by simp [f, clear, Leaf.bit]
  unfold Move.prob Move.ok
  simp only [motion, a]
  change draws (Mass.uniform xs ne) t f = _
  rw [draws_product _ _ f g b, d, Rat.mul_one, Mass.uniform_eval, Color.size_cast, c]

/-- Enough untouched positions imply the threshold for the two-log test. -/
theorem motion_safe (idx : X → K) (xs : List X) (ne : xs ≠ []) (t h : Nat)
    (nd : (xs.map idx).Nodup) {d : Rat}
    (hd : d ≤ ((xs.length : Rat)⁻¹ * (h : Rat))^t) :
    Safe (motion idx (Mass.uniform xs ne) (Mass.uniform_avg xs ne) t)
      (xs.map idx) d h := by
  refine ⟨nd, ?_⟩
  intro u v hu
  unfold Move.pass
  rw [decide_eq_true_eq, motion_prob]
  have e := Mass.size_pos ne
  rw [Color.size_cast] at e
  have z := Rat.le_of_lt (Rat.inv_pos.mpr e)
  exact Rat.le_trans hd (Color.pow_mon t (Rat.mul_nonneg z Rat.natCast_nonneg)
    (Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr hu) z))

end Branching.Program.Three
