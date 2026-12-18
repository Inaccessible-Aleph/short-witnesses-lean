import TripleCancellation

/-!
# Three separately indexed input blocks

The input type does not depend on the coefficient field. A layout gives
three injections from the same square grid, with disjoint images.
-/
open Lean.Grind

namespace Branching.Program.Three

open TraceBias TraceBias.Cube
open scoped Classical

variable {K F : Type}

structure Layout (K F : Type) where
  u : F × F → K
  v : F × F → K
  w : F × F → K
  iu : Function.Injective u
  iv : Function.Injective v
  iw : Function.Injective w
  uv : ∀ a b, u a ≠ v b
  uw : ∀ a b, u a ≠ w b
  vw : ∀ a b, v a ≠ w b

namespace Deck

variable (D : Deck F)

noncomputable def arm (f : F × F → K) (t : Nat) := motion f D.cell D.cell_avg t

theorem change_head (f : F × F → K) (t : Nat) (i : F × F) (l : Slots F)
    (x : Bits K) (j : K) :
    (D.arm f t).act (i::l) x j = ((D.arm f t).act l x j ^^ decide (f i = j)) := by
  simp only [Move.act, arm, motion, mask]
  cases x j <;> cases mask f l j <;> cases decide (f i = j) <;> rfl

theorem arm_nil (f : F × F → K) (t : Nat) (x : Bits K) :
    (D.arm f t).act [] x = x := by
  funext i
  simp [Move.act, arm, motion, mask]

theorem other_arm (f g : F × F → K) (t : Nat) (h : ∀ a b, f a ≠ g b)
    (l : Slots F) (x : Bits K) (i : F × F) :
    (D.arm f t).act l x (g i) = x (g i) := by
  have a : g i ∉ l.map f := by
    intro u
    obtain ⟨j, _, e⟩ := List.mem_map.mp u
    exact h _ _ e
  change (x (g i) ^^ mask f l (g i)) = _
  rw [mask_off f l _ a, Bool.xor_false]

variable [Field F]

/-- Sum of field values on the positions where the input bit is one. -/
def lin (f : F × F → K) (x : Bits K) (q : F × F → F) : Slots F → F
  | [] => 0
  | i::l => (if x (f i) then q i else 0) + lin f x q l

theorem lin_add (f : F × F → K) (x : Bits K) (q r : F × F → F) (l : Slots F) :
    lin f x q l + lin f x r l = lin f x (fun z ↦ q z + r z) l := by
  induction l with
  | nil => simp only [lin]; grind
  | cons i l ih => cases h : x (f i) <;> simp only [lin, h, Bool.false_eq_true, ↓reduceIte] <;> grind

theorem lin_agree (f : F × F → K) (x y : Bits K) (q : F × F → F) (l : Slots F)
    (h : ∀ i ∈ l, x (f i) = y (f i)) :
    lin f x q l = lin f y q l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [lin, lin, h i (by simp), ih (fun j u ↦ h j (List.mem_cons_of_mem _ u))]

theorem lin_other (f g : F × F → K) (t : Nat) (h : ∀ a b, f a ≠ g b)
    (l : Slots F) (x : Bits K) (q : F × F → F) :
    lin g ((D.arm f t).act l x) q D.grid = lin g x q D.grid :=
  lin_agree _ _ _ _ _ (fun i _ ↦ D.other_arm f g t h l x i)

variable [IsCharP F 2]

theorem lin_flip (f : F × F → K) (hf : Function.Injective f) (t : Nat)
    (i : F × F) (l : Slots F) (x : Bits K) (q : F × F → F)
    (a : Slots F) (nd : a.Nodup) (hi : i ∈ a) :
    lin f ((D.arm f t).act (i::l) x) q a =
      lin f ((D.arm f t).act l x) q a + q i := by
  induction a with
  | nil => contradiction
  | cons j a ih =>
    obtain ⟨hn, hd⟩ := List.nodup_cons.mp nd
    rw [lin, lin, D.change_head]
    rcases List.mem_cons.mp hi with e | e
    · subst j
      have u (k : F × F) (hk : k ∈ a) :
          (D.arm f t).act (i::l) x (f k) = (D.arm f t).act l x (f k) := by
        have ne : f i ≠ f k := fun w ↦ hn ((hf w).symm ▸ hk)
        rw [change_head, decide_eq_false ne, Bool.xor_false]
      rw [lin_agree f _ _ q a u]
      cases h : (D.arm f t).act l x (f i) <;> simp <;> grind
    · have ne : f i ≠ f j := fun w ↦ hn (hf w ▸ e)
      rw [decide_eq_false ne, Bool.xor_false, ih hd e]
      grind

theorem lin_reply (f : F × F → K) (hf : Function.Injective f) (t : Nat)
    (l : Slots F) (x : Bits K) (y : F) :
    lin f ((D.arm f t).act l x) (fun z ↦ z.2 / (y+z.1)) D.grid =
      lin f x (fun z ↦ z.2 / (y+z.1)) D.grid + reply l y := by
  induction l with
  | nil => rw [arm_nil, reply, Semiring.add_zero]
  | cons i l ih =>
    rw [lin_flip _ _ hf _ _ _ _ _ _ D.grid_nd (D.grid_mem _), ih, reply]
    grind

end Deck
end Branching.Program.Three
