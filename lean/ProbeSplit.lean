import ProbeLogs
import ProbeChoice

/-!
# Replay with a public profile

The additional guard on each reader asks for some completion with the
claimed endpoints and sample profile. The completions for three readers
may be different. Joint success still certifies the actual profile.
-/
namespace Branching.Program.Three.Probe
open TraceBias TraceBias.Cube Finite Color Tint
open scoped Classical
variable {K Q A : Type}

def can (F : Reader K) (G : Bits K → Prop) (x : Bits K) :=
  ∃ y, G y ∧ ∀ j ∈ (F.run x).1, y j = x j

theorem can_stable (F : Reader K) (G : Bits K → Prop) {x y : Bits K}
    (hy : ∀ j ∈ (F.run x).1, y j = x j) : can F G y = can F G x := by
  unfold can
  rw [F.stable x y hy]
  apply propext
  constructor
  · rintro ⟨z,h,f⟩
    exact ⟨z,h,fun j hj ↦ (f j hj).trans (hy j hj)⟩
  · rintro ⟨z,h,f⟩
    exact ⟨z,h,fun j hj ↦ (f j hj).trans (hy j hj).symm⟩

noncomputable def guard (F : Reader K) (G : Bits K → Prop) : Reader K where
  run x := ((F.run x).1, (F.run x).2 && decide (can F G x))
  stable x y hy := by
    simp only [can_stable F G hy,F.stable x y hy]

theorem guard_self (F : Reader K) (G : Bits K → Prop) {x : Bits K} (hx : G x) :
    (guard F G).run x = F.run x := by
  have c : can F G x := ⟨x,hx, fun _ _ ↦ rfl⟩
  simp [guard,c]

variable (D : Machine K Q) (s : List K) (ns : List Nat) (cs : List Tint)
  (w : List Q) (t : Card)

noncomputable def localReader (i : Tint) :=
  guard (reader D i ns cs D.entry w)
    (fun y ↦ w = record D y ns cs D.entry ∧ t = sheet D s ns D.entry y)

theorem local_match (x : Bits K) (i : Tint) (h : w = record D x ns cs D.entry)
    (a : ((localReader D s ns cs w t i).run x).2 = true) :
    matchAt i cs (sheet D s ns D.entry x) t := by
  have m := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp a).2
  obtain ⟨y,⟨hy,ht⟩,g⟩ := m
  rw [h] at g
  change ∀ j ∈ (real D x ns cs D.entry i).1, y j = x j at g
  rw [real_fst] at g
  rw [ht]
  exact aligned D s x y i ns cs D.entry (h.symm.trans hy) g

theorem certify (x : Bits K) (f : ((localReader D s ns cs w t a).run x).2 = true)
    (g : ((localReader D s ns cs w t b).run x).2 = true)
    (j : ((localReader D s ns cs w t c).run x).2 = true) :
    w = record D x ns cs D.entry ∧ t = sheet D s ns D.entry x := by
  have r := (joint D x ns cs D.entry w).mp
    ⟨(Bool.and_eq_true _ _ |>.mp f).1,(Bool.and_eq_true _ _ |>.mp g).1,
      (Bool.and_eq_true _ _ |>.mp j).1⟩
  exact ⟨r,(match_all (local_match D s ns cs w t x a r f)
    (local_match D s ns cs w t x b r g) (local_match D s ns cs w t x c r j)).symm⟩

variable (P Q' R : Move K A) (d : Rat) (χ : Bits K → Rat)
  {U : Mass (Bits K)} {e : Rat}

noncomputable def channel (x : Bits K) :=
  Polar.sign (D.report (w.getLastD D.entry)) *
   score P Q' R (localReader D s ns cs w t a) (localReader D s ns cs w t b)
     (localReader D s ns cs w t c) d χ x

theorem ch_eq (x : Bits K) :
    channel D s ns cs w t P Q' R d χ x =
      if (w,t) = (record D x ns cs D.entry,sheet D s ns D.entry x) then
        subtotal D P Q' R d χ ns cs x else 0 := by
  simp only [Prod.mk.injEq]
  split
  · rename_i h
    have u (i : Tint) :
        (localReader D s ns cs w t i).run x = (reader D i ns cs D.entry w).run x :=
      guard_self _ _ h
    have v : channel D s ns cs w t P Q' R d χ x = summand D P Q' R d χ ns cs x w := by
      simp only [channel,summand,score,u]
    rw [v, unique, ite_eq_left h.1]
    rfl
  · rename_i h
    have k := mt (fun a : ((localReader D s ns cs w t a).run x).2 = true ∧
        ((localReader D s ns cs w t b).run x).2 = true ∧
        ((localReader D s ns cs w t c).run x).2 = true ↦
        certify D s ns cs w t x a.1 a.2.1 a.2.2) h
    have m : tests P Q' R d ((localReader D s ns cs w t a).run x)
        ((localReader D s ns cs w t b).run x) ((localReader D s ns cs w t c).run x) = false := by
      unfold tests
      simp only [Bool.eq_false_iff]
      grind
    simp only [channel,score,m,Leaf.bit,Bool.false_eq_true,↓reduceIte]
    grind

theorem ch_bound (B : Bias U P Q' R d e χ) :
    -e ≤ U (channel D s ns cs w t P Q' R d χ) ∧ U (channel D s ns cs w t P Q' R d χ) ≤ e := by
  unfold channel
  rw [U.scale]
  exact Control.sign_interval _ (B.local_bound _ _ _)

end Branching.Program.Three.Probe
