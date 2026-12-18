import ProbeRates

/-!
# Averaging the colors with a bounded density

The same test sample is used for every proposed coloring. Normalize the
passing mass after clipping its denominator from below. It is enough to
bound the test errors for one coloring at a time.
-/
namespace Branching.Program.Three.Probe
open Branching.Program.Dyadic
open scoped Classical

variable {C X : Type} {μ : Mass C} {ν : Mass X} {ε : Rat}

def floorMass (z : Rat) := if z < 1/2 then 1/2 else z

theorem floor_spec (z : Rat) :
    1/2 ≤ floorMass z ∧ z ≤ floorMass z ∧ (floorMass z)⁻¹ ≤ 2 ∧ 0 ≤ (floorMass z)⁻¹ := by
  have lo : 1/2 ≤ floorMass z ∧ z ≤ floorMass z := by
    unfold floorMass
    split <;> grind
  have p : 0 < floorMass z := by grind
  have a := Rat.mul_inv_cancel _ (Rat.ne_of_gt p)
  exact ⟨lo.1,lo.2, Rat.le_of_mul_le_mul_left (by grind) p,
    Rat.le_of_lt (Rat.inv_pos.mpr p)⟩

def wt (μ : Mass C) (f : C → Bool) (i : C) := (floorMass (rate μ f))⁻¹ * Leaf.bit (f i)

theorem wt_range (μ : Mass C) (f : C → Bool) (i : C) :
    0 ≤ wt μ f i ∧ wt μ f i ≤ 2 := by
  have h := floor_spec (rate μ f)
  unfold wt
  cases f i <;> simp [Leaf.bit] <;> grind

def loss (H G V : Bool) : Rat := if G then (if V then 0 else 1) else (if H then 1 else 0)

theorem cost (H G V : Bool) :
    Leaf.bit G * Leaf.bit V ≤ Leaf.bit G ∧
    Leaf.bit G ≤ Leaf.bit G * Leaf.bit V + loss H G V ∧
    Leaf.bit H ≤ Leaf.bit G * Leaf.bit V + loss H G V := by
  cases H <;> cases G <;> cases V <;> decide +kernel

def covered (μ : Mass C) (G V : C → Bool) := μ fun i ↦ wt μ G i * Leaf.bit (V i)

theorem covered_eq (μ : Mass C) (G V : C → Bool) :
    covered μ G V = (floorMass (rate μ G))⁻¹ * (μ fun i ↦ Leaf.bit (G i) * Leaf.bit (V i)) := by
  simp only [covered, wt, Rat.mul_assoc, Mass.scale]

theorem reduction (μ : Mass C) (H G V : C → Bool) (h : 1/2 ≤ rate μ H) :
    0 ≤ 1 - covered μ G V ∧
    1 - covered μ G V ≤ 2 * (μ fun i ↦ loss (H i) (G i) (V i)) := by
  let m := floorMass (rate μ G)
  let e := μ fun i ↦ loss (H i) (G i) (V i)
  let b := μ fun i ↦ Leaf.bit (G i) * Leaf.bit (V i)
  have r : b ≤ rate μ G := μ.mono _ _ fun i ↦ (cost (H i) _ _).1
  have s : rate μ G ≤ b + e := by
    unfold b e
    rw [← μ.add]
    exact μ.mono _ _ fun i ↦ (cost _ _ _).2.1
  have t : rate μ H ≤ b + e := by
    unfold b e
    rw [← μ.add]
    exact μ.mono _ _ fun i ↦ (cost _ _ _).2.2
  have f := floor_spec (rate μ G)
  have a : b ≤ m := Rat.le_trans r f.2.1
  have z : m ≤ b + e := by unfold m floorMass; split <;> grind
  have p : 0 < m := by unfold m; grind
  have c := Rat.inv_mul_cancel _ (Rat.ne_of_gt p)
  have q := Rat.mul_le_mul_of_nonneg_left a f.2.2.2
  have l := Rat.mul_le_mul_of_nonneg_left z f.2.2.2
  have u := Rat.mul_le_mul_of_nonneg_right f.2.2.1 (show 0 ≤ e by grind)
  rw [covered_eq]
  change 0 ≤ 1 - m⁻¹ * b ∧ 1 - m⁻¹ * b ≤ 2 * e
  change m⁻¹ * b ≤ m⁻¹ * m at q
  change m⁻¹ * m ≤ m⁻¹ * (b+e) at l
  change m⁻¹ * e ≤ 2*e at u
  grind

theorem choose_bound (am : IsAverage μ) (anv : IsAverage ν) (H V : C → Bool)
    (G : X → C → Bool) (h : 1/2 ≤ rate μ H)
    (k : ∀ i, (ν fun x ↦ loss (H i) (G x i) (V i)) ≤ ε) :
    (ν fun x ↦ 1 - covered μ (G x) V) ≤ 2*ε := by
  have p := ν.mono (fun x ↦ 1-covered μ (G x) V)
    (fun x ↦ 2*(μ fun i ↦ loss (H i) (G x i) (V i)))
    (fun x ↦ (reduction μ H (G x) V h).2)
  rw [ν.scale, anv.swap] at p
  exact Rat.le_trans p (Rat.mul_le_mul_of_nonneg_left (am.bound k) (by decide))

theorem union_step (a b x y u v : Bool) :
    loss (a && b) (x && y) (u && v) ≤ loss a x u + loss b y v := by
  cases a <;> cases b <;> cases x <;> cases y <;> cases u <;> cases v <;> decide +kernel

theorem three (h i j g k l a b c : Bool) :
    loss (h && i && j) (g && k && l) (a && b && c) ≤
      loss h g a + loss i k b + loss j l c :=
  Rat.le_trans (union_step ..) (sum_mono (union_step ..) Rat.le_refl)

variable {P : Mass X} {u B : Nat}

theorem one_loss (av : IsAverage P) (f : X → Bool) (B : Nat) (h v : Bool)
    (high : h = true → tiny u ≤ rate P f)
    (low : v = false → rate P f ≤ tiny (u+6)) :
    (draws P (length u B) fun l ↦ loss h (accept B f l) v) ≤ tiny B := by
  by_cases e : v = false
  · have a := false_hits av f B (low e)
    cases h
    · simpa only [loss,e,Bool.false_eq_true, ↓reduceIte] using a
    · have r := high rfl
      have j := low e
      have t := tiny_pos u
      rw [← tiny_prod,show tiny 6 = 1/64 by decide +kernel] at j
      grind
  · have r : v = true := by cases v <;> grind
    cases h
    · have b := (draws_avg av (length u B)).const 0
      simp only [loss, r, Bool.false_eq_true, ↓reduceIte, ite_self,b]
      exact tiny_nn _
    · simpa only [loss, r, ↓reduceIte] using misses av f B (high rfl)

end Branching.Program.Three.Probe
