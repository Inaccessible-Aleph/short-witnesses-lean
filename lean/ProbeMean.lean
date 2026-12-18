import ProbeChoice

/-!
# Recovering a signed average from the sampled selection
-/
namespace Branching.Program.Three.Probe
variable {X C Y : Type} {U : Mass X} {μ : Mass C} {P : Mass Y} {m : Nat} {r e : Rat}

def clip (μ : Mass C) (V : X → C → Bool) (G : X → List Y → C → Bool)
    (T : X → Rat) (x : X) (l : List Y) (i : C) :=
  wt μ (G x l) i * (if V x i then T x else 0)

theorem clip_eq (μ : Mass C) (V : X → C → Bool) (G : X → List Y → C → Bool)
    (T : X → Rat) (x : X) (l : List Y) :
    μ (clip μ V G T x l) = covered μ (G x l) (V x) * T x := by
  rw [covered, ← μ.right]
  apply μ.congr
  intro i
  unfold clip
  cases V x i <;> simp [Leaf.bit] <;> grind

theorem single (am : IsAverage μ) (ap : IsAverage P) (H V : X → C → Bool)
    (G : X → List Y → C → Bool) (T : X → Rat) (x : X)
    (ts : -1 ≤ T x ∧ T x ≤ 1) (h : 1/2 ≤ rate μ (H x))
    (k : ∀ i, (draws P m fun l ↦ loss (H x i) (G x l i) (V x i)) ≤ e) :
    let z := T x - draws P m fun l ↦ μ (clip μ V G T x l);
    -(2*e) ≤ z ∧ z ≤ 2*e := by
  let ν := draws P m
  let a := ν fun l ↦ 1 - covered μ (G x l) (V x)
  have av := draws_avg ap m
  have q : 0 ≤ a := ν.nonneg fun l ↦ (reduction μ (H x) (G x l) (V x) h).1
  have c : a ≤ 2*e := choose_bound am av (H x) (V x) (G x) h k
  have l := Rat.mul_le_mul_of_nonneg_left ts.1 q
  have u := Rat.mul_le_mul_of_nonneg_left ts.2 q
  dsimp only
  have v : T x - (draws P m fun l ↦ μ (clip μ V G T x l)) = a * T x := by
    unfold a ν
    simp only [clip_eq,Mass.right,Mass.sub,av.const]
    grind
  rw [v]
  grind

theorem average_interval (am : IsAverage μ) (ap : IsAverage P)
    (f : List Y → C → Rat) (h : ∀ l, l.length = m → ∀ i, -r ≤ f l i ∧ f l i ≤ r) :
    -r ≤ (draws P m fun l ↦ μ (f l)) ∧ (draws P m fun l ↦ μ (f l)) ≤ r := by
  have av := draws_avg ap m
  constructor
  · rw [← av.const (-r)]
    refine draws_only P m _ _ (fun l hl ↦ ?_)
    rw [← am.const (-r)]
    exact μ.mono _ _ (fun i ↦ (h l hl i).1)
  · rw [← av.const r]
    refine draws_only P m _ _ (fun l hl ↦ ?_)
    exact am.bound (fun i ↦ (h l hl i).2)

theorem regain (au : IsAverage U) (am : IsAverage μ) (ap : IsAverage P) (H V : X → C → Bool)
    (G : X → List Y → C → Bool) (T : X → Rat)
    (ts : ∀ x, -1 ≤ T x ∧ T x ≤ 1) (h : ∀ x, 1/2 ≤ rate μ (H x))
    (k : ∀ x i, (draws P m fun l ↦ loss (H x i) (G x l i) (V x i)) ≤ e)
    (b : ∀ l, l.length = m → ∀ i, let y := U fun x ↦ clip μ V G T x l i;
      -r ≤ y ∧ y ≤ r) :
    -(r+2*e) ≤ U T ∧ U T ≤ r+2*e := by
  let v (x : X) := draws P m fun l ↦ μ (clip μ V G T x l)
  have diff := single (m:=m) (e:=e) am ap H V G T
  have l := U.mono (fun _ ↦ -(2*e)) (fun x ↦ T x - v x)
    (fun x ↦ (diff x (ts x) (h x) (k x)).1)
  have u := U.mono (fun x ↦ T x - v x) (fun _ ↦ 2*e)
    (fun x ↦ (diff x (ts x) (h x) (k x)).2)
  rw [U.sub,au.const] at l u
  have eq : U v = draws P m fun l ↦ μ fun i ↦ U fun x ↦ clip μ V G T x l i := by
    unfold v
    rw [au.swap]
    exact (draws P m).congr fun _ ↦ au.swap _ _
  have t := average_interval (r:=r) (m:=m) am ap (fun l i ↦ U fun x ↦ clip μ V G T x l i) b
  rw [← eq] at t
  grind

end Branching.Program.Three.Probe
