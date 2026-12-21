import PaperExactDegree

/-! On a unit Y-block one trace suffices. Three independent toggles in U,U,Z
take both values on every translate of their eight-point cube. -/
noncomputable section
namespace Branching.Program.Paper.UnitRow
open TraceBias TraceBias.Block Family Family.Formula Lean.Grind
open scoped Classical
variable {N m : ℕ} {I A : Type} [Lean.Grind.Field A] [IsCharP A 2]

def pole (f : I → A) (i : I) (x : Bits I) (s : List I) : A :=
  (s.map (part f x i)).sum

def hit (m : ℕ) (u z : A) := tr m (z * u^3)

theorem one_row (period : ∀ z : A, z^(2^m) = z) (f : I → A) (x : Bits I)
    (i : I) (u y z : List I) (nd : y.Nodup) (mem : i ∈ y)
    (unit : ∀ k ∈ y, x k = true ↔ k = i) :
    eval (terms m f u y z) x = hit m (pole f i x u) (pole f i x z) := by
  unfold eval terms
  rw [parity_map,parity_cross]
  let g (k : I) := tr m ((if x k then pole f k x z else 0) * (pole f k x u)^3)
  have eq : ∀ k, g k = parity (Finite.cross z (Finite.cross u u)) (fun a ↦
      gate x (coeff m f (k,a),k,a)) := by
    intro k
    simp only [parity_cross]
    exact full_row period f x k u z
  rw [← parity_congr y _ _ eq]
  have gi : g i = hit m (pole f i x u) (pole f i x z) := by
    simp [g,(unit i mem).mpr rfl,hit]
  rw [← gi]
  have off (k) (hk : k ∈ y) (h : k ≠ i) : g k = false := by
    have e : x k = false := Bool.eq_false_iff.mpr (mt (unit k hk).mp h)
    simp only [g,e,Bool.false_eq_true,↓reduceIte]
    rw [show (0:A) * (pole f k x u)^3 = 0 by grind,tr_zero period]
  clear eq unit gi
  suffices h : ∀ s : List I, s.Nodup → s ⊆ y →
      parity s g = if i ∈ s then g i else false by simpa [mem] using h y nd (by simp)
  intro s hs sub
  induction s with
  | nil => simp [parity]
  | cons k s ih =>
    obtain ⟨n,d⟩ := List.nodup_cons.mp hs
    rw [parity,ih d (fun _ a ↦ sub (List.mem_cons_of_mem _ a))]
    by_cases e : k = i
    · subst k; simp [n]
    · simp [off k (sub (by simp)) e,Ne.symm e]

def flip (k : I) (x : Bits I) : Bits I := fun t ↦ if t = k then !(x k) else x t

omit [IsCharP A 2] in
theorem unchanged {f : I → A} {i : I} {x y : Bits I} {s : List I}
    (h : ∀ a ∈ s, x a = y a) : pole f i x s = pole f i y s := by
  unfold pole
  congr 1
  exact List.map_congr_left (fun j hj ↦ by simp [part,h j hj])

omit [IsCharP A 2] in
theorem miss {f : I → A} {i k : I} {x : Bits I} {s : List I}
    (h : k ∉ s) : pole f i (flip k x) s = pole f i x s :=
  unchanged (fun a ha ↦ by simp [flip,show a ≠ k from fun e ↦ h (e ▸ ha)])

theorem change_pole (f : I → A) (i k : I) (x : Bits I) {s : List I}
    (nd : s.Nodup) (mem : k ∈ s) :
    pole f i (flip k x) s = pole f i x s + weight f i k := by
  induction s with
  | nil => simp at mem
  | cons j s ih =>
    obtain ⟨ne,d⟩ := List.nodup_cons.mp nd
    change part f (flip k x) i j + pole f i (flip k x) s =
      part f x i j + pole f i x s + weight f i k
    by_cases h : j = k
    · subst j
      rw [miss ne]
      cases e : x k <;> simp [part,flip,e] <;> grind
    · rw [ih d ((List.mem_cons.mp mem).resolve_left (Ne.symm h)),
        show part f (flip k x) i j = part f x i j by simp [part,flip,h]]
      grind

theorem mixed (per : ∀ z : A, z^(2^m) = z) (z u a b c : A) (v : Bool)
    (h : ∀ y ∈ [u,u+a,u+b,u+a+b], hit m y z ≠ v ∧ hit m y (z+c) ≠ v) :
    (tr m (c*a^2*b) ^^ tr m (c*b^2*a)) = false := by
  have e (y) (hy : y ∈ [u,u+a,u+b,u+a+b]) : tr m (c*y^3) = false := by
    have t : hit m y z = hit m y (z+c) := by
      obtain ⟨l,r⟩ := h y hy
      cases v <;> simp_all only [Bool.not_eq_true,Bool.not_eq_false]
    rw [show c*y^3 = z*y^3+(z+c)*y^3 by grind,tr_add per]
    change (hit m y z ^^ hit m y (z+c)) = false
    rw [t,Bool.xor_self]
  rw [← tr_add per,show c*a^2*b+c*b^2*a =
    c*u^3+c*(u+a)^3+c*(u+b)^3+c*(u+a+b)^3 by grind]
  rw [tr_add per,tr_add per,tr_add per,e _ (by simp),e _ (by simp),
    e _ (by simp),e _ (by simp)]
  rfl

end Branching.Program.Paper.UnitRow
end
