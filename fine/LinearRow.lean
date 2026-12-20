import Endpoint
import ReviewZero

/-! Recover a positive Y word by storing all but one of its bits.
The selected position is visible in the image unit vector. -/
noncomputable section
namespace Branching.Program.Paper.LinearSlice
open Family Family.Formula Family.Canonical TraceBias TraceBias.Block Witness UnitRow
open scoped Classical
attribute [local instance] Canonical.irr Canonical.charTwo

variable {N : ℕ}

theorem linear_Y (hn : 4096 ≤ N/5) (x : Bits (Fin N)) :
    quartic N x = parity (left N) (fun i ↦ x i && row i x) := by
  let m := degree N
  let u := rows N
  let z := right N
  let f := (Canonical.table N).point
  have period := periodic N
  rw [(quartic_degree hn).1,eval,Family.Formula.gates,terms,parity_map,parity_cross]
  let g (k : Fin N) := tr m ((if x k then pole f k x z else 0) * (pole f k x u)^3)
  have eq : ∀ k, g k = parity (Finite.cross z (Finite.cross u u)) (fun a ↦
      gate x (coeff m f (k,a),k,a)) := by
    intro k
    simp only [parity_cross]
    exact full_row period f x k u z
  rw [← parity_congr (left N) _ _ eq]
  apply parity_congr
  intro k
  cases e : x k
  · simp only [g,e,Bool.false_eq_true,↓reduceIte,Bool.false_and]
    rw [zero_mul,tr_zero period]
  · simp [g,e,row,hit,f,u,z,m]

theorem independent (x y : Bits (Fin N)) (h : ∀ k, k ∉ left N → x k = y k)
    (i : Fin N) : row i x = row i y := by
  obtain ⟨_,dw,uw⟩ := List.nodup_append.mp (ANF.blocks N)
  obtain ⟨_,_,yz⟩ := List.nodup_append.mp dw
  unfold row
  congr 1
  · exact unchanged (fun a ha ↦ h _ (fun m ↦ uw a ha a (by simp [m]) rfl))
  · exact unchanged (fun a ha ↦ h _ (fun m ↦ yz a m a ha rfl))

theorem detectable (hn : 4096 ≤ N/5) {x : Bits (Fin N)} (h : quartic N x = true) :
    ∃ i ∈ left N, row i x = true := by
  rw [linear_Y hn] at h
  by_contra! bad
  have off := ZeroSlice.parity_false (left N) (fun i ↦ x i && row i x) (fun i hi ↦ by
    have e := bad i hi
    have z : row i x = false := by cases a : row i x <;> simp_all
    simp [z])
  simp [off] at h

theorem same_parity {I : Type} (l : List I) (f g : I → Bool)
    (off : ∀ k ∈ l, f k = g k) : parity l f = parity l g := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    rw [parity,parity,off k (by simp),ih (fun _ h ↦ off _ (List.mem_cons_of_mem _ h))]

theorem recover {I : Type} (l : List I) (nd : l.Nodup) (i : I) (hi : i ∈ l)
    (f g : I → Bool) (off : ∀ k, k ≠ i → f k = g k)
    (eq : parity l f = parity l g) : f i = g i := by
  induction l with
  | nil => simp at hi
  | cons k l ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp nd
    rw [parity,parity] at eq
    rcases List.mem_cons.mp hi with e|e
    · subst k
      have w := same_parity l f g (fun k hk ↦ off _ (fun e ↦ a (e ▸ hk)))
      rw [w] at eq
      cases h : parity l g <;> simp [h] at eq <;> exact eq
    · rw [off k (fun z ↦ a (z.symm ▸ e))] at eq
      apply ih b e
      cases h : g k <;> simp [h] at eq <;> exact eq

theorem unique (hn : 4096 ≤ N/5) {x y : Bits (Fin N)} (i : Fin N) (hi : i ∈ left N)
    (pivot : row i x = true) (hx : quartic N x = true) (hy : quartic N y = true)
    (off : ∀ k, k ≠ i → x k = y k) : x = y := by
  have eq := independent x y (fun k h ↦ off _ (fun e ↦ h (e.symm ▸ hi)))
  have nd := (List.nodup_append.mp (List.nodup_append.mp (ANF.blocks N)).2.1).1
  have e := recover _ nd i hi (fun k ↦ x k && row k x) (fun k ↦ y k && row k y)
    (fun k hk ↦ by rw [off k hk,eq k]) (by rw [← linear_Y hn,← linear_Y hn,hx,hy])
  funext k
  by_cases a : k = i
  · subst k
    simpa [← eq i,pivot] using e
  exact off k a

end Branching.Program.Paper.LinearSlice
end
