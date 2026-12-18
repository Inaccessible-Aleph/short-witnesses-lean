import FieldFamily
import Mathlib.FieldTheory.PrimitiveElement

/-! A unique field recipe without any basis choices in the output bit.
The first code is characterized by bounded trial division. -/
namespace Branching.Program.Family.Canonical

open Polynomial
noncomputable section

abbrev Poly := Polynomial (ZMod 2)

/-- Bit zero is the constant coefficient. -/
def decode (w t : ℕ) : Poly :=
  ∑ i ∈ Finset.range w, C (if t.testBit i then (1 : ZMod 2) else 0) * X^i

theorem digits_onto (w : ℕ) : Function.Surjective (digits (N:=2^w) w) := by
  have h : Function.Bijective (digits (N:=2^w) w) := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    exact ⟨digits_injective (Nat.le_refl _),by simp [ZMod.card]⟩
  exact h.2

theorem decode_onto {w : ℕ} (p : Poly) (hp : p.natDegree < w) :
    ∃ t < 2^w, decode w t = p := by
  obtain ⟨i,e⟩ := digits_onto w (fun j ↦ p.coeff j.val)
  refine ⟨i.val,i.isLt,?_⟩
  apply Eq.trans _ (p.as_sum_range_C_mul_X_pow' hp).symm
  refine Finset.sum_congr rfl ?_
  intro j hj
  have h : (if i.val.testBit j then (1 : ZMod 2) else 0) = p.coeff j :=
    congrFun e ⟨j,Finset.mem_range.mp hj⟩
  rw [h]

theorem available (N : ℕ) : ∃ p : Poly, p.Monic ∧ p.natDegree = degree N ∧ Irreducible p := by
  let b := Field.powerBasisOfFiniteOfSeparable (ZMod 2) (BinaryField N)
  refine ⟨minpoly (ZMod 2) b.gen,minpoly.monic b.isIntegral_gen,?_,
    minpoly.irreducible b.isIntegral_gen⟩
  rw [b.natDegree_minpoly,←b.finrank]
  exact GaloisField.finrank 2 (degree_pos N)

/-- Only divisors of degree at most half the target degree need be tried. -/
def trial (m : ℕ) (p : Poly) : Prop :=
  p.Monic ∧ p.natDegree = m ∧ ∀ j < 2^(m/2+1),
    let q := decode (m/2+1) j
    q.Monic → 0 < q.natDegree → q.natDegree ≤ m/2 → p %ₘ q ≠ 0

theorem trial_iff {m : ℕ} (hm : 0 < m) (p : Poly) :
    trial m p ↔ p.Monic ∧ p.natDegree = m ∧ Irreducible p := by
  have criterion (a : p.Monic) (e : p.natDegree = m) :=
    irreducible_iff_lt_natDegree_lt a.ne_zero (not_isUnit_of_natDegree_pos p (e.symm ▸ hm))
  constructor
  · rintro ⟨a,e,h⟩
    refine ⟨a,e,(criterion a e).mpr ?_⟩
    intro q b r d
    rw [e] at r
    obtain ⟨u,v⟩ := Finset.mem_Ioc.mp r
    obtain ⟨j,l,k⟩ := decode_onto q (Nat.lt_succ_of_le v)
    have step := h j l
    dsimp only at step
    rw [k] at step
    exact step b u v ((modByMonic_eq_zero_iff_dvd b).mpr d)
  · rintro ⟨a,e,h⟩
    refine ⟨a,e,?_⟩
    intro j _ q b u v z
    apply (criterion a e).mp h q b
    · rw [e]
      exact Finset.mem_Ioc.mpr ⟨u,v⟩
    · exact (modByMonic_eq_zero_iff_dvd b).mp z

def accepts (N t : ℕ) : Prop :=
  t < 2^(degree N+1) ∧ trial (degree N) (decode (degree N+1) t)

theorem found (N : ℕ) : ∃ t, accepts N t := by
  obtain ⟨p,a,e,r⟩ := available N
  obtain ⟨t,l,k⟩ := decode_onto (w:=degree N+1) p (by omega)
  exact ⟨t,l,k.symm ▸ (trial_iff (Nat.pos_of_ne_zero (degree_pos N)) p).mpr ⟨a,e,r⟩⟩

open scoped Classical in
def first (N : ℕ) := Nat.find (found N)

theorem first_accepted (N : ℕ) : accepts N (first N) := by
  classical
  exact Nat.find_spec (found N)

theorem first_le (N t : ℕ) (h : accepts N t) : first N ≤ t := by
  classical
  exact Nat.find_min' (found N) h

theorem search_budget (N : ℕ) (hn : 5 ≤ N) :
    first N < 2^(degree N+1) ∧ 2^(degree N+1) ≤ 4*N ∧
    2^(degree N/2+1) ≤ 4*N := by
  have h : 2^(degree N+1) ≤ 4*N := by
    have a := minimal (N:=N) (by omega)
    have b : degree N = degree N - 1 + 1 := by unfold degree; omega
    rw [Nat.pow_succ]
    have c := congrArg (fun k ↦ 2^k) b
    rw [Nat.pow_succ] at c
    omega
  exact ⟨(first_accepted N).1,h,le_trans (Nat.pow_le_pow_right (by decide) (by omega)) h⟩

def modulus (N : ℕ) := decode (degree N+1) (first N)

theorem modulus_spec (N : ℕ) :
    (modulus N).Monic ∧ (modulus N).natDegree = degree N ∧ Irreducible (modulus N) :=
  (trial_iff (Nat.pos_of_ne_zero (degree_pos N)) _).mp (first_accepted N).2

end
end Branching.Program.Family.Canonical
