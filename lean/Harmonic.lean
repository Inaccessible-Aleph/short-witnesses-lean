import LayerMean

/-!
# Harmonic averaging and deterministic disclosure

Summing the fixed-layer inequalities over a range of sizes makes the
total-correlation correction telescope. A single next test, independent
of both the erasure set and all previously observed answers, can be chosen.
-/
namespace Branching.Program.Information

open TraceBias Certificate Logarithm Sample Color Branching.Program.Dyadic
open scoped Classical

variable {K I : Type} {n k j s a w b p : Nat} {r : Rat}
variable {us : List K} {ls : List (Bits K)} {ps : List I}

theorem between (h : s ∈ List.range' a w) : a ≤ s ∧ s < a+w := by
  obtain ⟨i,hi,e⟩ := List.mem_range'.mp h
  omega

theorem telescope (a w : Nat) (f : Nat → Rat) :
    Mass.count (List.range' a w) (fun j ↦ f (j+1)-f j) = f (a+w)-f a := by
  induction w generalizing a with
  | zero => rw [List.range'_zero,Mass.count_nil,Nat.add_zero]; grind
  | succ w ih =>
    rw [List.range'_succ,Mass.count_cons,ih,show a+1+w=a+w.succ by omega]
    grind

def harmonic (a w : Nat) := Mass.count (List.range' a w) (fun s ↦ (s:Rat)⁻¹)

theorem harmonic_join (a b c : Nat) :
    harmonic a (b+c) = harmonic a b + harmonic (a+b) c := by
  unfold harmonic
  rw [←List.range'_append,Nat.one_mul,count_join]

theorem harmonic_nn (ha : 0 < a) (w : Nat) : 0 ≤ harmonic a w := by
  unfold harmonic
  rw [←(Mass.count (List.range' a w)).zero]
  exact count_le _ _ _ (fun _ h ↦ Rat.le_of_lt (Rat.inv_pos.mpr (rn
    (Nat.lt_of_lt_of_le ha (between h).1))))

theorem harmonic_double (ha : 0 < a) : 1 ≤ 2*harmonic a a := by
  have h := count_le (List.range' a a) (fun _ ↦ ((a+a:Nat):Rat)⁻¹)
    (fun s ↦ (s:Rat)⁻¹) (fun s hs ↦ reciprocal
      (rn (Nat.lt_of_lt_of_le ha (between hs).1))
      (Rat.natCast_le_natCast.mpr (Nat.le_of_lt (between hs).2)))
  rw [constant,card,List.length_range'] at h
  have b := Rat.mul_inv_cancel ((a+a:Nat):Rat) (Rat.ne_of_gt (rn (show 0 < a+a by omega)))
  rw [Rat.natCast_add] at b h
  unfold harmonic
  grind

/-- Explicitly obtain any prescribed harmonic length. -/
theorem long_interval (ha : 0 < a) (j : Nat) :
    ∃ w : Nat, a+w=2^j*a ∧ (j:Rat) ≤ 2*harmonic a w := by
  induction j with
  | zero =>
    exact ⟨0,by simp,by have := harmonic_nn ha 0; grind⟩
  | succ j ih =>
    obtain ⟨w,e,h⟩ := ih
    refine ⟨w+(a+w),?_,?_⟩
    · rw [Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc,←e]
      omega
    rw [harmonic_join,Rat.natCast_add]
    have := harmonic_double (show 0 < a+w by omega)
    grind

variable (T : I → Test K) (rs : List I)

noncomputable def potential (us : List K) (ls : List (Bits K)) (k a w : Nat) :=
  Mass.count (List.range' a w) (term T rs us ls k)

theorem potential_nonneg (hk : 0 < k) (ha : 0 < a)
    (us : List K) (ls : List (Bits K)) (w : Nat) :
    0 ≤ potential T rs us ls k a w := by
  unfold potential
  rw [←(Mass.count (List.range' a w)).zero]
  exact count_le _ _ _ (fun s h ↦ Rat.mul_nonneg
    (Rat.le_of_lt (Rat.inv_pos.mpr (rn (Nat.lt_of_lt_of_le ha (between h).1))))
    (rate_nonneg T rs hk us ls (Nat.succ_pos s)))

theorem locate (ha : 0 < a) (pos : 0 < harmonic a w)
    (e : harmonic a w*card ls ≤ 4*big p*potential T rs us ls k a w) :
    ∃ j, a < j ∧ j ≤ a+w ∧ (j:Rat)*card ls ≤ 4*big p*H T rs us ls k j := by
  have ne : List.range' a w ≠ [] := by
    intro h
    unfold harmonic at pos
    rw [h,Mass.count_nil] at pos
    grind
  obtain ⟨s,m,g⟩ := Witness.Graph.maximize _ ne (fun i ↦ rate T rs us ls k (i+1))
  have u : potential T rs us ls k a w ≤ harmonic a w*rate T rs us ls k (s+1) := by
    unfold potential harmonic
    rw [←Mass.right]
    exact count_le _ _ _ (fun i hi ↦ Rat.mul_le_mul_of_nonneg_left (g i hi)
      (Rat.le_of_lt (Rat.inv_pos.mpr (rn (Nat.lt_of_lt_of_le ha (between hi).1)))))
  have z := Rat.mul_le_mul_of_nonneg_left u
    (Rat.mul_nonneg (show (0:Rat) ≤ 4 by decide) (big_nn p))
  have v : card ls ≤ 4*big p*rate T rs us ls k (s+1) := by
    apply Rat.le_of_mul_le_mul_left _ pos
    grind
  have f := between m
  refine ⟨s+1,by omega,by omega,?_⟩
  rw [rescale T rs us ls k (Nat.succ_pos s)]
  have b := Rat.mul_le_mul_of_nonneg_left v (Rat.le_of_lt (s_pos s))
  grind

end Branching.Program.Information
