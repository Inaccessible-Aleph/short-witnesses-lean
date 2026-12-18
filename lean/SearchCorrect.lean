import PolynomialMachine

/-! The bounded executable search picks exactly the canonical irreducible. -/
namespace Branching.Program.Family.Code

open Polynomial Canonical
variable {a m N : ℕ}

theorem candidate_iff (m a : ℕ) : candidate m a = true ↔ trial m (word a) := by
  simp only [candidate,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_range,Bool.or_eq_true]
  constructor
  · rintro ⟨⟨ha,e⟩,tests⟩
    obtain ⟨mon,deg⟩ := word_monic ha
    refine ⟨mon,deg.trans e,?_⟩
    intro j hj
    rw [decode_eq hj]
    dsimp only
    intro hmon pos _ vanish
    have ne : j ≠ 0 := mt word_eq_zero.mpr hmon.ne_zero
    rw [(word_monic ne).2] at pos
    have big : 2 ≤ j := (Nat.le_log2 ne).mp pos
    apply (tests j hj).resolve_left (Nat.not_lt.mpr big)
    rw [←word_eq_zero,polynomial_rem _ ne]
    exact vanish
  · rintro ⟨mon,e,tests⟩
    have ha : a ≠ 0 := mt word_eq_zero.mpr mon.ne_zero
    refine ⟨⟨ha,(word_monic ha).2.symm.trans e⟩,?_⟩
    intro j hj
    by_cases small : j < 2
    · exact Or.inl small
    right
    have big := Nat.le_of_not_lt small
    have ne : j ≠ 0 := by omega
    obtain ⟨hmon,deg⟩ := word_monic ne
    have test := tests j hj
    rw [decode_eq hj] at test
    intro fail
    apply test hmon
    · rw [deg]
      exact (Nat.le_log2 ne).mpr big
    · rw [deg]
      exact Nat.le_of_lt_succ ((Nat.log2_lt ne).mpr hj)
    · rw [←polynomial_rem _ ne,fail,word_zero]

theorem accepts_iff (h : a < 2^(degree N+1)) :
    candidate (degree N) a = true ↔ accepts N a := by
  rw [candidate_iff,accepts,decode_eq h]
  exact (and_iff_right h).symm

theorem code_first (N : ℕ) : modulusCode (degree N) = first N := by
  have h := first_accepted N
  have e := least_min _ _ _ h.1 ((accepts_iff h.1).mpr h)
  apply Nat.le_antisymm e
  have b := Nat.lt_of_le_of_lt e h.1
  exact first_le N _ ((accepts_iff b).mp (least_spec _ _ b))

theorem code_modulus (N : ℕ) : word (modulusCode (degree N)) = modulus N := by
  rw [code_first,modulus,decode_eq (first_accepted N).1]

theorem code_size (N : ℕ) :
    modulusCode (degree N) ≠ 0 ∧ (modulusCode (degree N)).log2 = degree N := by
  have mon := (modulus_spec N).1
  rw [←code_modulus] at mon
  have ne : modulusCode (degree N) ≠ 0 := mt word_eq_zero.mpr mon.ne_zero
  refine ⟨ne,?_⟩
  rw [←(word_monic ne).2,code_modulus,(modulus_spec N).2.1]

end Branching.Program.Family.Code
