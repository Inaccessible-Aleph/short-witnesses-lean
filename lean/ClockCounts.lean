import ClockChart
noncomputable section
namespace Branching.Program.Strong
open Branching.TraceBias Branching.TraceBias.Cube Branching.Program.Dyadic
open Certificate Sample Information Witness Witness.Graph Branching.Program ClockEntropy
open scoped Classical

open Logarithm
variable {K : Type} {p j d : ℕ}

theorem select_size (P : Parts K) (T : ℕ → Test K) (rs : List ℕ) {ls : List (Bits K)}
    (nd : ls.Nodup) (pa : ∀ x ∈ ls, ∀ y ∈ ls, parityIn P.u x = parityIn P.u y)
    (h : 2*j ≤ P.u.length) (hp : 2 ≤ p) (hj : 2 ≤ j)
    (v : tiny (p*j)*card ls ≤ separated P.u T rs ls j (j/2)) :
    ∃ s, 0 < s ∧ 2*s ≤ p*j ∧ j ≤ 4*s ∧
        card ls ≤ big (4*(p*j))*hits P T rs ls s := by
  have mem : j/2 ∈ windows j (j/2) := in_windows.mpr ⟨le_rfl,by omega⟩
  obtain ⟨s,hs,z⟩ := maximize _ (List.ne_nil_of_mem mem) (hits P T rs ls)
  obtain ⟨lb,ub⟩ := in_windows.mp hs
  have pj := Nat.mul_le_mul_right j hp
  refine ⟨s,by omega,by omega,by omega,?_⟩
  have a := count_le _ _ (fun _ ↦ hits P T rs ls s) z
  rw [constant] at a
  have hn : 0 ≤ hits P T rs ls s :=
    (Mass.count ls).nonneg fun _ ↦ (layer _ _).nonneg fun _ ↦
      (layer _ _).nonneg fun _ ↦ ind_pos _
  have c := mul_le_mul_of_nonneg_right (le_windows j (j/2)) hn
  have q := mul_le_mul_of_nonneg_left (a.trans c) (big_nn (3*j))
  rw [← mul_assoc,big_prod] at q
  have r := mul_le_mul_of_nonneg_left (v.trans ((many_hits P T rs nd pa h).trans q))
    (big_nn (p*j))
  rw [← mul_assoc, tiny, mul_inv_cancel₀ (big_pos _).ne',one_mul,← mul_assoc,big_prod] at r
  exact r.trans (mul_le_mul_of_nonneg_right (big_mono (by omega)) hn)

open Real
theorem density_iff (D : Slice K p) :
    big D.all.length ≤ big d * card D.ls ↔ D.model.delta ≤ d := by
  have pos : 0 < (D.ls.length:ℝ) := by exact_mod_cast List.length_pos_of_ne_nil D.ne
  have aux : big D.all.length ≤ big d * card D.ls ↔
      (2:ℝ)^D.all.length ≤ 2^d*D.ls.length := by
    rw [big_cast,big_cast,card]
    norm_cast
  rw [aux, ← logb_le_logb (by norm_num : (1:ℝ)<2) (by positivity) (by positivity),
    logb_mul (by positivity) pos.ne',logb_pow,logb_pow]
  have two : logb 2 2 = 1 := div_self (log_pos (by norm_num : (1:ℝ)<2)).ne'
  rw [two,mul_one,mul_one,Model.delta,ClockEntropy.bits,show D.model.X = D.words from rfl,
    D.wc,sub_le_iff_le_add]
end Branching.Program.Strong
end
