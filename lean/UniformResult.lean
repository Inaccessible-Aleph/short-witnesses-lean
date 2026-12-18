import UniformProgram
import Executable

/-! A single fixed algorithm computes the same Boolean function as in
MainResults. The input port returns one bit, and all primitive operations
are on words of logarithmic length. -/
namespace Branching.Program.Family.Uniform

open Code Canonical Formula TraceBias.Block Rename
attribute [local instance] Canonical.irr Canonical.charTwo
variable {N : ℕ}

theorem chosen_correct (N : ℕ) : chosen N = modulusWord N := by
  apply chosen_eq
  rw [code_first]
  exact (first_accepted N).1

theorem bits_at (x : Fin N → Bool) (i : Fin N) :
    bit x i.val = digit (x i) := by simp [bit,i.isLt]

theorem value_accum (N : ℕ) (f : ℕ → ℕ) (b l : ℕ) :
    element N (accum f b l) =
      ((List.range' b l).map (fun i ↦ element N (f i))).sum := by
  induction l with
  | zero => simp [accum,value_zero]
  | succ l ih =>
    rw [accum,value_xor,ih,List.range'_1_concat,List.map_append,List.sum_append]
    simp

theorem over_block (x : Fin N → Bool) (i : Fin N) (s : List (Fin N)) (b l : ℕ)
    (e : s.map Fin.val = List.range' b l) :
    element N (rowSum x i b l) = poles (s.map (table N).point)
      (extend (table N).point x) ((table N).point i) := by
  rw [rowSum,value_accum,←e,List.map_map,part_sum (table N).inj]
  congr 1
  apply List.map_congr_left
  intro j _
  simp only [Function.comp_apply,summand,bits_at,part,chosen_correct]
  cases x j <;> simp [digit,value_weight,value_zero]

theorem value_row (x : Fin N → Bool) (i : Fin N) :
    element N (row x i) =
      (if (extend (table N).point x) ((table N).point i)
       then poles ((right N).map (table N).point) (extend (table N).point x) ((table N).point i)
       else 0) *
       (poles ((rows N).map (table N).point) (extend (table N).point x)
         ((table N).point i))^3 := by
  rw [←over_block x i _ _ _ (right_vals N),←over_block x i _ _ _ (row_vals N),
    extend_on (f:=(table N).point) (fun h ↦ (table N).inj h),row,bits_at]
  cases x i <;> simp [digit,cube,chosen_correct,value_zero,value_times,pow_succ]

theorem value_mainSum (x : Fin N → Bool) :
    element N (mainSum x) =
    let y := extend (table N).point x
    ((table N).parts.y.map (fun i ↦
      (if y i then poles (table N).parts.z y i else 0) *
        (poles (table N).parts.u y i)^3)).sum := by
  have hu : (table N).parts.u = (rows N).map (table N).point := by
    rw [rows,List.map_take]
    rfl
  have hy : (table N).parts.y = (left N).map (table N).point := by
    rw [left,rest,List.map_take,List.map_drop]
    rfl
  have hz : (table N).parts.z = (right N).map (table N).point := by
    rw [right,rest,List.map_drop,List.map_drop]
    rfl
  rw [mainSum,value_accum,←left_vals,hu,hy,hz]
  simp only [List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  exact value_row x i

theorem answer_correct (x : Fin N → Bool) : answer x = quartic N x := by
  by_cases h : 5 ≤ N
  · rw [formula h,Chart.bit,Parts.output,answer,chosen_correct,
      trace_correct (mainSum_small x),value_mainSum]
  · have e : N/5 = 0 := by omega
    have z : ∀ i, traceSteps (chosen N) 0 i = 0 := by
      intro i
      apply value_inj (trace_fit N (Nat.two_pow_pos _) i) (Nat.two_pow_pos _)
      rw [chosen_correct,value_trace,value_zero]
      exact (Weighted.tot_congr (g:=fun _ ↦ (0 : K N)) (fun j _ ↦ by
        rw [zero_pow (Nat.two_pow_pos j).ne'])).trans (Weighted.tot_empty _)
    rw [small (Nat.lt_of_not_le h),answer,mainSum,e,accum,z]
    rfl

theorem program_depth : fixedProgram.depth = 33 := by decide

theorem uniform_time (x : Fin N → Bool) (r : Env) :
    fixedProgram.eval x r = digit (quartic N x) ∧
    fixedProgram.steps x r ≤ (2*(2*(N+1))^4+4)^33 := by
  rw [←answer_correct,←program_depth]
  exact ⟨fixed_eval x r,fixed_steps x r⟩

end Branching.Program.Family.Uniform
