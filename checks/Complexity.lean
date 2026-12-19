import PaperHeadTime
import PaperFieldCost

/-! One finite controller and one polynomial for all inputs. Both
implementations give the very same digit. -/
namespace Independent
open Branching.Program Branching.Program.Paper Head

theorem complexity :
    ∃ (p : Code) (states : List (PC p)) (d : ℕ),
      (∀ q : PC p, q ∈ states) ∧
      ∀ (N : ℕ) (x : Fin N → Bool),
        let b := Family.Canonical.quartic N x
        (∃ j ≤ (N+2)^d, (transition ⟨N,x⟩)^[j] (boot p,none) = final p b) ∧
        (∀ y, transition ⟨N,x⟩ (final p y) = final p y) ∧
        (DirectCost.evaluate N x).val = b ∧ (DirectCost.evaluate N x).safe ∧
        (DirectCost.evaluate N x).ops ≤ 2*N^2 := by
  obtain ⟨p,d,h⟩ : ∃ (p : Code) (d : ℕ), ∀ (N : ℕ) (x : Fin N → Bool),
      Halts p ⟨N,x⟩ (Family.Canonical.quartic N x) ((N+2)^d) :=
    ⟨machine Family.Uniform.fixedProgram,polynomial_time⟩
  obtain ⟨states,all⟩ := finite_control p
  exact ⟨p,states,d,all,fun N x ↦
    ⟨h N x,absorbing p ⟨N,x⟩,DirectCost.quadratic N x⟩⟩

#check complexity
#print axioms complexity

end Independent

open Lean Branching.Program.Paper in
run_cmd do
  let env ← getEnv
  let tests : List (Name × List Name) := [
    (``Head.polynomial_time,
      [``Head.exact_time, ``Head.instruction, ``Head.simulate, ``Head.build, ``Head.compile,
       ``Head.cycle, ``Head.advance_run, ``Head.registers, ``Head.primitive, ``Head.P.xor,
       ``Head.P.read, ``Head.leftShift, ``Head.P.log, ``Head.P.half, ``Head.P.parity,
       ``Head.P.shr, ``Head.P.timesPow, ``Head.copy_run, ``Head.repeat_run,
       ``Head.Poly.power, ``Branching.Program.Family.Uniform.uniform_time]),
    (``DirectCost.quadratic,
      [``DirectCost.exact_cost, ``DirectCost.direct_eq, ``DirectCost.rows,
       ``DirectCost.poles_eq, ``DirectCost.sum_ne, ``DirectCost.frob_eq, ``DirectCost.tally_eq])]
  for (root, required) in tests do
    let mut seen : NameSet := {}
    let mut stack := [root]
    while !stack.isEmpty do
      let n :: tail := stack | break
      stack := tail
      if seen.contains n then continue
      seen := seen.insert n
      let some info := env.checked.get.find? n | throwError "Unknown declaration {n}"
      let some body := info.value? true | continue
      for c in body.getUsedConstants do
        if required.contains c || (`Branching.Program.Paper).isPrefixOf c then
          stack := c :: stack
    for n in required do
      unless seen.contains n do throwError "{root} does not reach {n}"
    IO.println s!"{root} reaches {required.length} required declarations."
