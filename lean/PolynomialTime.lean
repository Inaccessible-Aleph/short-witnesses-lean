import TuringSimulation
import FieldOperations

/-! One finite controller and one polynomial for all inputs. Both
implementations give the very same digit. -/
namespace MachineComplexity
open Branching.Program TuringSimulation

theorem complexity :
    ∃ (p : Code) (states : List (PC p)) (d : ℕ),
      (∀ q : PC p, q ∈ states) ∧
      ∀ (N : ℕ) (x : Fin N → Bool),
        let b := Family.Canonical.quartic N x
        (∃ j ≤ (N+2)^d, (transition ⟨N,x⟩)^[j] (boot p,none) = final p b) ∧
        (∀ y, transition ⟨N,x⟩ (final p y) = final p y) ∧
        (FieldOperations.evaluate N x).val = b ∧ (FieldOperations.evaluate N x).safe ∧
        (FieldOperations.evaluate N x).ops ≤ 2*N^2 := by
  obtain ⟨p,d,h⟩ : ∃ (p : Code) (d : ℕ), ∀ (N : ℕ) (x : Fin N → Bool),
      Halts p ⟨N,x⟩ (Family.Canonical.quartic N x) ((N+2)^d) :=
    ⟨machine Family.Uniform.fixedProgram,polynomial_time⟩
  obtain ⟨states,all⟩ := finite_control p
  exact ⟨p,states,d,all,fun N x ↦
    ⟨h N x,absorbing p ⟨N,x⟩,FieldOperations.quadratic N x⟩⟩

end MachineComplexity

open Lean Branching.Program in
run_cmd do
  let env ← getEnv
  let tests : List (Name × List Name) := [
    (``TuringSimulation.polynomial_time,
      [``TuringSimulation.exact_time, ``TuringSimulation.instruction, ``TuringSimulation.simulate, ``TuringSimulation.build, ``TuringSimulation.compile,
       ``TuringSimulation.cycle, ``TuringSimulation.advance_run, ``TuringSimulation.registers, ``TuringSimulation.primitive, ``TuringSimulation.P.xor,
       ``TuringSimulation.P.read, ``TuringSimulation.leftShift, ``TuringSimulation.P.log, ``TuringSimulation.P.half, ``TuringSimulation.P.parity,
       ``TuringSimulation.P.shr, ``TuringSimulation.P.timesPow, ``TuringSimulation.copy_run, ``TuringSimulation.repeat_run,
       ``TuringSimulation.Poly.power, ``Branching.Program.Family.Uniform.uniform_time]),
    (``FieldOperations.quadratic,
      [``FieldOperations.exact_cost, ``FieldOperations.direct_eq, ``FieldOperations.rows,
       ``FieldOperations.poles_eq, ``FieldOperations.sum_ne, ``FieldOperations.frob_eq, ``FieldOperations.tally_eq])]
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
        if required.contains c || (`Branching.Program).isPrefixOf c then
          stack := c :: stack
    for n in required do
      unless seen.contains n do throwError "{root} does not reach {n}"
