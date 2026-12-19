import PaperAccuracy
import PaperTrajectories
import PaperMenuState
import PaperAlternativeLimits
import PaperLayers
import PaperBitTime
import PaperExactDegree
import PaperBinaryRank

/-! Traverse the constants used in selected proof bodies, independently of
the import graph. The main verifier audits the printed types and axioms. -/

open Lean Branching.Program.Paper in
run_cmd do
  let env ← getEnv
  let tests : List (Name × List Name) := [
    (``Transcript.one_record,
      [``Transcript.two_trees, ``Transcript.see]),
    (``Read.coloring,
      [``Read.count_three, ``Read.union3, ``Read.one_block, ``Read.block_tail, ``Read.ratio,
       ``Read.weight, ``Read.mean_lower, ``Read.count_visits, ``Read.survive_mean,
       ``Read.color_tail, ``Read.lower_tail, ``Read.expectation, ``Read.holder,
       ``Read.integrate, ``Read.single, ``Read.padded]),
    (``menu_state,
      [``capacity_log, ``same_logs, ``Branching.Program.Quartic.Thin.Menu.normalize]),
    (``dense_limit,
      [``penalty_zero, ``alternatives, ``dense_time]),
    (``unsampled_limit,
      [``penalty_zero, ``alternatives, ``extra_bound, ``unsampled_time]),
    (``Layers.polynomial_width,
      [``Layers.capacity, ``Layers.polynomial_space, ``growth_limit]),
    (``ANF.exact_degree,
      [``ANF.unique, ``ANF.expand, ``ANF.anf, ``ANF.pair, ``quartic_degree]),
    (``BinaryRank.binary_rank,
      [``BinaryRank.factor, ``Branching.Weighted.weighted_rank]),
    (``Unary.polynomial_bits,
      [``Unary.split_spec, ``Unary.bitAt_spec, ``Unary.logScan_spec, ``Unary.shift_spec,
       ``Unary.merge_spec, ``Unary.merge_work, ``Unary.shift_work, ``Unary.log_work,
       ``Unary.test_work, ``Unary.primitive_eq, ``Unary.input_eq, ``Unary.scan_bound,
       ``Unary.setup, ``Unary.sound, ``Unary.cost_bound])]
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
