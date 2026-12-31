import Lean.CoreM
import Lean.Replay
open Lean

/- A stand-alone diagnostic, run with lean --run. Recheck object contents in a
   kernel extended only with upstream imports. This program is outside the proof
   environment and is never imported by any of the proof files. -/
def closureOf (db : Std.HashMap Name ConstantInfo) (root : Name) : IO NameSet := do
  let mut stack := [root]
  let mut reached : NameSet := {}
  while !stack.isEmpty do
    let n :: rest := stack | break
    stack := rest
    if reached.contains n then continue
    let some info := db[n]? | continue
    reached := reached.insert n
    if let some val := info.value? true then
      for p in val.getUsedConstants do
        if db.contains p then stack := p :: stack
  return reached

def checkAxioms (K : Kernel.Environment) (seeds : NameSet) : IO Unit := do
  let mut visited : NameSet := {}
  let mut axioms : NameSet := {}
  let mut stack := seeds.toList
  while !stack.isEmpty do
    let h::tail := stack | break
    stack := tail
    if visited.contains h then continue
    visited := visited.insert h
    let some c := K.find? h | throw <| IO.userError s!"missing declaration {h}"
    if c.isAxiom then axioms := axioms.insert h
    for j in c.getUsedConstantsAsSet do
      if !visited.contains j then stack := j :: stack
  IO.println s!"theorem roots {seeds.toList.length}, visited {visited.toList.length}"
  for ax in axioms do
    IO.println s!"axiom {ax}"
    unless [`propext,`Classical.choice,`Quot.sound].contains ax do
      throw <| IO.userError s!"unexpected axiom {ax}"

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let scope := args.headD ""
  let expected ← match scope with
    | "main" => pure 316
    | "bjs" => pure 81
    | "all" => pure 384
    | _ => throw (IO.userError "choose main, bjs or all")
  let path : System.FilePath := (args.drop 1).headD "objects"
  let mut project : NameSet := {}
  let mut upstream : NameSet := {}
  let mut db : Std.HashMap Name ConstantInfo := {}
  let mut omitted := 0
  let mut files := 0
  let mut duplicates := #[]
  let mut proofs := 0
  let extra : System.FilePath := (args.drop 2).headD "applications"
  let additional ← if scope == "main" then pure #[] else extra.readDir
  for file in (← path.readDir) ++ additional do
    if !file.fileName.endsWith ".olean" then continue
    let name := (file.fileName.dropEnd 6).toString.toName
    project := project.insert name
    files := files + 1
    let parts ← readModuleDataParts #[file.path]
    if h : 0 < parts.size then
      let (md,_) := parts[0]
      if md.isModule then throw (IO.userError "unexpected split module")
      for entry in md.imports do upstream := upstream.insert entry.module
      for ci in md.constants do
        if ci.isUnsafe || ci.isPartial then omitted := omitted + 1
        match ci with
        | .axiomInfo _ => throw (IO.userError s!"project axiom {ci.name}")
        | .thmInfo _ => proofs := proofs + 1
        | _ => pure ()
        if let some other := db[ci.name]? then
          match ci, other with
          | .thmInfo val, .thmInfo prev =>
            unless val.type == prev.type && val.levelParams == prev.levelParams do
              throw (IO.userError s!"inconsistent duplicate {ci.name}")
            duplicates := duplicates.push val
          | _,_ => throw (IO.userError s!"unexpected duplicate {ci.name}")
        else
          db := db.insert ci.name ci
    else
      throw (IO.userError s!"unreadable {file.fileName}")
  IO.println s!"{files} modules, {proofs} theorem entries, {db.size} distinct constants"
  IO.println s!"{omitted} unsafe or partial entries excluded. {duplicates.size} repeated theorems."
  unless files == expected do throw (IO.userError "wrong object count")
  for val in duplicates, i in [:duplicates.size] do
    let key := Name.str `ReplayCopies s!"copy{i}"
    if db.contains key then throw (IO.userError "duplicate key")
    db := db.insert key (.thmInfo {val with name := key})
  let mut imports : Array Import := #[]
  for name in upstream do
    if !project.contains name then imports := imports.push {module := name}
  let init ← importModules imports {} 0 (loadExts := false)
  for name in project do
    if (init.getModuleIdx? name).isSome then throw (IO.userError s!"preloaded project {name}")
  for (name,_) in db do
    if (init.find? name).isSome then throw (IO.userError s!"preloaded constant {name}")
  let checked ← init.toKernelEnv.replay db
  for (name,val) in db do
    if !val.isUnsafe && !val.isPartial && (checked.find? name).isNone then
      throw (IO.userError s!"not replayed {name}")
  IO.println "PASS kernel replay of safe nonpartial declarations, no project axioms"
  let mut roots : NameSet := {}
  for (name,c) in db do
    if let .thmInfo _ := c then
      if !c.isUnsafe && !c.isPartial then roots := roots.insert name
  checkAxioms checked roots
  let coverage := [
    (`Branching.Program.Encoded.greatestPrimeLimit,
      [`Branching.Program.Encoded.greatestPrimeRate,
       `Branching.Program.Encoded.maximumCoverage,
       `Branching.Program.Encoded.HarmonicBound.Separation.Transfer.right_rate,
       `Branching.Program.Encoded.HarmonicBound.Separation.error_closed]),
    (`Branching.Program.Encoded.Optimum.labelDependence,
      [`Branching.Program.Encoded.Optimum.relabel,
       `Branching.Program.Encoded.Optimum.codebook,
       `Branching.Program.Encoded.Optimum.ordinaryEmpty,
       `Branching.Program.Encoded.Optimum.switchedCount,
       `Branching.Program.Encoded.Optimum.onlyLine,
       `Branching.Program.Encoded.Optimum.cost_formula]),
    (`Branching.Program.Encoded.Applications.sharedBudget,
      [`Branching.Program.Encoded.Applications.promiseCertificates,
       `Branching.Program.Encoded.Coding.acyclic,
       `Branching.Program.Encoded.Coding.accepts]),
    (`Branching.Program.Encoded.Optimum.codebook,
      [`Branching.Program.Encoded.Optimum.optimalVolume,
       `Branching.Program.Encoded.Optimum.lowerVolume,
       `Branching.Program.Encoded.Optimum.upperVolume,
       `Branching.Program.Encoded.Optimum.attained,
       `Branching.Program.Encoded.Optimum.necessary,
       `Branching.Program.Encoded.Optimum.nearMinimum,
       `Branching.Program.Encoded.Optimum.linearSlack,
       `Branching.Program.Encoded.Optimum.gap,
       `Branching.Program.Encoded.Optimum.replaceOne,
       `Branching.Program.Encoded.Optimum.deleteBound]),
    (`Branching.Program.Encoded.Applications.weightedGap,
      [`Branching.Program.Encoded.Sylvester.Weighted.digitMoment,
       `Branching.Program.Encoded.Sylvester.weightedAt,
       `Branching.Program.Encoded.HarmonicBound.Separation.profile]),
    (`Branching.Program.Encoded.Applications.weightedCoverage,
      [`Branching.Program.Encoded.Sylvester.Weighted.arbitraryCode,
       `Branching.Program.Encoded.Sylvester.Weighted.subcubeBound,
       `Branching.Program.Encoded.Sylvester.Weighted.largeProducts,
       `Branching.Program.Encoded.Sylvester.pairSum,
       `Branching.Program.Encoded.Sylvester.flatCharge,
       `Branching.Program.Encoded.Sylvester.flatBudget,
       `Branching.Program.Encoded.HarmonicBound.Separation.joint_charge,
       `Branching.Program.Encoded.Sylvester.weightedAt,
       `Branching.Program.Encoded.Sylvester.concentration,
       `Branching.Program.Encoded.Sylvester.compatibleBound,
       `Branching.Program.Encoded.Sylvester.outsideClass,
       `Branching.Program.Encoded.Sylvester.restoration,
       `Branching.Program.Encoded.Sylvester.orthogonality]),
    (`Branching.Program.Encoded.Sylvester.Weighted.ordinaryDigits,
      [`Branching.Program.Encoded.Sylvester.Weighted.largeProducts,
       `Branching.Program.Encoded.Sylvester.weightedAt,
       `Branching.Program.Encoded.Sylvester.flatCharge]),
    (`Branching.Program.Encoded.Sylvester.weightedAt,
      [`Branching.Program.Encoded.Sylvester.compatibleSquare,
       `Branching.Program.Encoded.Sylvester.correlation,
       `Branching.Program.Encoded.Sylvester.outsideClass,
       `Branching.Program.Encoded.Sylvester.concentration]),
    (`Branching.Program.Encoded.Applications.promiseCertificates,
      [`Branching.Program.Encoded.Coding.acyclic,
       `Branching.Program.Encoded.Coding.accepts]),
    (`Branching.Program.Encoded.Applications.upperGap,
      [`Branching.Program.Encoded.HarmonicBound.Separation.profile,
       `Branching.Program.Encoded.Sylvester.digitMoment,
       `Branching.Program.Encoded.Sylvester.pairBound]),
    (`Branching.Program.Encoded.Applications.sylvesterCoverage,
      [`Branching.Program.Encoded.Sylvester.arbitraryCode,
       `Branching.Program.Encoded.Sylvester.subcubeBound,
       `Branching.Program.Encoded.Sylvester.largeProducts,
       `Branching.Program.Encoded.HarmonicBound.Separation.joint_charge,
       `Branching.Program.Encoded.Sylvester.pairBound,
       `Branching.Program.Encoded.Sylvester.restoration,
       `Branching.Program.Encoded.Sylvester.matchingBound,
       `Branching.Program.Encoded.Sylvester.orthogonality]),
    (`Branching.Program.Encoded.Sylvester.ordinaryDigits,
      [`Branching.Program.Encoded.Sylvester.largeProducts,
       `Branching.Program.Encoded.Sylvester.pairSum,
       `Branching.Program.Encoded.Sylvester.correlation]),
    (`Branching.Program.Encoded.Applications.subcubes,
      [`Branching.Program.Encoded.HarmonicBound.Separation.Subcubes.meshulam,
       `Branching.Program.Encoded.HarmonicBound.Separation.Subcubes.product_bound,
       `Branching.Program.Encoded.HarmonicBound.Separation.Subcubes.subcover,
       `Branching.Program.Encoded.HarmonicBound.Separation.Subcubes.family,
       `Branching.Program.Encoded.HarmonicBound.Separation.Subcubes.pairs_bound,
       `Branching.Program.Encoded.HarmonicBound.Separation.golden_split,
       `Branching.Program.Encoded.HarmonicBound.Separation.joint_charge,
       `Branching.Program.Encoded.HarmonicBound.Separation.tangent,
       `Branching.Program.Encoded.HarmonicBound.Separation.deletions]),
    (`Branching.Program.Encoded.Applications.least_log,
      [`Branching.Program.Encoded.HarmonicBound.Separation.Transfer.choose_scale,
       `Branching.Program.Encoded.HarmonicBound.Separation.Transfer.choose_prime,
       `Branching.Program.Encoded.HarmonicBound.Separation.Transfer.least_pair,
       `Branching.Program.Encoded.HarmonicBound.PrimeWindows.finite_lower,
       `Branching.Program.Encoded.HarmonicBound.PrimeWindows.numerator,
       `Branching.Program.Encoded.HarmonicBound.PrimeWindows.budget_mix,
       `Branching.Program.Encoded.HarmonicBound.PrimeWindows.mixed_on]),
    (`Branching.Program.Encoded.Applications.common_rate,
      [`Branching.Program.Encoded.HarmonicBound.Separation.error_closed,
       `Branching.Program.Encoded.HarmonicBound.PrimeWindows.error_equal,
       `Branching.Program.Encoded.HarmonicBound.Separation.ordinary_rate,
       `Branching.Program.Encoded.HarmonicBound.Separation.normalized,
       `Branching.Program.Encoded.HarmonicBound.Separation.golden_moment]),
    (`Branching.Program.Encoded.Applications.edge_zero,
      [`Branching.Program.Encoded.HarmonicBound.Separation.Transfer.right_rate,
       `Branching.Program.Encoded.HarmonicBound.Separation.Transfer.greatest,
       `Branching.Program.Encoded.HarmonicBound.Separation.Transfer.at_edge,
       `Branching.Program.Encoded.HarmonicBound.Separation.normalized,
       `Branching.Program.Encoded.HarmonicBound.Separation.golden_moment,
       `Branching.Program.Encoded.HarmonicBound.Separation.golden_split]),
    (`Branching.Program.Encoded.Applications.optimum,
      [`Branching.Program.Encoded.Optimum.attained,
       `Branching.Program.Encoded.Optimum.necessary,
       `Branching.Program.Encoded.Optimum.criterion]),
    (`Branching.Program.Encoded.Applications.empty,
      [`Branching.Program.Encoded.Optimum.empty_last,
       `Branching.Program.Encoded.Optimum.empty_transfer,
       `Branching.Program.Encoded.Optimum.empty_edge,
       `Branching.Program.Encoded.Optimum.gap_min,
       `Branching.Program.Encoded.Optimum.no_short,
       `Branching.Program.Encoded.Optimum.cheapest,
       `Branching.Program.Encoded.Optimum.cost_formula,
       `Branching.Program.Encoded.HarmonicBound.Separation.Transfer.greatest]),
    (`Branching.Program.Encoded.Optimum.optimal,
      [`Branching.Program.Encoded.Optimum.standard,
       `Branching.Program.Encoded.Optimum.attained,
       `Branching.Program.Encoded.Optimum.necessary,
       `Branching.Program.Encoded.Optimum.cost_formula]),
    (`Branching.Program.Encoded.HarmonicBound.Separation.strict_exponent,
      [`Branching.Program.Encoded.HarmonicBound.Separation.Transfer.separate,
       `Branching.Program.Encoded.HarmonicBound.Separation.Transfer.least_pair,
       `Branching.Program.Encoded.HarmonicBound.Separation.Transfer.right_rate]),
    (`Branching.Program.Encoded.HarmonicBound.Separation.Transfer.at_boundary,
      [`Branching.Program.Encoded.HarmonicBound.Separation.Transfer.widen,
       `Branching.Program.Encoded.HarmonicBound.Separation.Transfer.separate]),
    (`Branching.Program.Encoded.HarmonicBound.Separation.local_sharp,
      [`Branching.Program.Encoded.HarmonicBound.Separation.golden_all_codes,
       `Branching.Program.Encoded.HarmonicBound.Separation.golden_split]),
    (`Branching.Program.Encoded.HarmonicBound.Separation.standard_sharp,
      [`Branching.Program.Encoded.HarmonicBound.Separation.golden_digits,
       `Branching.Program.Encoded.HarmonicBound.Separation.golden_split]),
    (`Branching.Program.Encoded.HarmonicBound.Separation.last_zero,
      [`Branching.Program.Encoded.HarmonicBound.Separation.last_rate,
       `Branching.Program.Encoded.HarmonicBound.Separation.Transfer.right_rate,
       `Branching.Program.Encoded.HarmonicBound.Separation.golden_moment]),
    (`Branching.Program.Encoded.HarmonicBound.Separation.first_rate,
      [`Branching.Program.Encoded.HarmonicBound.Separation.Transfer.least_pair,
       `Branching.Program.Encoded.HarmonicBound.Separation.Transfer.least,
       `Branching.Program.Encoded.HarmonicBound.PrimeWindows.from_upper])]
  let boolean := [
    (`Branching.Program.SuperlinearTime.deadline_alternative,
      [`Branching.Program.SuperlinearTime.invertBudget,
       `Branching.Program.SuperlinearTime.budget_bound,
       `Branching.Program.Strong.budget_alternative,
       `Branching.Program.Strong.PropagationScales.truncate,
       `Branching.Program.Strong.PropagationScales.few_poles,
       `Branching.Program.Strong.short_columns,
       `Branching.Program.Information.column_excess,
       `Branching.Program.Witness.Split.column_cap,
       `Branching.Program.Witness.column_average,
       `Branching.Program.Witness.signed_fourth]),
    (`Branching.Program.Selectors.information_bits,
      [`Branching.Program.Selectors.bit_cost,
       `Branching.Program.Selectors.list_size,
       `Branching.Program.MainTheorems.finite_bias]),
    (`Branching.Program.Protection.Window.light_tail,
      [`Branching.Program.Protection.Window.advance_from_zero,
       `Branching.Program.Protection.virtual_step,
       `Branching.Program.Protection.profile_step,
       `Branching.Program.Protection.residual_eq]),
    (`Branching.Program.OrderedSlots.recutting,
      [`Branching.Program.OrderedSlots.touched_card,
       `Branching.Program.OrderedSlots.choose_ratio,
       `Branching.Program.OrderedSlots.returns]),
    (`Branching.Program.ColumnSampling.kernel_bound,
      [`Branching.Program.ColumnSampling.sampling,
       `Branching.Program.ColumnSampling.exceptional,
       `Branching.Program.ColumnSampling.norm_bound,
       `Branching.Program.ColumnSampling.survivor_sum]),
    (`Branching.Program.SparseRows.expansion,
      [`Branching.Program.SparseRows.early_count,
       `Branching.Program.SparseRows.supports_card,
       `Branching.Program.SparseRows.layer_card,
       `Branching.Program.SparseRows.normalized,
       `Branching.Program.Selectors.cube_balance,
       `Branching.Program.MainTheorems.finite_bias]),
    (`Branching.Program.SuperlinearTime.linear_precision,
      [`Branching.Program.SuperlinearTime.precision_deadline]),
    (`Branching.Program.SuperlinearTime.Protected.common_input,
      [`Branching.Program.SuperlinearTime.Protected.common_fiber]),
    (`Branching.Program.SuperlinearTime.precision_deadline,
      [`Branching.Program.SuperlinearTime.invertPropagation,
       `Branching.Program.SuperlinearTime.scale_bound,
       `Branching.Program.SuperlinearTime.dyadic_error,
       `Branching.Program.Strong.scaled_cube,
       `Branching.Program.Strong.scaled_graph,
       `Branching.Program.Strong.PropagationScales.scaled_extract,
       `Branching.Program.Strong.PropagationScales.scaled_distance,
       `Branching.Program.Strong.PropagationScales.scaled_terminal,
       `Branching.Program.Information.impossible_match,
       `CutoffEstimates.filter_short,
       `Branching.Program.Protection.Schedule.propagate]),
    (`Branching.Program.SuperlinearTime.Protected.common_fiber,
      [`Branching.Program.SuperlinearTime.Protected.precision_fraction,
       `Branching.Program.SuperlinearTime.Protected.precision_count,
       `Branching.Program.SuperlinearTime.precision_deadline]),
    (`Branching.Program.Selectors.weighted_errors,
      [`Branching.Program.Selectors.gap_le,
       `Branching.Program.MainTheorems.finite_bias]),
    (`Branching.Program.Selectors.information_limit,
      [`Branching.Program.Selectors.independent_mass,
       `Branching.Program.Selectors.group_cost,
       `Branching.Program.Selectors.atom,
       `Branching.Program.Selectors.sampling_limit,
       `Branching.Program.Selectors.fractional_time,
       `Branching.Program.MainTheorems.finite_bias]),
    (`Branching.Program.SparseRows.sparse_evaluator,
      [`Branching.Program.SparseRows.descending,
       `Branching.Program.SparseRows.deterministic,
       `Branching.Program.SparseRows.backward,
       `Branching.Program.SparseRows.forward,
       `Branching.Program.SparseRows.space,
       `Branching.Program.SparseRows.evaluate,
       `Branching.Program.SparseRows.computation,
       `Branching.Program.SparseRows.fraction,
       `Branching.Program.SparseRows.fill,
       `Branching.Program.SparseRows.patterns,
       `Branching.Program.SparseRows.pivot_value,
       `Branching.Program.LinearSlice.linear_Y,
       `Branching.Program.LinearSlice.independent,
       `Branching.Program.Fast.sumU,
       `Branching.Program.Fast.sumZ]),
    (`Branching.Program.OrderedSlots.obstruction,
      [`Branching.Program.OrderedSlots.returns,
       `Branching.Program.OrderedSlots.choose_bound]),
    (`Branching.Program.Selectors.sampling_limit,
      [`Branching.Program.Selectors.cover_limit, `Branching.Program.Selectors.fractional_time]),
    (`Branching.Program.Complementary.coefficient,
      [`Branching.Program.Complementary.positive, `Branching.Program.Complementary.reported]),
    (`Branching.Program.Selectors.cover_limit,
      [`Branching.Program.Selectors.fractional_time,
       `Branching.Program.Selectors.gap_le,
       `Branching.Program.MainTheorems.finite_bias,
       `Branching.Program.precision_bounds,
       `Branching.Program.leading,
       `Branching.Program.overhead_zero]),
    (`Branching.Program.Selectors.cover_time,
      [`Branching.Program.Selectors.fractional_time,
       `Branching.Program.MainTheorems.finite_bias]),
    (`Branching.Program.Example.criterion,
      [`Branching.Program.linearDeadline,
       `Branching.Program.Example.prefix_family]),
    (`Branching.Program.Nine.exclusion,
      [`Branching.Program.Nine.endpoint,
       `Branching.Program.Nine.finite]),
    (`Branching.Program.ClockEntropy.Model.subcube_entropy,
      [`Branching.Program.ClockEntropy.inclusion,
       `Branching.Program.ClockEntropy.restrictSum]),
    (`Branching.Program.Complementary.gaps,
      [`Branching.Program.Complementary.entropy,
       `Branching.Program.Complementary.reported,
       `Branching.Program.Protection.derivative,
       `Branching.Program.ClockEntropy.Model.derivative]),
    (`Branching.Program.Complementary.positive,
      [`Branching.Program.Complementary.reported,
       `Branching.Program.Protection.fromPlain]),
    (`Branching.Program.WitnessTimeBounds.protectedDeadline,
      [`Branching.Program.SuperlinearTime.invertPropagation,
       `Branching.Program.SuperlinearTime.finite_protected_bound,
       `Branching.Program.Strong.finite_cube_protected,
       `Branching.Program.Strong.finite_graph_protected,
       `Branching.Program.Strong.PropagationScales.extract,
       `Branching.Program.Strong.PropagationScales.terminal,
       `Branching.Program.Information.linearSpacing,
       `Branching.Program.Protection.Schedule.propagate,
       `Branching.Program.Protection.Schedule.iterate,
       `Branching.Program.Protection.Window.doubling,
       `Branching.Program.Protection.Window.advance,
       `Branching.Program.Protection.Window.retain,
       `Branching.Program.Protection.derivative,
       `Branching.Program.Protection.support,
       `Branching.Program.Protection.fromPlain,
       `Branching.Program.Protection.toPlain,
       `Branching.Program.Protection.step,
       `Branching.Program.Protection.limit,
       `Branching.Program.Protection.weightedPrice,
       `Branching.Program.Protection.Ladder.excess,
       `Branching.Program.Protection.charge,
       `Branching.Program.Protection.split,
       `Branching.Program.Ordered.certificate_cost,
       `Branching.Program.ClockEntropy.Model.logExtraction,
       `Disclosure.logDistance,
       `Branching.Program.Information.impossible_match,
       `CutoffEstimates.filter_iff,
       `CutoffEstimates.filter_short]),
    (`Branching.Program.WitnessTimeBounds.protectedTail,
      [`Branching.Program.SuperlinearTime.Protected.window_test,
       `Branching.Program.SuperlinearTime.Protected.sharp_count,
       `Branching.Program.SuperlinearTime.Protected.sharp_fraction,
       `Branching.Program.SuperlinearTime.protected_lower_bound]),
    (`Branching.Program.SuperlinearTime.Protected.everyPath,
      [`Branching.Program.SuperlinearTime.Protected.power_fraction,
       `Branching.Program.Time.strict_integer,
       `Branching.Program.SuperlinearTime.Protected.power_count,
       `Branching.Program.SuperlinearTime.Protected.sharp_count,
       `Branching.Program.SuperlinearTime.protected_lower_bound]),
    (`Branching.Program.Protection.Schedule.propagate,
      [`Branching.Program.Protection.Schedule.propagateMean,
       `Branching.Program.Protection.Schedule.meanStart,
       `Branching.Program.ClockEntropy.Model.load_le,
       `Branching.Program.ClockEntropy.Model.start_mask,
       `Branching.Program.Protection.Schedule.space,
       `Branching.Program.Protection.Schedule.progress,
       `Branching.Program.Protection.Window.tail_bound,
       `Branching.Program.Protection.Window.cutoff,
       `Branching.Program.Protection.Window.scale]),
    (`Branching.Program.Protection.step,
      [`Branching.Program.Protection.cell_charge,
       `Branching.Program.Protection.Ladder.move,
       `Branching.Program.Protection.one_report,
       `Branching.Program.Protection.price,
       `Branching.Program.ClockEntropy.Model.due_bound]),
    (`Branching.Program.ClockEntropy.EqualMarginal.Law.squareRootStep,
      [`Branching.Program.ClockEntropy.EqualMarginal.Law.squareRootCharge]),
    (`Branching.Program.WitnessTimeBounds.sameDeadline,
      [`Branching.Program.SuperlinearTime.invertRamp,
       `Branching.Program.SuperlinearTime.finite_ramp_bound,
       `Branching.Program.Strong.finite_cube_ramp,
       `Branching.Program.Strong.finite_graph_ramp,
       `Branching.Program.Strong.QuarticScales.extract,
       `Branching.Program.Strong.QuarticScales.terminal,
       `Branching.Program.ClockEntropy.Model.sweep,
       `Branching.Program.ClockEntropy.Model.support,
       `Branching.Program.ClockEntropy.Model.derivative,
       `Branching.Program.ClockEntropy.Model.relative_step,
       `Branching.Program.Ordered.Relative.relative_cost,
       `Branching.Program.ClockEntropy.Ramp.tick,
       `Branching.Program.ClockEntropy.Ramp.coefficient,
       `Branching.Program.ClockEntropy.Model.logExtraction,
       `Disclosure.logDistance,
       `Branching.Program.Information.impossible_match,
       `CutoffEstimates.filter_iff,
       `CutoffEstimates.filter_short]),
    (`Branching.Program.WitnessTimeBounds.earlyTail,
      [`Branching.Program.SuperlinearTime.Early.sharp_count,
       `Branching.Program.SuperlinearTime.Early.sharp_fraction,
       `Branching.Program.SuperlinearTime.ramp_lower_bound]),
    (`Branching.Program.SuperlinearTime.Early.everyPath,
      [`Branching.Program.SuperlinearTime.Early.power_fraction,
       `Branching.Program.Time.strict_integer,
       `Branching.Program.SuperlinearTime.Early.power_count,
       `Branching.Program.SuperlinearTime.Early.sharp_count,
       `Branching.Program.SuperlinearTime.ramp_lower_bound]),
    (`Branching.Program.Precision.timeBound,
      [`Branching.Program.Precision.exponent]),
    (`Branching.Program.linearDeadline,
      [`Branching.Program.short_witnesses,
       `Branching.Program.Time.cap,
       `CutoffEstimates.filter_iff,
       `CutoffEstimates.filter_short]),
    (`Branching.Program.MainTheorems.finite_bias,
      [`Branching.Program.Quartic.SparseTable.sparse,
       `Branching.Program.Quartic.SparseTable.table_count,
       `Branching.Program.Quartic.SparseTable.cost_record,
       `Branching.Program.Dyadic.tail,
       `Branching.Weighted.weighted_rank]),
    (`Branching.Program.prediction_limit,
      [`Branching.Program.MainTheorems.finite_bias,
       `Branching.Program.seeded_time]),
    (`Branching.Program.ClockEntropy.EqualMarginal.Law.entropy_grid,
      [`Branching.Program.ClockEntropy.EqualMarginal.Law.step,
       `Branching.Program.ClockEntropy.EqualMarginal.Law.retain,
       `Branching.Program.ClockEntropy.Model.fine_clock_step]),
    (`Branching.Program.WitnessTimeBounds.time_lower_bound,
      [`Branching.Program.SuperlinearTime.time_bound,
       `Branching.Program.SuperlinearTime.time_lower_bound,
       `Branching.Program.SuperlinearTime.invert_time,
       `Branching.Program.Time.cap,
       `CutoffEstimates.filter_iff,
       `CutoffEstimates.filter_short,
       `Branching.Program.SuperlinearTime.finite_clock_bound,
       `Branching.Program.Strong.finite_cube_fine,
       `Branching.Program.Strong.finite_graph_fine,
       `Branching.Program.Strong.VariableScales.extract,
       `Branching.Program.ClockEntropy.Model.obtain_layer_size,
       `Branching.Program.ClockEntropy.Model.grid_envelope,
       `Branching.Program.ClockEntropy.Model.advance_grid,
       `Branching.Program.ClockEntropy.Model.fine_step,
       `Branching.Program.ClockEntropy.Model.fine_price_symbol,
       `Disclosure.tangent,
       `Branching.Program.ClockEntropy.Slack.keep,
       `Branching.Program.ClockEntropy.instant_finish,
       `Branching.Program.Strong.Slice.bulk,
       `Branching.Program.Strong.select_size,
       `Branching.Program.Information.impossible_match]),
    (`Branching.Program.WitnessTimeBounds.joint_tail_bounds,
      [`Branching.Program.SuperlinearTime.rate_bound,
       `Branching.Program.SuperlinearTime.sharp_fraction,
       `Branching.Program.SuperlinearTime.sharp_count,
       `Branching.Program.SuperlinearTime.compare_rate,
       `Branching.Program.SuperlinearTime.time_lower_bound,
       `Branching.Program.dense_fibers]),
    (`Branching.Program.SuperlinearTime.joint_exact,
      [`Branching.Program.SuperlinearTime.at_cutoff,
       `Branching.Program.SuperlinearTime.sharp_every,
       `Branching.Program.SuperlinearTime.sharp_fraction,
       `Branching.Program.SuperlinearTime.time_lower_bound,
       `Branching.Program.SuperlinearTime.window_eq]),
    (`Branching.Program.SuperlinearTime.power_every,
      [`Branching.Program.SuperlinearTime.power_fraction,
       `Branching.Program.SuperlinearTime.power_count,
       `Branching.Program.SuperlinearTime.small_window,
       `Branching.Program.SuperlinearTime.time_lower_bound]),
    (`Branching.Program.WitnessTimeBounds.finite_time_bound,
      [`Branching.Program.Strong.finite_cube_fine,
       `Branching.Program.Strong.finite_graph_fine,
       `Branching.Program.Strong.VariableScales.extract,
       `Branching.Program.ClockEntropy.Model.fine_step]),
    (`Branching.Program.LinearSlice.unit_vector_threshold,
      [`Branching.Program.LinearSlice.endpoint,
       `Branching.Program.LinearSlice.simple,
       `Branching.Program.LinearSlice.one,
       `Branching.Program.LinearSlice.double,
       `Branching.Program.LinearSlice.linear_Y,
       `Branching.Program.LinearSlice.detectable,
       `Branching.Program.LinearSlice.unique,
       `Branching.Program.ZeroSlice.finite_zero,
       `Branching.Program.Fast.exact_iff,
       `Branching.Program.Fast.short,
       `Branching.Program.ChoiceDAG.correct,
       `Branching.Program.Example.evaluate,
       `Branching.Program.SuperlinearTime.limit]),
    (`Branching.Program.FiniteInterval.fixed_error,
      [`Branching.Program.FiniteInterval.fixed_interval,
       `Branching.Program.Strong.interval_graph,
       `Branching.Program.Strong.interval_class,
       `Branching.Program.Strong.interval_entropy,
       `Branching.Program.ClockEntropy.Model.interval_clock,
       `Branching.Program.ClockEntropy.Model.fixed_layer,
       `Branching.Program.ClockEntropy.Model.fixed_grid,
       `Branching.Program.ClockEntropy.Model.layer_start,
       `Branching.Program.ClockEntropy.Model.layer_step,
       `Branching.Program.ClockEntropy.Model.common_layer,
       `Branching.Program.ClockEntropy.Model.layer_identity,
       `FixedLayerGrid.any_grid,
       `FixedLayerGrid.fixed_slack,
       `FixedLayerGrid.fixed_stop,
       `Branching.Program.ClockEntropy.Model.fix_blue,
       `Branching.Program.Strong.Slice.fixed_pairs,
       `Branching.Program.Strong.Slice.fixed_price,
       `Branching.Program.Information.one_size,
       `Branching.Program.Information.impossible_match])]
  let deps := match scope with
    | "main" => boolean
    | "bjs" => coverage
    | _ => boolean ++ coverage
  for (root, targets) in deps do
    let seen ← closureOf db root
    unless db.contains root do throw (IO.userError s!"missing root {root}")
    for t in targets do
      unless seen.contains t do throw (IO.userError s!"missing dependency {root} -> {t}")
    if root == `Branching.Program.SuperlinearTime.precision_deadline ||
       root == `Branching.Program.WitnessTimeBounds.protectedDeadline ||
       root == `Branching.Program.WitnessTimeBounds.protectedTail ||
       root == `Branching.Program.SuperlinearTime.Protected.everyPath then
      for old in [`Branching.Program.WitnessTimeBounds.sameDeadline,
                  `Branching.Program.SuperlinearTime.ramp_lower_bound,
                  `Branching.Program.ClockEntropy.Model.sweep] do
        if seen.contains old then throw (IO.userError s!"unexpected earlier estimate {root} -> {old}")
      IO.println s!"PASS {root}, no dependency on earlier fourth-root bound"
    IO.println s!"PASS {root}, {targets.length} required dependencies"
