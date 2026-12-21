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

def auditAll (K : Kernel.Environment) (seeds : NameSet) : IO Unit := do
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
  let path : System.FilePath := args.headD "objects"
  let mut project : NameSet := {}
  let mut upstream : NameSet := {}
  let mut db : Std.HashMap Name ConstantInfo := {}
  let mut omitted := 0
  let mut files := 0
  let mut duplicates := #[]
  let mut proofs := 0
  let extra : System.FilePath := (args.drop 1).headD "applications"
  for file in (← path.readDir) ++ (← extra.readDir) do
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
  unless files == 331 do throw (IO.userError "wrong object count")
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
  auditAll checked roots
  let deps := [
    (`Branching.Program.Paper.Encoded.Article.subcubes,
      [`Branching.Program.Paper.Encoded.HarmonicBound.Separation.Subcubes.meshulam,
       `Branching.Program.Paper.Encoded.HarmonicBound.Separation.Subcubes.product_bound,
       `Branching.Program.Paper.Encoded.HarmonicBound.Separation.Subcubes.subcover,
       `Branching.Program.Paper.Encoded.HarmonicBound.Separation.Subcubes.family,
       `Branching.Program.Paper.Encoded.HarmonicBound.Separation.Subcubes.pairs_bound,
       `Branching.Program.Paper.Encoded.HarmonicBound.Separation.golden_split,
       `Branching.Program.Paper.Encoded.HarmonicBound.Separation.joint_charge,
       `Branching.Program.Paper.Encoded.HarmonicBound.Separation.tangent,
       `Branching.Program.Paper.Encoded.HarmonicBound.Separation.deletions]),
    (`Branching.Program.Paper.Encoded.Article.least_log,
      [`Branching.Program.Paper.Encoded.HarmonicBound.Separation.Transfer.choose_scale,
       `Branching.Program.Paper.Encoded.HarmonicBound.Separation.Transfer.choose_prime,
       `Branching.Program.Paper.Encoded.HarmonicBound.Separation.Transfer.least_pair,
       `Branching.Program.Paper.Encoded.HarmonicBound.Referee40.finite_lower,
       `Branching.Program.Paper.Encoded.HarmonicBound.Referee40.numerator,
       `Branching.Program.Paper.Encoded.HarmonicBound.Referee40.budget_mix,
       `Branching.Program.Paper.Encoded.HarmonicBound.Referee40.mixed_on]),
    (`Branching.Program.Paper.Encoded.Article.common_rate,
      [`Branching.Program.Paper.Encoded.HarmonicBound.Separation.error_closed,
       `Branching.Program.Paper.Encoded.HarmonicBound.Referee40.error_equal,
       `Branching.Program.Paper.Encoded.HarmonicBound.Separation.ordinary_rate,
       `Branching.Program.Paper.Encoded.HarmonicBound.Separation.normalized,
       `Branching.Program.Paper.Encoded.HarmonicBound.Separation.golden_moment]),
    (`Branching.Program.Paper.Encoded.Article.edge_zero,
      [`Branching.Program.Paper.Encoded.HarmonicBound.Separation.Transfer.right_rate,
       `Branching.Program.Paper.Encoded.HarmonicBound.Separation.Transfer.greatest,
       `Branching.Program.Paper.Encoded.HarmonicBound.Separation.Transfer.at_edge,
       `Branching.Program.Paper.Encoded.HarmonicBound.Separation.normalized,
       `Branching.Program.Paper.Encoded.HarmonicBound.Separation.golden_moment,
       `Branching.Program.Paper.Encoded.HarmonicBound.Separation.golden_split]),
    (`Branching.Program.Paper.Encoded.Article.optimum,
      [`Branching.Program.Paper.Encoded.Optimum.attained,
       `Branching.Program.Paper.Encoded.Optimum.necessary,
       `Branching.Program.Paper.Encoded.Optimum.criterion]),
    (`Branching.Program.Paper.Encoded.Article.empty,
      [`Branching.Program.Paper.Encoded.Optimum.empty_last,
       `Branching.Program.Paper.Encoded.Optimum.empty_transfer,
       `Branching.Program.Paper.Encoded.Optimum.empty_edge,
       `Branching.Program.Paper.Encoded.Optimum.gap_min,
       `Branching.Program.Paper.Encoded.Optimum.no_short,
       `Branching.Program.Paper.Encoded.Optimum.cheapest,
       `Branching.Program.Paper.Encoded.Optimum.cost_formula,
       `Branching.Program.Paper.Encoded.HarmonicBound.Separation.Transfer.greatest]),
    (`Branching.Program.Paper.Encoded.Optimum.optimal,
      [`Branching.Program.Paper.Encoded.Optimum.standard,
       `Branching.Program.Paper.Encoded.Optimum.attained,
       `Branching.Program.Paper.Encoded.Optimum.necessary,
       `Branching.Program.Paper.Encoded.Optimum.cost_formula]),
    (`Branching.Program.Paper.Encoded.HarmonicBound.Separation.strict_exponent,
      [`Branching.Program.Paper.Encoded.HarmonicBound.Separation.Transfer.separate,
       `Branching.Program.Paper.Encoded.HarmonicBound.Separation.Transfer.least_pair,
       `Branching.Program.Paper.Encoded.HarmonicBound.Separation.Transfer.right_rate]),
    (`Branching.Program.Paper.Encoded.HarmonicBound.Separation.Transfer.at_boundary,
      [`Branching.Program.Paper.Encoded.HarmonicBound.Separation.Transfer.widen,
       `Branching.Program.Paper.Encoded.HarmonicBound.Separation.Transfer.separate]),
    (`Branching.Program.Paper.Encoded.HarmonicBound.Separation.local_sharp,
      [`Branching.Program.Paper.Encoded.HarmonicBound.Separation.golden_all_codes,
       `Branching.Program.Paper.Encoded.HarmonicBound.Separation.golden_split]),
    (`Branching.Program.Paper.Encoded.HarmonicBound.Separation.standard_sharp,
      [`Branching.Program.Paper.Encoded.HarmonicBound.Separation.golden_digits,
       `Branching.Program.Paper.Encoded.HarmonicBound.Separation.golden_split]),
    (`Branching.Program.Paper.Encoded.HarmonicBound.Separation.last_zero,
      [`Branching.Program.Paper.Encoded.HarmonicBound.Separation.last_rate,
       `Branching.Program.Paper.Encoded.HarmonicBound.Separation.Transfer.right_rate,
       `Branching.Program.Paper.Encoded.HarmonicBound.Separation.golden_moment]),
    (`Branching.Program.Paper.Encoded.HarmonicBound.Separation.first_rate,
      [`Branching.Program.Paper.Encoded.HarmonicBound.Separation.Transfer.least_pair,
       `Branching.Program.Paper.Encoded.HarmonicBound.Separation.Transfer.least,
       `Branching.Program.Paper.Encoded.HarmonicBound.Referee40.from_upper]),
    (`Branching.Program.Paper.ClockProof.EqualMarginal.Law.paper_grid,
      [`Branching.Program.Paper.ClockProof.EqualMarginal.Law.step,
       `Branching.Program.Paper.ClockProof.EqualMarginal.Law.retain,
       `Branching.Program.Paper.ClockProof.Model.fine_clock_step]),
    (`Branching.Program.Paper.DirectFine.paper_time,
      [`Branching.Program.Paper.Fine.time_bound,
       `Branching.Program.Paper.Fine.timeFine,
       `Branching.Program.Paper.Fine.invertFine,
       `Branching.Program.Paper.Time.cap,
       `AnonymousAudit.filter_iff,
       `AnonymousAudit.filter_short,
       `Branching.Program.Paper.Fine.finite_clockFine,
       `Branching.Program.Strong.finite_cube_fine,
       `Branching.Program.Strong.finite_graph_fine,
       `Branching.Program.Strong.FineScales.extract,
       `Branching.Program.Paper.ClockProof.Model.obtain_fine,
       `Branching.Program.Paper.ClockProof.Model.envelopeFine,
       `Branching.Program.Paper.ClockProof.Model.advanceFine,
       `Branching.Program.Paper.ClockProof.Model.fine_step,
       `Branching.Program.Paper.ClockProof.Model.fine_price_symbol,
       `Disclosure.tangent,
       `Branching.Program.Paper.ClockProof.Slack.keep,
       `Branching.Program.Paper.ClockProof.instant_finish,
       `Branching.Program.Strong.Slice.bulk,
       `Branching.Program.Strong.select_size,
       `Branching.Program.Information.impossible_match]),
    (`Branching.Program.Paper.DirectFine.paper_pair,
      [`Branching.Program.Paper.Fine.rate_bound,
       `Branching.Program.Paper.Fine.sharp_fraction,
       `Branching.Program.Paper.Fine.sharp_count,
       `Branching.Program.Paper.Fine.compare_rate,
       `Branching.Program.Paper.Fine.timeFine,
       `Branching.Program.Paper.dense_fibers]),
    (`Branching.Program.Paper.Fine.joint_exact,
      [`Branching.Program.Paper.Fine.atFine,
       `Branching.Program.Paper.Fine.sharp_every,
       `Branching.Program.Paper.Fine.sharp_fraction,
       `Branching.Program.Paper.Fine.timeFine,
       `Branching.Program.Paper.Fine.window_eq]),
    (`Branching.Program.Paper.Fine.power_everyFine,
      [`Branching.Program.Paper.Fine.power_fractionFine,
       `Branching.Program.Paper.Fine.power_countFine,
       `Branching.Program.Paper.Fine.small_window,
       `Branching.Program.Paper.Fine.timeFine]),
    (`Branching.Program.Paper.DirectFine.paper_finite,
      [`Branching.Program.Strong.finite_cube_fine,
       `Branching.Program.Strong.finite_graph_fine,
       `Branching.Program.Strong.FineScales.extract,
       `Branching.Program.Paper.ClockProof.Model.fine_step]),
    (`Branching.Program.Paper.LinearSlice.paper_simple,
      [`Branching.Program.Paper.LinearSlice.endpoint,
       `Branching.Program.Paper.LinearSlice.simple,
       `Branching.Program.Paper.LinearSlice.one,
       `Branching.Program.Paper.LinearSlice.double,
       `Branching.Program.Paper.LinearSlice.linear_Y,
       `Branching.Program.Paper.LinearSlice.detectable,
       `Branching.Program.Paper.LinearSlice.unique,
       `Branching.Program.Paper.ZeroSlice.finite_zero,
       `Branching.Program.Paper.Fast.exact_iff,
       `Branching.Program.Paper.Fast.short,
       `Branching.Program.Paper.ChoiceDAG.correct,
       `Branching.Program.Paper.Example.evaluate,
       `Branching.Program.Paper.Fine.limit]),
    (`Branching.Program.FixedReview.fixed_error,
      [`Branching.Program.FixedReview.fixed_interval,
       `Branching.Program.Strong.interval_graph,
       `Branching.Program.Strong.interval_class,
       `Branching.Program.Strong.interval_entropy,
       `Branching.Program.Paper.ClockProof.Model.interval_clock,
       `Branching.Program.Paper.ClockProof.Model.legacy_layer,
       `Branching.Program.Paper.ClockProof.Model.fixed_grid,
       `Branching.Program.Paper.ClockProof.Model.layer_start,
       `Branching.Program.Paper.ClockProof.Model.layer_step,
       `Branching.Program.Paper.ClockProof.Model.common_layer,
       `Branching.Program.Paper.ClockProof.Model.layer_identity,
       `RefereeBridge.any_grid,
       `RefereeBridge.old_slack,
       `RefereeBridge.old_stop,
       `Branching.Program.Paper.ClockProof.Model.fix_blue,
       `Branching.Program.Strong.Slice.fixed_pairs,
       `Branching.Program.Strong.Slice.fixed_price,
       `Branching.Program.Information.one_size,
       `Branching.Program.Information.impossible_match])]
  for (root, targets) in deps do
    let seen ← closureOf db root
    unless db.contains root do throw (IO.userError s!"missing root {root}")
    for t in targets do
      unless seen.contains t do throw (IO.userError s!"missing dependency {root} -> {t}")
    IO.println s!"PASS {root}, {targets.length} required dependencies"
