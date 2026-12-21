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
  for file in ← path.readDir do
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
  unless files == 364 do throw (IO.userError "wrong object count")
  for val in duplicates, i in [:duplicates.size] do
    let key := Name.str `RefereeCopies s!"copy{i}"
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
    (`Branching.Program.Paper.Encoded.HarmonicBound.Separation.last_zero,
      [`Branching.Program.Paper.Encoded.HarmonicBound.Separation.last_rate,
       `Branching.Program.Paper.Encoded.HarmonicBound.Separation.edge_rate,
       `Branching.Program.Paper.Encoded.HarmonicBound.Separation.last_spec,
       `Branching.Program.Paper.Encoded.HarmonicBound.Separation.normalized,
       `Branching.Program.Paper.Encoded.HarmonicBound.Separation.profile,
       `Branching.Program.Paper.Encoded.HarmonicBound.Separation.moment_graph,
       `Branching.Program.Paper.Encoded.HarmonicBound.Separation.moment_count,
       `Branching.Program.Paper.Encoded.HarmonicBound.Separation.digit_volume,
       `Branching.Program.Paper.Encoded.HarmonicBound.Separation.six_split,
       `Branching.Program.Paper.Encoded.HarmonicBound.Separation.large_charge,
       `Branching.Program.Paper.Encoded.HarmonicBound.Separation.double_mass,
       `Branching.Program.Paper.Encoded.HarmonicBound.Separation.single_mass]),
    (`Branching.Program.Paper.Encoded.HarmonicBound.Separation.first_rate,
      [`Branching.Program.Paper.Encoded.HarmonicBound.Referee40.binary_first,
       `Branching.Program.Paper.Encoded.HarmonicBound.Referee40.from_upper,
       `Branching.Program.Paper.Encoded.HarmonicBound.Referee40.budget_mix,
       `Branching.Program.Paper.Encoded.HarmonicBound.Referee40.cover_mix,
       `Branching.Program.Paper.Encoded.HarmonicBound.select_prime,
       `Branching.Program.Paper.Encoded.HarmonicBound.Separation.ordinary_rate,
       `Branching.Program.Paper.Encoded.HarmonicBound.Separation.normalized,
       `Branching.Program.Paper.Encoded.HarmonicBound.Separation.moment_count]),
    (`Branching.Program.Paper.Encoded.HarmonicBound.Separation.strict_exponent,
      [`Branching.Program.Paper.Encoded.HarmonicBound.Separation.first_rate,
       `Branching.Program.Paper.Encoded.HarmonicBound.Separation.last_rate,
       `Branching.Program.Paper.Encoded.HarmonicBound.Separation.last_spec,
       `Branching.Program.Paper.Encoded.HarmonicBound.Separation.edge_rate,
       `Branching.Program.Paper.Encoded.HarmonicBound.Referee40.binary_first,
       `Branching.Program.Paper.Encoded.HarmonicBound.select_prime]),
    (`Branching.Program.Paper.Encoded.HarmonicBound.Separation.standard_six,
      [`Branching.Program.Paper.Encoded.HarmonicBound.Separation.binary_both,
       `Branching.Program.Paper.Encoded.HarmonicBound.Separation.small_binary,
       `Branching.Program.Paper.Encoded.HarmonicBound.Separation.moment_count,
       `Branching.Program.Paper.Encoded.HarmonicBound.Separation.alternatives,
       `Branching.Program.Paper.Encoded.HarmonicBound.Separation.many_pairs,
       `Branching.Program.Paper.Encoded.HarmonicBound.Separation.six_split]),
    (`Branching.Program.Paper.Encoded.HarmonicBound.Separation.local_six,
      [`Branching.Program.Paper.Encoded.HarmonicBound.Separation.six_all_codes,
       `Branching.Program.Paper.Encoded.HarmonicBound.Separation.small_count,
       `Branching.Program.Paper.Encoded.HarmonicBound.Separation.six_split,
       `Branching.Program.Paper.Encoded.HarmonicBound.Separation.single_mass,
       `Branching.Program.Paper.Encoded.HarmonicBound.Separation.double_mass]),
    (`Branching.Program.Paper.Encoded.HarmonicBound.Separation.error_closed,
      [`Branching.Program.Paper.Encoded.HarmonicBound.Referee40.error_equal,
       `Branching.Program.Paper.Encoded.HarmonicBound.Referee40.last_finite,
       `Branching.Program.Paper.Encoded.HarmonicBound.error_digits]),
    (`Branching.Program.Paper.Encoded.HarmonicBound.both_bounds,
      [`Branching.Program.Paper.Encoded.HarmonicBound.all_codes,
       `Branching.Program.Paper.Encoded.HarmonicBound.ordinary,
       `Branching.Program.Paper.Encoded.HarmonicBound.factor_rate,
       `Branching.Program.Paper.Encoded.HarmonicBound.harmonic_count,
       `Branching.Program.Paper.Encoded.HarmonicBound.pair_count,
       `Branching.Program.Paper.Encoded.HarmonicBound.side_bound,
       `Branching.Program.Paper.Encoded.HarmonicBound.pair_weight,
       `Branching.Program.Paper.Encoded.HarmonicBound.decoded,
       `Branching.Program.Paper.Encoded.HarmonicBound.mass_sum,
       `Branching.Program.Paper.Encoded.HarmonicBound.light_count]),
    (`Branching.Program.Paper.Encoded.HarmonicBound.first_tight,
      [`Branching.Program.Paper.Encoded.HarmonicBound.first_windows,
       `Branching.Program.Paper.Encoded.HarmonicBound.gap,
       `Branching.Program.Paper.Encoded.HarmonicBound.binom_tail,
       `Branching.Program.Paper.Encoded.HarmonicBound.exp_cost]),
    (`Branching.Program.Paper.Encoded.HarmonicBound.zero_digits,
      [`Branching.Program.Paper.Encoded.HarmonicBound.realize_digits,
       `Branching.Program.Paper.Encoded.HarmonicBound.zero_finite,
       `Branching.Program.Paper.Encoded.HarmonicBound.tailBook,
       `Branching.Program.Paper.Encoded.HarmonicBound.sound_on]),
    (`Branching.Program.Paper.Encoded.HarmonicBound.error_matching,
      [`Branching.Program.Paper.Encoded.HarmonicBound.error_digits,
       `Branching.Program.Paper.Encoded.HarmonicBound.error_finite,
       `Branching.Program.Paper.Encoded.HarmonicBound.fullBook,
       `Branching.Program.Paper.Encoded.HarmonicBound.leak_on,
       `Branching.Program.Paper.Encoded.HarmonicBound.error_rate]),
    (`Branching.Program.Paper.Encoded.HarmonicBound.binary_partial,
      [`Branching.Program.Paper.Encoded.HarmonicBound.digit_scale,
       `Branching.Program.Paper.Encoded.HarmonicBound.select_prime,
       `Branching.Program.Paper.Encoded.HarmonicBound.error_digits,
       `Branching.Program.Paper.Encoded.HarmonicBound.zero_digits]),
    (`Branching.Program.Paper.ClockProof.EqualMarginal.Law.paper_grid,
      [`Branching.Program.Paper.ClockProof.EqualMarginal.Law.step,
       `Branching.Program.Paper.ClockProof.EqualMarginal.Law.retain,
       `Branching.Program.Paper.ClockProof.Model.fine_clock_step]),
    (`Branching.Program.Paper.Encoded.Coding.arbitrary_code,
      [`Branching.Program.Paper.Encoded.Reconstruction.sharp,
       `Branching.Program.Paper.Encoded.Reconstruction.restore,
       `Branching.Program.Paper.Encoded.Coding.density,
       `Branching.Program.Paper.Encoded.entropy_bound]),
    (`Branching.Program.Paper.Encoded.Coding.ordinary,
      [`Branching.Program.Paper.Encoded.Coding.binary_finite,
       `Branching.Program.Paper.Encoded.Coding.toggle,
       `Branching.Program.Paper.Encoded.Reconstruction.liftError]),
    (`Branching.Program.Paper.Encoded.Coding.tight,
      [`Branching.Program.Paper.Encoded.Coding.gap,
       `Branching.Program.Paper.Encoded.Coding.lower_mode,
       `Branching.Program.Paper.Encoded.Coding.reserve,
       `Branching.Program.Paper.Encoded.Coding.realize,
       `Branching.Program.Paper.Encoded.Coding.acyclic,
       `Branching.Program.Paper.Encoded.Coding.sound,
       `Branching.Program.Paper.Encoded.Coding.leak,
       `Branching.Program.Paper.Encoded.Coding.convert]),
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
    (`Branching.Program.Paper.DirectFine.paper_fifth,
      [`Branching.Program.Paper.DirectFine.paper_time,
       `Branching.Program.Paper.DirectFine.fifth,
       `Branching.Program.Paper.Fine.timeFine]),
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
    (`Branching.Program.Paper.Encoded.bjs_finite,
      [`Branching.Program.Paper.Encoded.combined,
       `Branching.Program.Paper.Encoded.entropy_bound,
       `Branching.Program.Paper.Encoded.sharp,
       `Branching.Program.Paper.Encoded.sparse_cover,
       `Branching.Program.Paper.Encoded.close,
       `Branching.Program.Paper.Encoded.nearby_le,
       `Branching.Program.Paper.Encoded.remote,
       `Branching.Program.Paper.Encoded.sylvester_mix,
       `Branching.Program.Paper.Encoded.dense]),
    (`Branching.Program.Paper.Encoded.bjs_linear,
      [`Branching.Program.Paper.Encoded.bit_fraction,
       `Branching.Program.Paper.Encoded.combined,
       `Branching.Program.Paper.Encoded.entropy_bound,
       `Branching.Program.Paper.Encoded.sharp,
       `Branching.Program.Paper.Encoded.sparse_cover,
       `Branching.Program.Paper.Encoded.close,
       `Branching.Program.Paper.Encoded.nearby_le,
       `Branching.Program.Paper.Encoded.remote,
       `Branching.Program.Paper.Encoded.sylvester_mix,
       `Branching.Program.Paper.Encoded.dense]),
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
       `Branching.Program.Information.impossible_match]),
    (`Branching.Program.Paper.Encoded.bjs_bits,
      [`Branching.Program.Paper.Encoded.sylvester_mix,
       `Branching.Program.Paper.Encoded.symmetric,
       `Branching.Program.Paper.Encoded.asymptotic,
       `Branching.Program.Paper.Encoded.dense,
       `Branching.Program.Paper.Encoded.four,
       `Branching.Program.Paper.Encoded.count]),
    (`Branching.Program.Paper.Eighth.time_bound,
      [`Branching.Program.Paper.Eighth.time8,
       `Branching.Program.Paper.Eighth.invert8,
       `Branching.Program.Paper.Time.cap,
       `AnonymousAudit.filter_iff,
       `AnonymousAudit.filter_short,
       `Branching.Program.Paper.Eighth.finite_clock8,
       `Branching.Program.Strong.finite_cube8,
       `Branching.Program.Strong.finite_graph8,
       `Branching.Program.Strong.Scales8.extract,
       `Branching.Program.Paper.ClockProof.Model.obtain_eighth,
       `Branching.Program.Paper.ClockProof.Model.envelope8,
       `Branching.Program.Paper.ClockProof.Model.advance8,
       `Branching.Program.Paper.ClockProof.retain_fast,
       `Branching.Program.Paper.ClockProof.rapid_finish,
       `Branching.Program.Paper.ClockProof.log_gain,
       `Branching.Program.Strong.Slice.bulk,
       `Branching.Program.Strong.select_size,
       `Branching.Program.Information.impossible_match]),
    (`Branching.Program.Paper.Eighth.joint_bound,
      [`Branching.Program.Paper.Eighth.rate_bound,
       `Branching.Program.Paper.Eighth.sharp_count,
       `Branching.Program.Paper.Eighth.time8,
       `Branching.Program.Paper.Eighth.sharp_fraction,
       `Branching.Program.Paper.Eighth.window_eq,
       `Branching.Program.Paper.dense_fibers]),
    (`Branching.Program.Paper.Eighth.joint_exact,
      [`Branching.Program.Paper.Eighth.at8,
       `Branching.Program.Paper.Eighth.sharp_every,
       `Branching.Program.Paper.Eighth.sharp_fraction,
       `Branching.Program.Paper.Eighth.sharp_count,
       `Branching.Program.Paper.Eighth.window_eq,
       `Branching.Program.Paper.Time.strict_integer]),
    (`Branching.Program.Paper.Eighth.power_every8,
      [`Branching.Program.Paper.Eighth.power_count8,
       `Branching.Program.Paper.Eighth.power_fraction8,
       `Branching.Program.Paper.Eighth.small_window,
       `Branching.Program.Paper.Eighth.time8,
       `Branching.Program.Paper.Time.strict_integer]),
    (`Branching.Program.Paper.DirectEighth.paper_finite,
      [`Branching.Program.Strong.finite_cube8,
       `Branching.Program.Strong.Scales8.weight,
       `Branching.Program.Paper.ClockProof.rapid_finish]),
    (`Branching.Program.Paper.DirectEighth.paper_time,
      [`Branching.Program.Paper.Eighth.time_bound,
       `Branching.Program.Paper.Eighth.invert8]),
    (`Branching.Program.Paper.DirectEighth.paper_pair,
      [`Branching.Program.Paper.Eighth.rate_bound,
       `Branching.Program.Paper.Eighth.time8]),
    (`Branching.Program.Paper.DirectEighth.paper_obstruction,
      [`Branching.Program.Paper.Nine.endpoint,
       `Branching.Program.Paper.Nine.finite,
       `Branching.Program.Paper.Nine.many,
       `Branching.Program.Paper.Nine.nine,
       `Branching.Program.Paper.Nine.fresh,
       `Branching.Program.Paper.ChoiceDAG.short,
       `Branching.Program.Paper.ChoiceDAG.acyclic,
       `Branching.Program.Paper.ChoiceDAG.correct,
       `Branching.Program.Paper.ChoiceDAG.capacity,
       `Branching.Program.Paper.UnitRow.repair,
       `Branching.Program.Paper.UnitRow.packing,
       `Branching.Program.Paper.Fast.short,
       `Branching.Program.Paper.Fast.exact_iff,
       `Branching.Program.Paper.Fast.dag,
       `Branching.Program.Paper.Fast.size]),
    (`Branching.Program.Paper.ZeroSlice.boundary,
      [`Branching.Program.Paper.ZeroSlice.cover,
       `Branching.Program.Paper.ZeroSlice.vanish,
       `Branching.Program.Paper.Example.quick,
       `Branching.Program.Paper.Example.computes]),
    (`Branching.Program.Paper.Encoded.proportion,
      [`Branching.Program.Paper.Encoded.count,
       `Branching.Program.Paper.Encoded.cover_count,
       `Branching.Program.Paper.Encoded.cylinder,
       `Branching.Program.Paper.Encoded.four,
       `Branching.Program.Paper.Encoded.difference,
       `Branching.Program.Paper.Encoded.dense,
       `Branching.Program.Paper.Encoded.extend]),
    (`Branching.Program.Paper.Encoded.no_error,
      [`Branching.Program.Paper.Encoded.asymptotic,
       `Branching.Program.Paper.Encoded.sparse,
       `Branching.Program.Paper.Encoded.estimate,
       `Branching.Program.Paper.Encoded.polynomial,
       `Branching.Program.Paper.Encoded.accounting,
       `Branching.Program.Paper.Encoded.rotate,
       `Branching.Program.Paper.Encoded.product,
       `Branching.Program.Paper.Encoded.count]),
    (`Branching.Program.Paper.Joint.time_bound,
      [`Branching.Program.Paper.Joint.time160,
       `Branching.Program.Paper.Joint.invert160,
       `Branching.Program.Paper.Time.cap,
       `AnonymousAudit.filter_iff,
       `AnonymousAudit.filter_short,
       `Branching.Program.Paper.Time.finite_clock,
       `Branching.Program.Strong.finite_cube,
       `Branching.Program.Strong.finite_graph,
       `Branching.Program.Strong.Scales.extract,
       `Branching.Program.Paper.ClockProof.Model.obtain_layer,
       `Branching.Program.Strong.Slice.bulk,
       `Branching.Program.Strong.select_size,
       `Branching.Program.Information.impossible_match]),
    (`Branching.Program.Paper.Joint.joint_bound,
      [`Branching.Program.Paper.Joint.rate_bound,
       `Branching.Program.Paper.Joint.sharp_count,
       `Branching.Program.Paper.Joint.time160,
       `Branching.Program.Paper.Joint.sharp_fraction,
       `Branching.Program.Paper.Joint.window_eq,
       `Branching.Program.Paper.dense_fibers]),
    (`Branching.Program.Paper.Joint.joint_exact,
      [`Branching.Program.Paper.Joint.at160,
       `Branching.Program.Paper.Joint.sharp_every,
       `Branching.Program.Paper.Joint.sharp_fraction,
       `Branching.Program.Paper.Joint.sharp_count,
       `Branching.Program.Paper.Joint.window_eq,
       `Branching.Program.Paper.Time.strict_integer]),
    (`Branching.Program.Paper.Joint.power_every160,
      [`Branching.Program.Paper.Joint.power_count160,
       `Branching.Program.Paper.Joint.power_fraction160,
       `Branching.Program.Paper.Joint.small_window,
       `Branching.Program.Paper.Joint.time160,
       `Branching.Program.Paper.Time.strict_integer]),
    (`Branching.Program.Paper.Fast.finite_unit,
      [`Branching.Program.Paper.Fast.exact_dag,
       `Branching.Program.Paper.Fast.short,
       `Branching.Program.Paper.Fast.exact_iff,
       `Branching.Program.Paper.UnitRow.cardinality,
       `Branching.Program.Paper.UnitRow.repair,
       `Branching.Program.Paper.quartic_degree]),
    (`Branching.Program.Paper.Fast.linear_obstruction,
      [`Branching.Program.Paper.Fast.unit_vector,
       `Branching.Program.Paper.Fast.exact_dag,
       `Branching.Program.Paper.Fast.size,
       `Branching.Program.Paper.Fast.dag,
       `Branching.Program.Paper.Fast.scan_length,
       `Branching.Program.Paper.Fast.accepts_fast,
       `Branching.Program.Paper.Fast.exact_iff,
       `Branching.Program.Paper.Fast.short,
       `Branching.Program.Paper.Fast.early,
       `Branching.Program.Paper.Fast.pass,
       `Branching.Program.Paper.Fast.fallback,
       `Branching.Program.Paper.Example.evaluate,
       `Branching.Program.Paper.Fast.fraction,
       `Branching.Program.Paper.UnitRow.cardinality,
       `Branching.Program.Paper.UnitRow.packing,
       `Branching.Program.Paper.UnitRow.repair,
       `Branching.Program.Paper.UnitRow.mixed,
       `Branching.Program.Paper.UnitRow.change_pole,
       `Branching.Program.Paper.UnitRow.on_unit,
       `Branching.Program.Paper.UnitRow.one_row,
       `Branching.Program.Paper.quartic_degree]),
    (`Branching.Program.Paper.Time.double_log,
      [`Branching.Program.Paper.Time.cap, `AnonymousAudit.filter_iff, `AnonymousAudit.filter_short,
       `Branching.Program.Paper.Time.finite_clock, `Branching.Program.Strong.finite_cube,
       `Branching.Program.Strong.finite_graph, `Branching.Program.Strong.Scales.extract,
       `Branching.Program.Paper.ClockProof.Model.obtain_layer, `Branching.Program.Strong.Slice.bulk,
       `Branching.Program.Strong.select_size, `Branching.Program.Information.impossible_match]),
    (`Branching.Program.Paper.Time.power_every,
      [`Branching.Program.Paper.Time.strict_integer, `Branching.Program.Paper.Time.power_fraction,
       `Branching.Program.Paper.dense_fibers, `Branching.Program.Paper.Time.power_count,
       `Branching.Program.Paper.Time.double_log]),
    (`Branching.Program.Symbol.capped,
      [`Branching.Program.Symbol.restrict, `Branching.Program.Symbol.complete,
       `Branching.Program.Symbol.sound, `Branching.Program.Paper.Time.cap])]
  for (root, targets) in deps do
    let seen ← closureOf db root
    unless db.contains root do throw (IO.userError s!"absent endpoint {root}")
    if root.toString.startsWith "Branching.Program.Paper.Encoded.HarmonicBound." &&
       root != `Branching.Program.Paper.Encoded.HarmonicBound.binary_partial &&
       root != `Branching.Program.Paper.Encoded.HarmonicBound.Separation.first_rate &&
       root != `Branching.Program.Paper.Encoded.HarmonicBound.Separation.strict_exponent &&
       seen.contains `Branching.Program.Paper.Encoded.HarmonicBound.select_prime then
      throw (IO.userError s!"unexpected interval dependency {root}")
    if root != `Branching.Program.Paper.Encoded.HarmonicBound.Separation.last_zero &&
       root != `Branching.Program.Paper.Encoded.HarmonicBound.Separation.strict_exponent &&
       seen.contains `Branching.Program.Paper.Encoded.HarmonicBound.Separation.last_spec then
      throw (IO.userError s!"unexpected right-edge dependency {root}")
    for name in targets do
      unless seen.contains name do throw (IO.userError s!"{root} unreached {name}")
    for name in [`Branching.Program.Review.few_errors, `Branching.Program.Review.exponential_error,
                 `Branching.Program.Paper.Time.short_time, `Branching.Program.Paper.Time.almost_all] do
      unless db.contains name do throw (IO.userError s!"absent comparison {name}")
      if seen.contains name then throw (IO.userError s!"unexpected dependence on {name}")
    if root.toString.startsWith "Branching.Program.Paper.DirectFine." ||
        root.toString.startsWith "Branching.Program.Paper.Fine." ||
        root.toString.startsWith "Branching.Program.FixedReview." then
      for old in [`Branching.Program.Paper.Eighth.time8, `Branching.Program.Strong.finite_cube8,
                  `Branching.Program.Paper.Time.double_log, `Branching.Program.Paper.Joint.time160,
                  `Branching.Program.Strong.finite_cube, `Branching.Program.Paper.Joint.time_bound] do
        unless db.contains old do throw (IO.userError s!"absent comparison {old}")
        if seen.contains old then throw (IO.userError s!"used previous endpoint {old}")
    if root == `Branching.Program.FixedReview.fixed_error &&
        seen.contains `Branching.Program.Strong.finite_cube_fine then
      throw (IO.userError "fixed masks used the fine-clock graph endpoint")
    if root == `Branching.Program.Paper.LinearSlice.paper_simple &&
        seen.contains `Branching.Program.Paper.Nine.endpoint then
      throw (IO.userError "simple construction used the nine-row endpoint")
    if root.toString.startsWith "Branching.Program.Paper.Eighth." then
      for old in [`Branching.Program.Paper.Time.double_log,
                  `Branching.Program.Paper.Joint.time160, `Branching.Program.Paper.Joint.time_bound,
                  `Branching.Program.Strong.finite_cube] do
        if seen.contains old then throw (IO.userError s!"used previous endpoint {old}")
    if root.toString.startsWith "Branching.Program.Paper.Joint." then
      for old in [`Branching.Program.Paper.Time.double_log,
                  `Branching.Program.Paper.Time.power_every] do
        if seen.contains old then throw (IO.userError s!"used weaker endpoint {old}")
    IO.println s!"PASS {root}, {targets.length} expected dependencies and zero of four controls"
