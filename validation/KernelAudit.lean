import Lean.CoreM
import Lean.Replay
open Lean

/- Feed the flat project modules to the Lean kernel as a batch, using only
   non-project imports as the starting environment. Modeled on LeanChecker.
   No project module or user extension is installed in the starting kernel.
   Invoke on the flat .olean output directory with the same LEAN_PATH. -/
unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let dir : System.FilePath := args.headD "objects"
  let mut mods : NameSet := {}
  let mut deps : NameSet := {}
  let mut batch : Std.HashMap Name ConstantInfo := {}
  let mut skipped := 0
  let mut thms := 0
  let mut count := 0
  let mut extra : Array TheoremVal := #[]
  for f in ← dir.readDir do
    if f.fileName.endsWith ".olean" then
      let modName := (f.fileName.dropEnd 6).toString.toName
      mods := mods.insert modName
      count := count + 1
      let parts ← readModuleDataParts #[f.path]
      if h : parts.size = 0 then throw (IO.userError f.fileName) else
        let (md,_) := parts[0]
        if md.isModule then throw (IO.userError s!"split module found: {modName}")
        for dep in md.imports do deps := deps.insert dep.module
        for ci in md.constants do
          if ci.isUnsafe || ci.isPartial then skipped := skipped+1
          match ci with
          | .axiomInfo _ => throw (IO.userError s!"project axiom: {ci.name}")
          | .thmInfo _ => thms := thms+1
          | _ => pure ()
          if let some old := batch[ci.name]? then
            match old,ci with
            | .thmInfo v, .thmInfo w =>
              if v.type != w.type || v.levelParams != w.levelParams then
                throw (IO.userError s!"different theorem types: {ci.name}")
              extra := extra.push w
            | _,_ => throw (IO.userError s!"duplicate non-theorem: {ci.name}")
          else batch := batch.insert ci.name ci
  let mut imports : Array Import := #[]
  for d in deps do
    if !mods.contains d then imports := imports.push {module := d}
  IO.println s!"Read {count} project modules; {batch.size} unique constants; {thms} theorem entries; {skipped} unsafe/partial entries."
  IO.println s!"External root imports: {imports.size}."
  if count != 261 then throw (IO.userError "unexpected module count")
  IO.println s!"Rechecking {extra.size} repeated theorem entries under fresh names."
  for w in extra, i in [:extra.size] do
    let n := Name.str `AuditDuplicate s!"copy{i}"
    if batch.contains n then throw (IO.userError "name collision")
    batch := batch.insert n (.thmInfo {w with name := n})
  let env ← importModules imports {} 0 (loadExts := false)
  for m in mods do
    if (env.getModuleIdx? m).isSome then throw (IO.userError s!"project imported: {m}")
  for (n, _) in batch do
    if (env.find? n).isSome then throw (IO.userError s!"constant already present: {n}")
  let out ← env.toKernelEnv.replay batch
  for (n, ci) in batch do
    if !ci.isUnsafe && !ci.isPartial && (out.find? n).isNone then
      throw (IO.userError s!"missing constant: {n}")
  IO.println "PASS: replayed all safe, nonpartial entries. No project axioms."
  for n in [`Branching.Program.Paper.Time.double_log,
            `Branching.Program.Paper.Time.power_count,
            `Branching.Program.Paper.Time.power_fraction,
            `Branching.Program.Paper.Time.power_every,
            `Branching.Program.Paper.Time.old_cutoff,
            `Branching.Program.Symbol.capped,
            `TimeAudit.finite_count,
            `TimeAudit.every_walk] do
    unless (out.find? n).isSome do throw (IO.userError s!"missing endpoint {n}")
    IO.println s!"Found {n}."
  -- Traverse values only. Imported declarations need not occur in a proof.
  let clock := [
    `Branching.Program.Paper.Time.cap, `AnonymousAudit.filter_iff,
    `Branching.Program.Paper.Time.finite_clock, `Branching.Program.Paper.Time.inversion,
    `Branching.Program.Strong.finite_cube, `Branching.Program.Strong.finite_graph,
    `Branching.Program.Strong.Scales.prepared, `Branching.Program.Strong.Scales.extract,
    `Branching.Program.Strong.Slice.bulk, `Branching.Program.Strong.select_size,
    `Branching.Program.Paper.ClockProof.Model.obtain_layer,
    `Branching.Program.Information.endpoint_list, `Branching.Program.Information.matching_lower,
    `Branching.Program.Information.impossible_match]
  let tests := [
    (`Branching.Program.Paper.Time.double_log, clock),
    (`Branching.Program.Paper.Time.power_every, [
      `Branching.Program.Paper.Time.power_count, `Branching.Program.Paper.Time.power_fraction,
      `Branching.Program.Paper.Time.double_log, `Branching.Program.Paper.dense_fibers,
      `Branching.Program.Paper.Time.strict_integer]),
    (`Branching.Program.Symbol.capped, [
      `Branching.Program.Symbol.simulation, `Branching.Program.Symbol.sound,
      `Branching.Program.Symbol.complete, `Branching.Program.Paper.Time.cap])]
  let old := [`Branching.Program.Review.exponential_error,
    `Branching.Program.Information.short_tradeoff,
    `Branching.Program.Paper.Time.short_time,
    `Branching.Program.Paper.Time.almost_all]
  for (root, targets) in tests do
    let mut seen : NameSet := {}
    let mut stack := [root]
    while !stack.isEmpty do
      let n :: rest := stack | break
      stack := rest
      if seen.contains n then continue
      seen := seen.insert n
      let some ci := batch[n]? | continue
      let some v := ci.value? true | continue
      for d in v.getUsedConstants do
        if batch.contains d then stack := d :: stack
    for n in targets do
      unless seen.contains n do throw (IO.userError s!"{root} did not reach {n}")
    for n in old do
      unless batch.contains n do throw (IO.userError s!"missing comparison: {n}")
      if seen.contains n then throw (IO.userError s!"{root} unexpectedly used {n}")
    IO.println s!"PASS: {root} reaches all {targets.length} required declarations and no listed earlier bound."
