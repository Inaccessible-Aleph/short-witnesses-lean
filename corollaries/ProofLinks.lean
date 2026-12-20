import Claims

/- Independent examination of constants in proof *values* within the artifact. -/
open Lean Branching.Program Branching.Program.Paper in
run_cmd do
  let env ← getEnv
  let tests := [
    (``short_only, [``short_witnesses, ``AnonymousAudit.filter_iff]),
    (``Time.superlinear, [``Time.finite_real, ``Time.invert_time, ``AnonymousAudit.growing]),
    (``Time.polynomial_vertices, [``Time.finite_real, ``Time.invert_time,
       ``dense_fibers, ``Time.attain]),
    (``Example.subexponential, [``Example.prefix_family, ``Example.computes,
       ``Example.quick, ``Example.cylinder, ``Example.dag, ``Example.heavy, ``dense_fibers])]
  let other := [``Review.exponential_error, ``Review.few_errors, ``Information.short_tradeoff,
     ``Example.program_size, ``AnonymousAudit.finite]
  for (root, targets) in tests do
    let mut seen : NameSet := {}
    let mut stack := [root]
    while !stack.isEmpty do
      let c :: rest := stack | break
      stack := rest
      if seen.contains c then continue
      seen := seen.insert c
      let some info := env.checked.get.find? c | throwError "Undeclared {c}"
      let some val := info.value? true | continue
      for n in val.getUsedConstants do
        if (`Branching).isPrefixOf n || n.toString.contains ".Branching." ||
           (`AnonymousAudit).isPrefixOf n || n.toString.contains ".AnonymousAudit." then
          stack := n :: stack
    for n in targets do
      unless seen.contains n do throwError "{n} absent from {root}"
    IO.println s!"{root} uses {(targets ++ other).filter (fun n => seen.contains n)}"
