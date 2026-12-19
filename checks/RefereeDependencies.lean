import PaperWitnesses
import PaperPrediction
import PaperContinuous
import PaperLemmaFour
import PaperTrajectories
import PaperColoring
import PaperMenuState
import PaperTail
import PaperHeadTime
import PaperFieldCost

open Lean Branching.Program Branching.Program.Paper in
run_cmd do
  let env ← getEnv
  let roots := [``short_witnesses, ``Review.weak_once, ``Review.consistent_length,
    ``Review.finite_bias, ``prediction_limit, ``no_table, ``menu_state,
    ``Information.Invisible.lemma4, ``ClockProof.clock_lemma4,
    ``Head.polynomial_time, ``DirectCost.quadratic]
  let targets := [``Review.few_errors, ``Review.exponential_error, ``Review.one_short,
    ``Information.short_tradeoff, ``Information.short_interval, ``Information.short_layer,
    ``Information.Invisible.lemma4, ``ClockProof.clock_lemma4, ``Ordered.certificate_cost,
    ``Review.finite_bias, ``Quartic.Direct.lower, ``Family.Uniform.direct_precision,
    ``Quartic.Thin.choose_time, ``Quartic.Thin.Menu.normalize, ``menu_state,
    ``Transcript.one_record, ``Read.coloring, ``no_table, ``Readout.optimal, ``seeded_time,
    ``Branching.Weighted.weighted_rank, ``Family.Uniform.uniform_time,
    ``Head.compile, ``Head.simulate, ``DirectCost.exact_cost]
  for root in roots do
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
        if (`Branching).isPrefixOf n || n.toString.contains ".Branching." then
          stack := n :: stack
    IO.println s!"{root} -> {targets.filter (fun n => n != root && seen.contains n)}"
