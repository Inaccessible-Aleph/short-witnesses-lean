import EarlyPowers
import SymbolConversion

/- Public types and transitive kernel dependencies for the growing-clock proof and
the symbol-program simulation. TimeAudit prints the two earlier review checks. -/
open Branching.Program.Strong Branching.Program.Paper.Time Branching.Program.Symbol
#print Scales
#print allowance
#print loglogRate
#print cutoff
#print quick
#print exceptions
#print Branching.Program.Symbol.Code
#print Branching.Program.Symbol.arc
#print Branching.Program.Symbol.Restricted
#check Branching.Program.Strong.Scales.extract
#check Branching.Program.Strong.finite_graph
#check Branching.Program.Strong.finite_cube
#check Branching.Program.Paper.Time.finite_clock
#check Branching.Program.Paper.Time.double_log
#check Branching.Program.Paper.Time.power_count
#check Branching.Program.Paper.Time.power_fraction
#check Branching.Program.Paper.Time.old_cutoff
#check Branching.Program.Paper.Time.power_every
#check Branching.Program.Symbol.nodes
#check Branching.Program.Symbol.length_bound
#check Branching.Program.Symbol.capped

#print axioms Branching.Program.Strong.Slice.bulk
#print axioms Branching.Program.Strong.select_size
#print axioms Branching.Program.Strong.density_iff
#print axioms Branching.Program.Strong.finish_grid
#print axioms Branching.Program.Strong.Scales.prepared
#print axioms Branching.Program.Strong.Scales.extract
#print axioms Branching.Program.Strong.Scales.budgets
#print axioms Branching.Program.Strong.finite_graph
#print axioms Branching.Program.Strong.finite_cube
#print axioms Branching.Program.Paper.Time.finite_clock
#print axioms Branching.Program.Paper.Time.inversion
#print axioms Branching.Program.Paper.Time.double_log
#print axioms Branching.Program.Paper.Time.power_count
#print axioms Branching.Program.Paper.Time.power_fraction
#print axioms Branching.Program.Paper.Time.old_cutoff
#print axioms Branching.Program.Paper.Time.power_every
#print axioms Branching.Program.Symbol.decreases
#print axioms Branching.Program.Symbol.trimmed
#print axioms Branching.Program.Symbol.halts
#print axioms Branching.Program.Symbol.nodes
#print axioms Branching.Program.Symbol.length_bound
#print axioms Branching.Program.Symbol.simulation
#print axioms Branching.Program.Symbol.capped
