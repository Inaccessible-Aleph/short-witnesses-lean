import JointBounds
import UnitTail

/-! Public endpoints, event definitions, and all new non-private theorem declarations. -/
open Branching.Program.Paper
#print Joint.pace
#print Joint.atRate
#print Joint.window
#print Joint.U
#print UnitRow.target
#print Time.exceptions
#check Joint.time_bound
#check Joint.sharp_count
#check Joint.sharp_fraction
#check Joint.sharp_every
#check Joint.rate_bound
#check Joint.joint_bound
#check Joint.joint_exact
#check Joint.power_count160
#check Joint.power_fraction160
#check Joint.power_every160
#check Fast.exact_dag
#check Fast.finite_unit
#check Fast.unit_vector
#check Fast.linear_obstruction
#check Joint.all_answers

#print axioms Branching.Program.Paper.Joint.limit
#print axioms Branching.Program.Paper.Joint.invert160
#print axioms Branching.Program.Paper.Joint.time160
#print axioms Branching.Program.Paper.Joint.window_big
#print axioms Branching.Program.Paper.Joint.window_test
#print axioms Branching.Program.Paper.Joint.sharp_count
#print axioms Branching.Program.Paper.Joint.sharp_fraction
#print axioms Branching.Program.Paper.Joint.sharp_every
#print axioms Branching.Program.Paper.Joint.all_answers
#print axioms Branching.Program.Paper.Joint.submitted_cutoff
#print axioms Branching.Program.Paper.Joint.at160
#print axioms Branching.Program.Paper.Joint.window_eq
#print axioms Branching.Program.Paper.Joint.small_window
#print axioms Branching.Program.Paper.Joint.power_count160
#print axioms Branching.Program.Paper.Joint.power_fraction160
#print axioms Branching.Program.Paper.Joint.power_every160
#print axioms Branching.Program.Paper.Joint.time_bound
#print axioms Branching.Program.Paper.Joint.rate_bound
#print axioms Branching.Program.Paper.Joint.joint_bound
#print axioms Branching.Program.Paper.Joint.joint_exact
#print axioms Branching.Program.Paper.UnitRow.one_row
#print axioms Branching.Program.Paper.UnitRow.unchanged
#print axioms Branching.Program.Paper.UnitRow.miss
#print axioms Branching.Program.Paper.UnitRow.change_pole
#print axioms Branching.Program.Paper.UnitRow.mixed
#print axioms Branching.Program.Paper.UnitRow.toggle
#print axioms Branching.Program.Paper.UnitRow.packing
#print axioms Branching.Program.Paper.UnitRow.periodic
#print axioms Branching.Program.Paper.UnitRow.on_unit
#print axioms Branching.Program.Paper.UnitRow.repair
#print axioms Branching.Program.Paper.UnitRow.cardinality
#print axioms Branching.Program.Paper.Fast.own
#print axioms Branching.Program.Paper.Fast.next
#print axioms Branching.Program.Paper.Fast.dag
#print axioms Branching.Program.Paper.Fast.capacity
#print axioms Branching.Program.Paper.Fast.back
#print axioms Branching.Program.Paper.Fast.query
#print axioms Branching.Program.Paper.Fast.forward
#print axioms Branching.Program.Paper.Fast.accepts
#print axioms Branching.Program.Paper.Fast.play_append
#print axioms Branching.Program.Paper.Fast.pass
#print axioms Branching.Program.Paper.Fast.early
#print axioms Branching.Program.Paper.Fast.fallback
#print axioms Branching.Program.Paper.Fast.probe_ok
#print axioms Branching.Program.Paper.Fast.sumU
#print axioms Branching.Program.Paper.Fast.sumZ
#print axioms Branching.Program.Paper.Fast.scan_ok
#print axioms Branching.Program.Paper.Fast.scan_plain
#print axioms Branching.Program.Paper.Fast.scan_length
#print axioms Branching.Program.Paper.Fast.accepts_fast
#print axioms Branching.Program.Paper.Fast.exact_iff
#print axioms Branching.Program.Paper.Fast.short
#print axioms Branching.Program.Paper.Fast.size
#print axioms Branching.Program.Paper.Fast.exact_dag
#print axioms Branching.Program.Paper.Fast.fraction
#print axioms Branching.Program.Paper.Fast.finite_unit
#print axioms Branching.Program.Paper.Fast.unit_vector
#print axioms Branching.Program.Paper.Fast.linear_obstruction
