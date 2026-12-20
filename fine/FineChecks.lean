import ReviewStep
import FixedCube
import LinearBits
import Fifth
import SimpleEndpoint

/-! Stable type and axiom transcripts. The imported review checks have their own logs. -/

-- FinePrice
#check Disclosure.tangent
#print axioms Disclosure.tangent
#check Branching.Program.Paper.ClockProof.Model.fine_price_symbol
#print axioms Branching.Program.Paper.ClockProof.Model.fine_price_symbol
#check Branching.Program.Paper.ClockProof.Model.fine_loss_pos
#print axioms Branching.Program.Paper.ClockProof.Model.fine_loss_pos
#check Branching.Program.Paper.ClockProof.Model.fine_charge_live
#print axioms Branching.Program.Paper.ClockProof.Model.fine_charge_live
#check Branching.Program.Paper.ClockProof.Model.fine_cell_price
#print axioms Branching.Program.Paper.ClockProof.Model.fine_cell_price
#check Branching.Program.Paper.ClockProof.Model.fine_lift_step
#print axioms Branching.Program.Paper.ClockProof.Model.fine_lift_step
#check Branching.Program.Paper.ClockProof.Model.fine_clock_step
#print axioms Branching.Program.Paper.ClockProof.Model.fine_clock_step
#check Branching.Program.Paper.ClockProof.Model.fine_step
#print axioms Branching.Program.Paper.ClockProof.Model.fine_step

-- FineSpeed
#check Branching.Program.Paper.ClockProof.speed_hi
#print axioms Branching.Program.Paper.ClockProof.speed_hi
#check Branching.Program.Paper.ClockProof.speed_bounds
#print axioms Branching.Program.Paper.ClockProof.speed_bounds
#check Branching.Program.Paper.ClockProof.speed_cap
#print axioms Branching.Program.Paper.ClockProof.speed_cap
#check Branching.Program.Paper.ClockProof.distance_ge
#print axioms Branching.Program.Paper.ClockProof.distance_ge
#check Branching.Program.Paper.ClockProof.instant_finish
#print axioms Branching.Program.Paper.ClockProof.instant_finish

-- FineSlack
#check Branching.Program.Paper.ClockProof.Slack.heavy
#print axioms Branching.Program.Paper.ClockProof.Slack.heavy
#check Branching.Program.Paper.ClockProof.Slack.reserve
#print axioms Branching.Program.Paper.ClockProof.Slack.reserve
#check Branching.Program.Paper.ClockProof.Slack.room
#print axioms Branching.Program.Paper.ClockProof.Slack.room
#check Branching.Program.Paper.ClockProof.Slack.decrease
#print axioms Branching.Program.Paper.ClockProof.Slack.decrease
#check Branching.Program.Paper.ClockProof.Slack.keep
#print axioms Branching.Program.Paper.ClockProof.Slack.keep

-- FineRate
#check Branching.Program.Paper.Fine.grows
#print axioms Branching.Program.Paper.Fine.grows
#check Branching.Program.Paper.Fine.ll_lim
#print axioms Branching.Program.Paper.Fine.ll_lim
#check Branching.Program.Paper.Fine.limit
#print axioms Branching.Program.Paper.Fine.limit
#check Branching.Program.Paper.Fine.compare_rate
#print axioms Branching.Program.Paper.Fine.compare_rate

-- BitRank
#check Branching.Program.Paper.Encoded.sparse_cover
#print axioms Branching.Program.Paper.Encoded.sparse_cover
#check Branching.Program.Paper.Encoded.dim_le
#print axioms Branching.Program.Paper.Encoded.dim_le
#check Branching.Program.Paper.Encoded.pattern_mem
#print axioms Branching.Program.Paper.Encoded.pattern_mem

-- SymbolBall
#check Branching.Program.Paper.Encoded.sphere_le
#print axioms Branching.Program.Paper.Encoded.sphere_le
#check Branching.Program.Paper.Encoded.nearby_le
#print axioms Branching.Program.Paper.Encoded.nearby_le
#check Branching.Program.Paper.Encoded.close
#print axioms Branching.Program.Paper.Encoded.close

-- LinearRow
#check Branching.Program.Paper.LinearSlice.linear_Y
#print axioms Branching.Program.Paper.LinearSlice.linear_Y
#check Branching.Program.Paper.LinearSlice.independent
#print axioms Branching.Program.Paper.LinearSlice.independent
#check Branching.Program.Paper.LinearSlice.detectable
#print axioms Branching.Program.Paper.LinearSlice.detectable
#check Branching.Program.Paper.LinearSlice.same_parity
#print axioms Branching.Program.Paper.LinearSlice.same_parity
#check Branching.Program.Paper.LinearSlice.recover
#print axioms Branching.Program.Paper.LinearSlice.recover
#check Branching.Program.Paper.LinearSlice.unique
#print axioms Branching.Program.Paper.LinearSlice.unique

-- FixedLaw
#check Branching.Program.Paper.ClockProof.Fixed.incidence
#print axioms Branching.Program.Paper.ClockProof.Fixed.incidence
#check Branching.Program.Paper.ClockProof.Fixed.exists_layer
#print axioms Branching.Program.Paper.ClockProof.Fixed.exists_layer
#check Branching.Program.Paper.ClockProof.Fixed.deletion
#print axioms Branching.Program.Paper.ClockProof.Fixed.deletion
#check Branching.Program.Paper.ClockProof.Fixed.retained
#print axioms Branching.Program.Paper.ClockProof.Fixed.retained

-- FineGrid
#check Branching.Program.Paper.ClockProof.Mesh.pos
#print axioms Branching.Program.Paper.ClockProof.Mesh.pos
#check Branching.Program.Paper.ClockProof.Mesh.initial
#print axioms Branching.Program.Paper.ClockProof.Mesh.initial
#check Branching.Program.Paper.ClockProof.slackErrors
#print axioms Branching.Program.Paper.ClockProof.slackErrors
#check Branching.Program.Paper.ClockProof.Model.advanceFine
#print axioms Branching.Program.Paper.ClockProof.Model.advanceFine
#check Branching.Program.Paper.ClockProof.Model.envelopeFine
#print axioms Branching.Program.Paper.ClockProof.Model.envelopeFine
#check Branching.Program.Paper.ClockProof.Model.selectFine
#print axioms Branching.Program.Paper.ClockProof.Model.selectFine
#check Branching.Program.Paper.ClockProof.Mesh.wp
#print axioms Branching.Program.Paper.ClockProof.Mesh.wp
#check Branching.Program.Paper.ClockProof.Mesh.rp
#print axioms Branching.Program.Paper.ClockProof.Mesh.rp
#check Branching.Program.Paper.ClockProof.Mesh.lp
#print axioms Branching.Program.Paper.ClockProof.Mesh.lp
#check Branching.Program.Paper.ClockProof.Model.obtain_fine
#print axioms Branching.Program.Paper.ClockProof.Model.obtain_fine

-- LinearCount
#check Branching.Program.Paper.LinearSlice.double
#print axioms Branching.Program.Paper.LinearSlice.double
#check Branching.Program.Paper.LinearSlice.one
#print axioms Branching.Program.Paper.LinearSlice.one

-- BitEntropy
#check Branching.Program.Paper.Encoded.generating
#print axioms Branching.Program.Paper.Encoded.generating
#check Branching.Program.Paper.Encoded.entropy_eq
#print axioms Branching.Program.Paper.Encoded.entropy_eq
#check Branching.Program.Paper.Encoded.entropy_lt
#print axioms Branching.Program.Paper.Encoded.entropy_lt
#check Branching.Program.Paper.Encoded.entropy_bound
#print axioms Branching.Program.Paper.Encoded.entropy_bound

-- FixedStep
#check Branching.Program.Paper.ClockProof.Model.layer_bounds
#print axioms Branching.Program.Paper.ClockProof.Model.layer_bounds
#check Branching.Program.Paper.ClockProof.Model.layer_start
#print axioms Branching.Program.Paper.ClockProof.Model.layer_start
#check Branching.Program.Paper.ClockProof.Model.layer_step
#print axioms Branching.Program.Paper.ClockProof.Model.layer_step

-- SharpCylinder
#check Branching.Program.Paper.Encoded.thin
#print axioms Branching.Program.Paper.Encoded.thin
#check Branching.Program.Paper.Encoded.remote
#print axioms Branching.Program.Paper.Encoded.remote
#check Branching.Program.Paper.Encoded.sharp
#print axioms Branching.Program.Paper.Encoded.sharp

-- FineClock
#check Branching.Program.Strong.FineScales.scales
#print axioms Branching.Program.Strong.FineScales.scales
#check Branching.Program.Strong.FineScales.enough
#print axioms Branching.Program.Strong.FineScales.enough
#check Branching.Program.Strong.FineScales.logp
#print axioms Branching.Program.Strong.FineScales.logp
#check Branching.Program.Strong.FineScales.logE
#print axioms Branching.Program.Strong.FineScales.logE
#check Branching.Program.Strong.FineScales.weight
#print axioms Branching.Program.Strong.FineScales.weight
#check Branching.Program.Strong.FineScales.prepared
#print axioms Branching.Program.Strong.FineScales.prepared
#check Branching.Program.Strong.FineScales.margin
#print axioms Branching.Program.Strong.FineScales.margin
#check Branching.Program.Strong.FineScales.sliver
#print axioms Branching.Program.Strong.FineScales.sliver
#check Branching.Program.Strong.FineScales.extract
#print axioms Branching.Program.Strong.FineScales.extract
#check Branching.Program.Strong.FineScales.costs
#print axioms Branching.Program.Strong.FineScales.costs
#check Branching.Program.Strong.FineScales.budgets
#print axioms Branching.Program.Strong.FineScales.budgets
#check Branching.Program.Strong.FineScales.pack
#print axioms Branching.Program.Strong.FineScales.pack
#check Branching.Program.Strong.finite_graph_fine
#print axioms Branching.Program.Strong.finite_graph_fine
#check Branching.Program.Strong.finite_cube_fine
#print axioms Branching.Program.Strong.finite_cube_fine

-- LayerChain
#check Branching.Program.Paper.ClockProof.Model.cell_insert
#print axioms Branching.Program.Paper.ClockProof.Model.cell_insert
#check Branching.Program.Paper.ClockProof.Model.chain_bit
#print axioms Branching.Program.Paper.ClockProof.Model.chain_bit
#check Branching.Program.Paper.ClockProof.Model.drops
#print axioms Branching.Program.Paper.ClockProof.Model.drops
#check Branching.Program.Paper.ClockProof.Model.layer_diff
#print axioms Branching.Program.Paper.ClockProof.Model.layer_diff
#check Branching.Program.Paper.ClockProof.Model.layer_identity
#print axioms Branching.Program.Paper.ClockProof.Model.layer_identity

-- FixedBlue
#check Branching.Program.Paper.ClockProof.pow_moment
#print axioms Branching.Program.Paper.ClockProof.pow_moment
#check Branching.Program.Paper.ClockProof.Model.fix_blue
#print axioms Branching.Program.Paper.ClockProof.Model.fix_blue

-- LinearBits
#check Branching.Program.Paper.Encoded.combined
#print axioms Branching.Program.Paper.Encoded.combined
#check Branching.Program.Paper.Encoded.bit_fraction
#print axioms Branching.Program.Paper.Encoded.bit_fraction
#check Branching.Program.Paper.Encoded.bjs_finite
#print axioms Branching.Program.Paper.Encoded.bjs_finite
#check Branching.Program.Paper.Encoded.bjs_linear
#print axioms Branching.Program.Paper.Encoded.bjs_linear

-- PairCost
#check Branching.Program.Strong.log_charge
#print axioms Branching.Program.Strong.log_charge
#check Branching.Program.Strong.Slice.inside_card
#print axioms Branching.Program.Strong.Slice.inside_card
#check Branching.Program.Strong.Slice.far_nn
#print axioms Branching.Program.Strong.Slice.far_nn
#check Branching.Program.Strong.Slice.fixed_point
#print axioms Branching.Program.Strong.Slice.fixed_point

-- LayerChoice
#check Branching.Program.Paper.ClockProof.log_telescopes
#print axioms Branching.Program.Paper.ClockProof.log_telescopes
#check Branching.Program.Paper.ClockProof.Model.common_layer
#print axioms Branching.Program.Paper.ClockProof.Model.common_layer

-- FineTime
#check Branching.Program.Paper.Fine.finite_clockFine
#print axioms Branching.Program.Paper.Fine.finite_clockFine
#check Branching.Program.Paper.Fine.invertFine
#print axioms Branching.Program.Paper.Fine.invertFine
#check Branching.Program.Paper.Fine.timeFine
#print axioms Branching.Program.Paper.Fine.timeFine

-- FixedPairs
#check Branching.Program.Strong.Slice.fixed_sum
#print axioms Branching.Program.Strong.Slice.fixed_sum
#check Branching.Program.Strong.Slice.fixed_price
#print axioms Branching.Program.Strong.Slice.fixed_price
#check Branching.Program.Strong.Slice.fixed_pairs
#print axioms Branching.Program.Strong.Slice.fixed_pairs

-- LegacyGrid
#check Branching.Program.Paper.ClockProof.Model.fixed_grid
#print axioms Branching.Program.Paper.ClockProof.Model.fixed_grid
#check Branching.Program.Paper.ClockProof.Model.legacy_layer
#print axioms Branching.Program.Paper.ClockProof.Model.legacy_layer

-- FineTail
#check Branching.Program.Paper.Fine.window_big
#print axioms Branching.Program.Paper.Fine.window_big
#check Branching.Program.Paper.Fine.window_test
#print axioms Branching.Program.Paper.Fine.window_test
#check Branching.Program.Paper.Fine.sharp_count
#print axioms Branching.Program.Paper.Fine.sharp_count
#check Branching.Program.Paper.Fine.sharp_fraction
#print axioms Branching.Program.Paper.Fine.sharp_fraction
#check Branching.Program.Paper.Fine.sharp_every
#print axioms Branching.Program.Paper.Fine.sharp_every
#check Branching.Program.Paper.Fine.atFine
#print axioms Branching.Program.Paper.Fine.atFine
#check Branching.Program.Paper.Fine.window_eq
#print axioms Branching.Program.Paper.Fine.window_eq
#check Branching.Program.Paper.Fine.small_window
#print axioms Branching.Program.Paper.Fine.small_window
#check Branching.Program.Paper.Fine.power_countFine
#print axioms Branching.Program.Paper.Fine.power_countFine
#check Branching.Program.Paper.Fine.power_fractionFine
#print axioms Branching.Program.Paper.Fine.power_fractionFine
#check Branching.Program.Paper.Fine.power_everyFine
#print axioms Branching.Program.Paper.Fine.power_everyFine
#check Branching.Program.Paper.Fine.time_bound
#print axioms Branching.Program.Paper.Fine.time_bound
#check Branching.Program.Paper.Fine.rate_bound
#print axioms Branching.Program.Paper.Fine.rate_bound
#check Branching.Program.Paper.Fine.joint_bound
#print axioms Branching.Program.Paper.Fine.joint_bound
#check Branching.Program.Paper.Fine.joint_exact
#print axioms Branching.Program.Paper.Fine.joint_exact

-- OldSlots
#check Branching.Program.Paper.ClockProof.Model.old_slots
#print axioms Branching.Program.Paper.ClockProof.Model.old_slots
#check Branching.Program.Paper.ClockProof.Model.old_reserve
#print axioms Branching.Program.Paper.ClockProof.Model.old_reserve
#check Branching.Program.Paper.ClockProof.Model.old_width
#print axioms Branching.Program.Paper.ClockProof.Model.old_width
#check Branching.Program.Paper.ClockProof.Model.interval_clock
#print axioms Branching.Program.Paper.ClockProof.Model.interval_clock

-- DirectFine
#check Branching.Program.Paper.DirectFine.paper_time
#print axioms Branching.Program.Paper.DirectFine.paper_time
#check Branching.Program.Paper.DirectFine.paper_pair
#print axioms Branching.Program.Paper.DirectFine.paper_pair
#check Branching.Program.Paper.DirectFine.paper_obstruction
#print axioms Branching.Program.Paper.DirectFine.paper_obstruction
#check Branching.Program.Paper.DirectFine.paper_finite
#print axioms Branching.Program.Paper.DirectFine.paper_finite

-- FixedClass
#check Branching.Program.Strong.interval_entropy
#print axioms Branching.Program.Strong.interval_entropy
#check Branching.Program.Strong.interval_class
#print axioms Branching.Program.Strong.interval_class

-- Fifth
#check Branching.Program.Paper.DirectFine.fifth
#print axioms Branching.Program.Paper.DirectFine.fifth
#check Branching.Program.Paper.DirectFine.paper_fifth
#print axioms Branching.Program.Paper.DirectFine.paper_fifth

-- SimpleEndpoint
#check Branching.Program.Paper.LinearSlice.simple
#print axioms Branching.Program.Paper.LinearSlice.simple
#check Branching.Program.Paper.LinearSlice.endpoint
#print axioms Branching.Program.Paper.LinearSlice.endpoint
#check Branching.Program.Paper.LinearSlice.paper_simple
#print axioms Branching.Program.Paper.LinearSlice.paper_simple

-- FixedGraph
#check Branching.Program.Strong.interval_graph
#print axioms Branching.Program.Strong.interval_graph

-- FixedCube
#check Branching.Program.FixedReview.fixed_interval
#print axioms Branching.Program.FixedReview.fixed_interval
#check Branching.Program.FixedReview.fixed_error
#print axioms Branching.Program.FixedReview.fixed_error
