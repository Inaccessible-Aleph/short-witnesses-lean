# What Lean verifies

The two main lower bounds have Lean proofs. The [paper](output/pdf/short-witnesses-revised.pdf) and Lean use different proofs of some intermediate statements. In particular, the proof of the witness theorem uses a discrete schedule. The **general statement of Lemma 4** about arbitrary ordered labels has no complete Lean proof in this repository.

Use [the reproduction instructions](README.md#reproduce-the-lean-checks) for an independent build. The results can be inspected without a build in the [finite transcript](lean/check.log) and [additional transcript](lean/paper-check.log). Names below omit the prefix `Branching.Program` unless otherwise specified.

## Models and conclusions

| Paper | Entry points | What to check |
| --- | --- | --- |
| §1, Theorem 1 | [PaperWitnesses](lean/PaperWitnesses.lean), [PaperRounding](lean/PaperRounding.lean), [RareErrors](lean/RareErrors.lean) | `Paper.short_witnesses` chooses the positive coefficient and the length threshold before the graph, output bit, space budget and nonempty set of distinct inputs. The exponent, witness multiplier and space budget are real. The error event includes every acceptance of the wrong sign, including those with only long witnesses. |
| §1, Corollary 1 | [PublicClaims](lean/PublicClaims.lean), [MainResults](lean/MainResults.lean), [VertexGrowth](lean/VertexGrowth.lean) | `Review.weak_once` and `Review.consistent_length` quantify over all compatible accepting walks. `Review.one_short` requires an existential witness on each accepted input. `Family.Canonical.existential_read` gives the edge-list form for a fixed read bound. |
| §1, Theorem 2 | [PublicClaims](lean/PublicClaims.lean), [QThinDirect](lean/QThinDirect.lean), [ProbeReadout](lean/ProbeReadout.lean) | `Review.finite_bias` uses the exact integer inequality, including the strict threshold, base-two integer logarithms, 512 and 7. The state budget is global. A readout does not get a new time-dependent state for free. |
| §1, Corollary 2 | [PaperRandom](lean/PaperRandom.lean), [PaperLimits](lean/PaperLimits.lean), [PaperPrediction](lean/PaperPrediction.lean) | `Paper.prediction_limit` quantifies over ε before choosing a common ratio threshold. Each seed can choose its finite state type, machine and real readout in [−1,1]. The outer probability integral averages the uniform-input correlation. A positive advantage hypothesis excludes a zero integral. |
| Consequences of Corollary 2 | [PaperGrowth](lean/PaperGrowth.lean) | `growth_limit` gives the coefficient 3(1−θ)/50 with an arbitrary ε loss under an explicit denominator bound. `logarithmic_space` and `power_advantage` supply the estimates for the two regimes in the paper. The conversion of layered width to total states is a model argument in the text. |
| §§2–3, construction | [Canonical](lean/Canonical.lean), [Layout](lean/Layout.lean), [QuarticExpansion](lean/QuarticExpansion.lean), [PaperDegree](lean/PaperDegree.lean) | The field chart is on the actual input indices. `Paper.quartic_degree` gives equality with the list of four-input gates and a pair of ordered coefficients whose XOR is true on four distinct indices when ⌊N/5⌋ ≥ 4096. This encodes a surviving square-free term in the expansion. The conclusion is expressed in gate coefficients, without an abstract polynomial degree API. |
| Uniformity and the input measure | [UniformMain](lean/UniformMain.lean), [QThinMain](lean/QThinMain.lean), [PaperCube](lean/PaperCube.lean) | `Family.Uniform.full_scale` and `output_eq` use the register language in §9. `Paper.cube_all` and `count_inputs` relate the fair-flip law to counting on the whole Boolean cube. Bit-level simulation of a register program is a separate complexity argument. |
| §3, Lemmas 1–3 and Appendix A.1 | [WeightedRank](lean/WeightedRank.lean), [TraceBias](lean/TraceBias.lean), [PaperAlternatives](lean/PaperAlternatives.lean), [PaperCorners](lean/PaperCorners.lean) | `Branching.Weighted.weighted_rank` uses a factorization to express a rank upper bound. The pole argument selects a live block. `Paper.fiber_density` uses a constant-output machine to obtain both densities at an explicit sufficient size. `Paper.four_corners` works for arbitrary nonnegative finite weights and real kernels. |

## Proof routes for the two bounds

**Witnesses.** The walk relation in [WitnessGraph](lean/WitnessGraph.lean) records tested literals. Silent choices add no tests. The proof only needs finite walks and permits cycles. The bound is therefore applicable to acyclic graphs. [ShortSchedule](lean/ShortSchedule.lean), [ShortGraph](lean/ShortGraph.lean), [UniformCube](lean/UniformCube.lean) and [ShortTradeoff](lean/ShortTradeoff.lean) provide the discrete layer, graph matching, cube counting and finite tradeoff used by the real theorem. The discrete layer has a per-label budget. The general hypothesis of Lemma 4 is a bound on the total certificate length at each input. Applying the discrete result to the witness problem does not prove the more general lemma.

**One record and the no-table estimate.** [SegmentRecords](lean/SegmentRecords.lean), [FiniteMachine](lean/FiniteMachine.lean), [QProbeRecord](lean/QProbeRecord.lean) and [TripleReplay](lean/TripleReplay.lean) implement the local checks, replay and cancellation used in §§5–7. The proof uses the particular screening and replay predicates in these modules. The additional quantification over arbitrary local trajectory predicates in Proposition 1 is not a separate exported interface.

[PaperScales](lean/PaperScales.lean) gives a dyadic estimate directly from the colored-segment bound. [PaperTail](lean/PaperTail.lean) reserves the minimum charges of the other two blocks, improving the available slack from 18 to 5. This allows a dyadic exponent at least 2^(k−20)/ℓ. The theorem `Paper.no_table` has exactly the exponential constant 1/2−exp(−1) and the term 2^(−67b−B) of Proposition 2. Its proof uses [rational moments](lean/ReadConcentration.lean) and [dyadic costs](lean/DyadicTail.lean). Appendix A.2 uses iterated Hölder instead. The general Hölder inequality for read-bounded families in that appendix is not separately proved here.

**Visit tables.** [PaperTables](lean/PaperTables.lean) proves `Quartic.Thin.Menu.normalize`, the two-sided signed bound for a fixed output machine, given a menu depending on the entire public sample. Capacity is expressed as at most 2^a tables, with pS+a+B ≤ b. Rejection is bounded for each input separately. For a prediction readout, one uses the sign choice in `Readout.optimal`. The general normalization theorem has the signed interface. [PaperScales](lean/PaperScales.lean) instantiates the full menu for the dense state bound and exports the sparse state bound of Proposition 4. The sparse argument uses [QThinTable](lean/QThinTable.lean) and [QThinPrice](lean/QThinPrice.lean).

[PaperAlternatives](lean/PaperAlternatives.lean) gives the following finite consequences under the strict bias hypothesis of Theorem 2. Here j is the integer logarithm of L. These inequalities make the losses explicit. Passing to little-o notation for these two alternative derivations is left to the text.

| Choice | Verified time inequality |
| --- | --- |
| No sample | 3NL < 50T + 3N(540 + 5j + 5⌊log₂ B⌋) |
| Dense table | 3NL < 60T + 3N(640 + 6j) |
| Sparse table, Theorem 2 | 3NL < 50T + 3N(512 + 7j) |

## Ordered labels and continuous disclosure

| Step in §8 | Checked statement and boundary |
| --- | --- |
| §8.1, Lemma 5 | [PaperPower](lean/PaperPower.lean) and [PaperKraft](lean/PaperKraft.lean) prove the two-section and mass inequalities by induction. The free branch retains a heavier section for each class. [PaperEntropy](lean/PaperEntropy.lean) proves the entropy inequality for finite nonempty support classes and strictly positive reference marginals. The paper's deletion of fixed coordinates and zero-mass atoms precedes this interface. |
| Uniformity at the endpoints | [PaperUniform](lean/PaperUniform.lean) proves an error bound of 16(1−α)/ln 2 for the weighted literal cost on 1/2 ≤ α < 1, including q = 0 and q = 1. |
| §8.2, conditional entropy | [PaperHistory](lean/PaperHistory.lean) defines the class of inputs agreeing in the disclosed data and all exterior bits. The class-size ratio gives the one-bit entropy drop. `History.entropy_derivative` proves the log-retention derivative for fixed disclosure data on a uniform support. |
| Common scale | [PaperClock](lean/PaperClock.lean) differentiates the independent-mask polynomial and proves simultaneous scale selection on a finite grid, given the derivative and sign and endpoint hypotheses. |
| Finite grid | [PaperGrid](lean/PaperGrid.lean) proves finite stopping for the specified time sequence. `Clock.propagate` proves the exponential lower envelope **assuming** the one-step inequality, initial value and error budget. |
| Clock sampling | [Disclosure](checks/Disclosure.lean) proves survival, light and heavy hit estimates with the input and marked labels fixed. For any statistic of the early and final sets, `reverse_experiment` identifies the two-stage law with a final sample followed by independent thinning. |
| Averaging light and heavy coordinates | [Disclosure](checks/Disclosure.lean) proves the entropy square-root estimate, literal replacement and aggregation across weighted histories. Given the conditional hit bounds, total miss estimate, marginal entropy sum and conditional certificate inequality, `Disclosure.step` derives the one-step entropy bound with the error terms retained. |
| Truncation before Jensen | `second` gives the exact second moment for a thinned list. `truncate` handles independent masks and omitted sets. Given the starting entropy bound and pointwise upper bound by mask size, it proves that at least half of the entropy guarantee remains at explicit thresholds on both means and lengths. |
| Distance extraction | In the same standalone file, `jensen` handles the class size on the truncated event. `distance` obtains a distance from the binomially weighted lower bound for a fixed omitted set. The generating-function proof below keeps the cutoff. |
| General Lemma 4 | The remaining gap is to construct the joint mask and clock process and derive all inputs to these estimates from the sole total certificate budget. This includes initial entropy, conditioning on complete disclosure histories and integrating the fixed-input estimates, a common asymptotic choice of errors, identifying the class statistic in the truncation estimate and the counting step that supplies a single allowed omitted set. |

### Two independent finite estimates for §8.2

The [standalone Lean check](checks/Disclosure.lean) imports only Mathlib. Its twelve axiom reports are recorded [separately](checks/disclosure.log). It uses explicit assumptions so that the remaining probabilistic implications are visible.

* For the step, write R = hr and Z = sr. Let ε bound the weighted cost error. The inequality proved for the next value is
  `f' ≥ (1−2R)f − (3/ln 2) exp(−Z/2) − (2R + α/(1−α))g − 2ε`.
  The index weights count both symbols. Their total is at most twice the expected mask size. The square-root bound uses the total heavy miss mass and permits zero symbol probabilities.
* For extraction use natural logarithms and let n = ut. Assume the lower bound on the retained sum is exp(λn)−1 and λn ≥ 4. Set C = 4/λ and ζ = λ/(4C). If every retained distance j ≥ ζn has probability less than exp(−Cj), the probability at **every** retained j is at most exp(λn/4−Cj). The binomial theorem bounds the weighted sum by exp(λn/4)(1+t exp(−C))^u ≤ exp(λn/2), a contradiction. Only the nonnegative majorant is extended to all distances. The resulting distance lies in [ζn,2n].

## Reading the evidence

[Check.lean](lean/Check.lean) and [PaperCheck.lean](lean/PaperCheck.lean) print 63 type and axiom reports in all. Five are applications of existing theorems at explicit target types. The [paper manifest](lean/verified/paper.json) pins the check sources and lists the 37 further targets. Lean verifies the stated definitions and implications. The correspondence to external terminology, literature comparisons, priority of open problems, interpretation of past work and the questions in §10 require human assessment.
