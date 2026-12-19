# What Lean verifies

Lean proves both main lower bounds and [the general statement of Lemma 4](lean/PaperLemmaFour.lean). The [paper](output/pdf/short-witnesses-revised.pdf) gives two proofs of Lemma 4. The end-to-end formalization follows the discrete proof in §9.5. The continuous proof in §8.2 has separate component checks.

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

**Witnesses.** The walk relation in [WitnessGraph](lean/WitnessGraph.lean) records tested literals. Silent choices add no tests. The proof only needs finite walks and permits cycles. The bound is therefore applicable to acyclic graphs. [ShortSchedule](lean/ShortSchedule.lean), [ShortGraph](lean/ShortGraph.lean), [UniformCube](lean/UniformCube.lean) and [ShortTradeoff](lean/ShortTradeoff.lean) provide the discrete layer, graph matching, cube counting and finite tradeoff used by the real theorem. The witness proof uses this layer directly. For arbitrary ordered labels the [general proof](#lemma-4-from-the-total-budget) first derives the required per-group bound from the total length at each input. It uses no graph or witness assumptions.

**One record and the no-table estimate.** [SegmentRecords](lean/SegmentRecords.lean), [FiniteMachine](lean/FiniteMachine.lean), [QProbeRecord](lean/QProbeRecord.lean) and [TripleReplay](lean/TripleReplay.lean) implement the local checks, replay and cancellation used in §§5–7. The proof uses the particular screening and replay predicates in these modules. The additional quantification over arbitrary local trajectory predicates in Proposition 1 is not a separate exported interface.

[PaperScales](lean/PaperScales.lean) gives a dyadic estimate directly from the colored-segment bound. [PaperTail](lean/PaperTail.lean) reserves the minimum charges of the other two blocks, improving the available slack from 18 to 5. This allows a dyadic exponent at least 2^(k−20)/ℓ. The theorem `Paper.no_table` has exactly the exponential constant 1/2−exp(−1) and the term 2^(−67b−B) of Proposition 2. Its proof uses [rational moments](lean/ReadConcentration.lean) and [dyadic costs](lean/DyadicTail.lean). Appendix A.2 uses iterated Hölder instead. The general Hölder inequality for read-bounded families in that appendix is not separately proved here.

**Visit tables.** [PaperTables](lean/PaperTables.lean) proves `Quartic.Thin.Menu.normalize`, the two-sided signed bound for a fixed output machine, given a menu depending on the entire public sample. Capacity is expressed as at most 2^a tables, with pS+a+B ≤ b. Rejection is bounded for each input separately. For a prediction readout, one uses the sign choice in `Readout.optimal`. The general normalization theorem has the signed interface. [PaperScales](lean/PaperScales.lean) instantiates the full menu for the dense state bound and exports the sparse state bound of Proposition 4. The sparse argument uses [QThinTable](lean/QThinTable.lean) and [QThinPrice](lean/QThinPrice.lean).

[PaperAlternatives](lean/PaperAlternatives.lean) gives the following finite consequences under the strict bias hypothesis of Theorem 2. Here j is the integer logarithm of L. These inequalities make the losses explicit. Passing to little-o notation for these two alternative derivations is left to the text.

| Choice | Verified time inequality |
| --- | --- |
| No sample | 3NL < 50T + 3N(540 + 5j + 5⌊log₂ B⌋) |
| Dense table | 3NL < 60T + 3N(640 + 6j) |
| Sparse table, Theorem 2 | 3NL < 50T + 3N(512 + 7j) |

## Lemma 4 from the total budget

**Start with the statement.** The lemma is stated in §4.1. Section 8 gives the continuous proof and §9.5 explains the discrete proof. [PaperLemmaFour](lean/PaperLemmaFour.lean) exports `Information.Invisible.lemma4`. To read the same result with the definitions expanded, see `Independent.many_changes` in [Sampling](checks/Sampling.lean) and its [type transcript](checks/sampling.log). This second signature uses ordinary finite sums and Mathlib's `Finset.powersetCard`. It is a corollary of the checked lemma.

**Quantifiers.** The positive integer in the probability exponent is chosen from the real parameters K₀ and δ before any sequence of instances. The main proof needs δ > 0. The separate signature displays the paper's range K₀ ≥ 1 and 0 < δ < 1. The number p of labels tends to infinity at an arbitrary rate and Δ/N tends to zero, where Δ = N − log₂|Ω|. Eventually Ω is nonempty and 2|U| ≥ N. There is no growth condition relating p and N. The conclusion gives sequences B and j, the limits j/N → 0 and (Δ + √N)/j → 0, and eventually |B| ≤ δp, 1 ≤ j ≤ |U| and success probability at least 2^(−Cj). Both B and j are fixed before either random draw.

**Inputs and cost.** Label classes are numbered in their given finite order, with gaps allowed. The functions are total on words for convenience, with constraints only on Ω. Each `Option Bool` mask is indexed by a label and class. Consistency excludes contradictory literals in a realized class. `Ordered.correct` gives satisfaction by the class and `Ordered.later` requires every later class to violate a literal. A bound on the realized class numbers follows by taking their finite maximum. At each x in Ω, `totalLength` sums certificate sizes over all labels, including literals outside U. A coordinate used by two labels is charged twice. The only length bound is this sum ≤ K₀|U| at each x.

| Proof step | What the code derives |
| --- | --- |
| [PaperBuckets](lean/PaperBuckets.lean), `trim` | Use q constant groups of size at most 2p/q. Put K = ⌈K₀⌉ and flag groups of load above ⌊u/(8192b)⌋. At most 8192Kb groups are flagged per input. A common pattern on L costs at most q bits of deficit. Flagged groups become empty. Every remaining group has the required bound everywhere on L. |
| [PaperInvisible](lean/PaperInvisible.lean), `finite` | [JointTest](lean/JointTest.lean) combines the retained labels into ordered tuples. Their costs on U are bounded by the sums of original costs. [ShortSchedule](lean/ShortSchedule.lean) supplies the interval, red and blue groups and the entropy bound. The hypotheses of this finite step are discharged in `lemma4`. |
| [PaperDistance](lean/PaperDistance.lean), `distance` | [Hamming](lean/Hamming.lean) supplies separated pairs. [Incidence](lean/Incidence.lean) counts inclusion of a fixed difference in a uniform t-set. Summing over pairs and maximizing over distances yields one j with j ≤ t ≤ Sj and success on L of at least 2^(−2t). There is no parity or disjointness requirement on the difference. |
| [PaperInvisible](lean/PaperInvisible.lean), `uniform_formula` and `finite` | Omit all original indices in the flagged or blue groups. If 1/r ≤ δ and q = 2r(8192K+1)b then r·|B| ≤ p. Each success on L counts on Ω. The density loss gives 2^(−q−2t) ≥ 2^(−3Sj), where S = 2^(q+8)(q+8). |
| [PaperLayerScale](lean/PaperLayerScale.lean), `scales` and [PaperLemmaFour](lean/PaperLemmaFour.lean), `lemma4` | Round the deficit up. Take ℓ = ⌈√(Nh)⌉ with h = 16(Δ+1)+16q+16+S+√N. Eventually the interval fits in U. Both limits hold for every choice with ℓ ≤ Sj and j ≤ 2^(H(q))·ℓ. The constant C = 3S works for all instances. |

**Probability.** [UniformSamples](lean/UniformSamples.lean) and [LayerMean](lean/LayerMean.lean) enumerate sublists in a fixed coordinate order. `Independent.sampling` proves equality with the sum over *all* j-subsets of U divided by the binomial coefficient, averaged over all x in Ω. It proves coverage and absence of duplicate subsets and identifies the Pascal recurrence with `Nat.choose`. The summand flips precisely the selected coordinates and tests membership in Ω and equality of every label outside B. No conditioning on success, the common flag pattern or a sampled input remains.

## The continuous proof in Section 8

The discrete proof above has no probabilistic premises from the following table. These checks document how much of the separate continuous argument has been translated.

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
| Boundary of the clock proof | The joint mask and clock process, full conditioning and error choices, and application of truncation and counting to that process have not all been connected in Lean. The general lemma is proved independently of this route. |

### Two independent finite estimates for §8.2

The [standalone Lean check](checks/Disclosure.lean) imports only Mathlib. Its twelve axiom reports are recorded [separately](checks/disclosure.log). It uses explicit assumptions so that the remaining probabilistic implications are visible.

* For the step, write R = hr and Z = sr. Let ε bound the weighted cost error. The inequality proved for the next value is
  `f' ≥ (1−2R)f − (3/ln 2) exp(−Z/2) − (2R + α/(1−α))g − 2ε`.
  The index weights count both symbols. Their total is at most twice the expected mask size. The square-root bound uses the total heavy miss mass and permits zero symbol probabilities.
* For extraction use natural logarithms and let n = ut. Assume the lower bound on the retained sum is exp(λn)−1 and λn ≥ 4. Set C = 4/λ and ζ = λ/(4C). If every retained distance j ≥ ζn has probability less than exp(−Cj), the probability at **every** retained j is at most exp(λn/4−Cj). The binomial theorem bounds the weighted sum by exp(λn/4)(1+t exp(−C))^u ≤ exp(λn/2), a contradiction. Only the nonnegative majorant is extended to all distances. The resulting distance lies in [ζn,2n].

## Reading the evidence

[Check.lean](lean/Check.lean) and [PaperCheck.lean](lean/PaperCheck.lean) print 69 type and axiom reports in all. Five are applications of existing theorems at explicit target types. The [paper manifest](lean/verified/paper.json) pins the check sources and lists the 43 further targets, including six for the general ordered-label proof. The two finite-sum reports and twelve standalone clock reports are separate. Lean verifies the stated definitions and implications. The correspondence to external terminology, literature comparisons, priority of open problems, interpretation of past work and the questions in §10 require human assessment.
