# Guide to the Lean proofs

## Short witnesses and state prediction

The [index](results/main/declarations.tsv) gives the locations, defining modules and names of the 281 selected declarations. The import closure contains 316 source modules.

The table below gives some routes through the main paper.

| Location | Argument |
| --- | --- |
| §6.3 | Prediction with a seed and fractional covers (Corollaries 4 and 5) |
| §8.3 | Time inversion, the variable error scale and the family bound. See the limits below. |
| §9.3 | Fixed-layer interval and cutoff count |
| §9.4 | Prediction, early stopping, reproduction, clock proof and local tests |
| Appendix C.1 | Discrete proof of Lemma 4 |
| Appendix C.2 | Turing machine simulation and field-operation count |

The following table gives implementation details for mathematical descriptions in the text. Supporting definitions and lemmas can occur outside the selected endpoint index.

| Argument | Module | Declaration |
| --- | --- | --- |
| Ordinary strong conversion in §9.2 | [StrongModel](lean/StrongModel.lean) | `Branching.Program.StrongModel.ordinaryReadOnce` |
| Per-coordinate bound and vertex count in §9.2 | [ShortWitness](lean/ShortWitness.lean) | `Branching.Program.ShortWitness.readKVertices` |
| Finite count in Appendix B | [CutoffBounds](lean/CutoffBounds.lean) | `CutoffBounds.finite_count` |

The matching window in §8.3 uses [`Branching.Program.Strong.select_size`](lean/ClockCounts.lean) on the singleton integer window ⌊j/2⌋ ≤ s and 2s ≤ j. The application in [ProtectedExtraction](lean/ProtectedExtraction.lean) has even j. Appendix C.1 uses the rational approximation developed in [RationalLog](lean/RationalLog.lean). For its layer scale [`height p`](lean/SemanticScale.lean) is 2^(2p+16) and the [upper endpoint](lean/SemanticScale.lean) is 2^(height p) times the lower endpoint. Substituting q for the number of groups gives A_q = 2^(2q+16) and M = 2^(A_q), as defined at the beginning of Appendix B.

## Scope of the formal statements

The proofs of Theorem 1(i), Theorem 2 and the finite selector information inequality reach the displayed conclusions. **Theorem 1(ii) in its full range and the exact slice bias following Proposition 6 have paper proofs with partial Lean coverage.** The table under “Varying the number of tolerated errors” identifies the missing implications. There is no logarithmic-order time theorem for arbitrary mean loads.

## Main paper and scope of the comparison

Theorem 1 is the same-deadline statement. Part (i) fixes η > 0 before choosing the threshold. Part (ii) chooses one absolute threshold before the graph, the target, the integer error exponent and the cutoff. The bound uses only negatives accepted by T. Theorem 2 gives a finite prediction bound for total states. The prediction problem has its own proof, separate from the entropy argument for witnesses.

The comparison in Sections 1.1 and 1.3 uses a separate function from [Xiao and Huang](https://arxiv.org/abs/2612.38952v1). The implication for Jukna’s length-N problem, the deduction for some (1+c)N, and the odd-parity branch with its exact completion are arguments on paper. The count of zero inputs and the zero-query advantage use their equation (4). No Lean declaration in this distribution asserts these claims about their function. The [SCPmath working paper](https://github.com/Science-Frontier-Organization/scpmath/blob/6f9c2f05a169ba9f690c067a4e722e284b3762e065a05646794332e94a127595/phase6/source/BOOLEAN_ONCE_PAPER.md) and its allowance for distinct rereads enter the comparison only. Neither main proof assumes a result from these sources.

### Precision in the literature comparison

[CorrelationPrecision](lean/CorrelationPrecision.lean) contains a numerical implication. It asserts no correlation bound for an external function on its own.

| Result | Starting assumptions | Conclusion | External input |
| --- | --- | --- | --- |
| §1.3, `Precision.exponent` | Fixed 0 < α < 1/9, positive coefficient γ, v = log₂(n/s), k = ⌈αv⌉ | γn 2^(−9k)/k⁷⁴ > s eventually. Taking any smaller positive coefficient gives divergence after division by s. | None |
| §1.3, `Precision.timeBound` | βN ≤ n, W ≥ 1, W ≤ s ≤ 2W, log₂(1/δ) ≤ W, r = log₂(N/W) tends to infinity | For each a < αβ, time exceeds aNr eventually for advantage δ. In the paper W = S + log₂(2/δ) and s = ⌈W⌉. Each coefficient below β/9 is obtained by a fixed choice of α. | The implication from T ≤ αnv to the correlation estimate of [Kernel R, Theorem 10](https://doi.org/10.5281/zenodo.25227544) |
| Theorem 2 and Corollary 4 | The common explicit quartic, at most 2^S total states per seed and the stated readout advantage | Finite bias bound and coefficient 3/50 for the precision-dependent limit | None from Kernel R |

The width comparison, the full-input degree calculation for the other family and the priority discussion are paper arguments. Neither the other preprint's construction nor its Lean library is imported.

## Two models

An accepting witness is a walk whose tested literals fit the input. Silent choices are free. The vertex budget counts all vertices. The walk formulation allows cycles. Deleting loops preserves compatibility and cannot increase the query count. A layering argument must include the clock in the state when layer-specific transition functions are used.

| Paper | Lean entries | Interpretation checked |
| --- | --- | --- |
| Theorem 1(i) | [SquareRootTime](lean/SquareRootTime.lean) — `WitnessTimeBounds.protectedDeadline`, `filter_iff`, `filter_short` | Fix η > 0 and then a threshold R₀. For any graph, target, deadline and nonempty subset of positives with one timely witness each, the same cutoff defines the negative count. With R = N/(S+d+2) ≥ R₀, the bound is 2^(−301) N √(ln R)/ln ln R. Nonnegative S follows from the source vertex. |
| Corollary 1 | [WitnessLowerBound](lean/WitnessLowerBound.lean) — `linearDeadline` | For fixed K and η > 0 one coefficient and starting length work for every integer T ≤ KN. The hypothesis charges only negatives with a witness by T. Cycle deletion and the exact counter filter permit the use of `short_witnesses`, which counts all accepted negatives of the filtered graph. |
| Corollary 2 | `weak_once`, `consistent_length`, `readKVertices`, `ordinaryReadOnce` | Distinguish universal bounds on consistent paths from a separate witness for each positive, with a simultaneous bound on every variable. The historical ordinary-model conversion accounts for a possible new vertex. The adversarial strategy game is outside this result. |
| Corollary 3 | [ProtectedCoverage](lean/ProtectedCoverage.lean) — `WitnessTimeBounds.protectedTail`, `Protected.power_count`, `Protected.power_fraction`, `Protected.everyPath` | Every function a tending to infinity gives the two strict inequalities at T < 2^(−301) N √a(N)/ln a(N), with U = exp(a(N)). The joint and conditional exponents have offsets 2 and 6. For polynomial size fix 0 < α < 1 and use γ = (1+α)/2. The fraction uses the exact cutoff with a(N) = (1−γ) ln N. |
| Theorem 2 | `finite_bias`, `predictionTime`, `jointCounts` | The sum of the absolute differences of joint counts is divided by 2^N. Verify both the factor 10 and the strict inequality. The program has at most 2^S total states. |
| Corollary 4 | `real_observer`, `randomized_prediction`, `seeded_time`, `prediction_limit` | An independent seed can select a separate deterministic program. The observer may know the seed. Its real score lies in [−1,1]. The time and state caps hold seed by seed. |
| Corollary 5 | [DeterministicCover](lean/DeterministicCover.lean) | Entry 223 counts each selector’s own negative inputs. Entries 201–203 bound the result by the graph error term. The limiting assertion follows with the same clocks. Entries 224–227 handle the joint law and mutual information. |

The two kernel checks for prediction follow the actual proof bodies. The finite theorem `MainTheorems.finite_bias` must reach `Quartic.SparseTable.sparse`, `table_count`, `cost_record`, `Dyadic.tail` and `Branching.Weighted.weighted_rank`. The limit theorem `prediction_limit` must reach `MainTheorems.finite_bias` and `seeded_time`. The zero-table argument for fixed advantage is indexed separately under Proposition 2. In an externally clocked width-W model, disjoint layers use at most (T+1)W states.

### From the test budget to the square-root rate

Theorem 1(i) is entry 193 of the [complete index](results/main/declarations.tsv), counting data rows from one. Entries 194–196 concern the fixed-η part of Corollary 3. The source of its full constant is `Protected.window_test` at entry 197. It uses a(N) ≥ exp(2) eventually, with no monotonicity assumption. The function `Protected.atRate` divides by 2^301.

The [current table](results/main/current.tsv) contains 236 entries. The [earlier table](results/main/earlier.tsv) contains 45. Both are verified as disjoint, order-preserving parts of the full table. Rows 29, 112 and 113 of the full index use older double-logarithmic deadlines. Row 198 is the nine-row special case. Row 239 supplies the deterministic construction in Proposition 6. The fourth-root estimate is separate from the proof of the square-root rate. Entries 189 and 191 count all acceptance errors in intermediate graphs. Entry 192 performs the deadline filter before entry 193 exposes the claimed quantifiers.

1. [WeightedDisclosure](lean/WeightedDisclosure.lean) applies the ordered certificate inequality on a cell with any positive weights. Frozen bits are omitted before charging. [LiteralSurplus](lean/LiteralSurplus.lean) and [WeightedLiterals](lean/WeightedLiterals.lean) separate the light contribution from the heavy unhit mass. The tangent for a heavy sign costs an exponential term and a multiple of its unhit mass. [MaskCharges](lean/MaskCharges.lean) separately checks the fixed-mask averages for arbitrary common marginals, including empty masks.
2. [LikelihoodLevels](lean/LikelihoodLevels.lean) proves the adjacent-level sum for each sign. [ProtectionReports](lean/ProtectionReports.lean) moves the selected bit's report past the other reports. [ReportExcess](lean/ReportExcess.lean) charges the excess after this averaging and restores the original mass before applying `Model.missed`. This preserves the original clock law even for heavily biased posteriors.
3. [ReportedEntropy](lean/ReportedEntropy.lean) computes the derivative under independent retention. [ProtectionComparison](lean/ProtectionComparison.lean) proves both inequalities in the comparison with the unreported experiment. It uses the report (false, 0) for the lower comparison and an entropy tangent for the upper one. A right derivative suffices at the left endpoint of the maximizing interval.
4. [EntropyWindow](lean/EntropyWindow.lean) bounds the normalization and the terminal likelihood. [ProtectedWindow](lean/ProtectedWindow.lean) keeps one batch through a doubling. [DoublingSchedule](lean/DoublingSchedule.lean) budgets the successive tolerances from both endpoints. [EntropyPropagation](lean/EntropyPropagation.lean) proves `Schedule.propagateMean` for a uniform source on a nonempty cell with average active load at most K times its number of active coordinates. The derived `Schedule.propagate` uses `Model.Budget K`, the per-input total charge bound including exterior bits. Its explicit scale conditions are discharged inside `PropagationScales.terminal` for the original graph.
5. [PropagationScale](lean/PropagationScale.lean) chooses the least adequate spacing and proves a linear exponent for its cost. [ProtectedExtraction](lean/ProtectedExtraction.lean) fixes one set of blue labels before selecting the distance. The internal finite bound counts all accepted negatives. [ShortFilter](lean/ShortFilter.lean) makes these exactly the negatives that have an original walk by the same deadline.
6. [SquareRootTime](lean/SquareRootTime.lean) handles the error exponent, real space allowance, rounding and inversion. It fixes η before the threshold, without assuming exactness, a per-address quota or a lower bound on the fraction of positives covered. [ProtectedCoverage](lean/ProtectedCoverage.lean) derives both early fractions and takes T = ⌈Bₐ⌉ − 1 for the strict every-path interpretation. The exceptional set can vary with the graph.

In the clock proof the Lean parameter `d` of `Protection.Window` is ξ, the level parameter `L` is 1/ξ and the local grid variable `u` runs from 1 to 2. The graph scales `m, D, p, E` correspond to L, ℓ, p, W in Lemma 6. The horizon `T` of `Schedule.propagate` corresponds to the real clock time s* in Lemma 9. The `T` of `protectedDeadline` is the integer test deadline.

[LayerOverhead](lean/LayerOverhead.lean) proves the finite logarithmic loss used in the comparison of width with total states. Disjoint-layer simulation and the elementary little-o interpretation are explained in the article. The result for Kernel R still takes its external bound as an input.

### Varying the number of tolerated errors

The paper uses D for the integer in the bound 2^(N−D). In the Lean scale parameters, D denotes the paper’s ℓ and E denotes W. The adjustable exponent is F in the graph argument and B in the real-valued bounds. All statement numbers below refer to the [complete table](results/main/declarations.tsv).

| Entries | Entry point | Quantifiers and interpretation |
| --- | --- | --- |
| 212–214 | [ProtectedExtraction](lean/ProtectedExtraction.lean), `scaled_extract` | Independently of the rank condition, one blue set and one distance j satisfy D ≤ j W⁶ and j W² ≤ 2D. The mean certificate budget is used before choosing the density. |
| 215–216 | `scaled_graph`, `scaled_cube` | The intermediate graph counts all errors. The size condition NW¹² ≤ D² is used to infer j² ≥ N. |
| 217–219 | [SquareRootTime](lean/SquareRootTime.lean), `precision_deadline` | The counter cuts off both kinds of paths. The final theorem assumes only the cardinality of timely negatives and the graph size, with a nonempty timely subset of the target. `precision` is min{D/(S+d+2), (D²/N)²}, so this verifies Theorem 1(ii) when the second term does not bind. The threshold precedes D and there is no rank hypothesis in this theorem. |
| 220–222 | [ProtectedCoverage](lean/ProtectedCoverage.lean), `common_fiber` | A joint count, a conditional estimate and a strict union bound with exp(a(N)) ≤ (D²/N)². The index type is finite and nonempty. Each member has its own vertex type and deadline. |
| 243 | `linear_precision` | For any fixed real K there is C ≥ 1 such that T ≤ KN implies either D ≤ C(S+d+2) or D² ≤ CN. This explicit dichotomy implies the linear bound whenever D/√N tends to infinity. |
| 244 | `common_input` | Under the same restriction exp(a(N)) ≤ (D²/N)², nonemptiness follows when log₂ m+S+6 ≤ D/exp(a(N)). The strict estimate includes equality at this boundary. |
| 245–247 | [DeterministicCover](lean/DeterministicCover.lean), `Selectors.information_bits` | The binary success event and the finite prediction estimate give the explicit information lower bound in bits, including success probability one. Soundness is on all inputs. |
| 248–250 | [ComplementaryLabels](lean/ComplementaryLabels.lean), `OrderedSlots.recutting` | A blue set of size at most p/h touches at most three original slots per interval of length at most 2L. This is a necessary condition on changes. Empty intervals are allowed. The graph examples are on paper. |
| 251–255 | [EntropyPropagation](lean/EntropyPropagation.lean), `profile_step`, `Window.light_tail` | The clock step retains the actual unhit tail moment for any nonnegative tangent. The faster propagation estimate uses tail probability at most exp(−16y) above degree y/s*. |
| 256–262 | [UnitVectorThreshold](lean/UnitVectorThreshold.lean), `SparseRows.early_count`, `early_ratio` | The exact time law implies a joint count by support. The normalization step controls the effect of the whole-cube bias. |
| 263–267 | [WitnessCovers](lean/WitnessCovers.lean), `ColumnSampling.kernel_bound` | The sampling count assumes sign vectors with pairwise inner product at most 1/128 on the full universe and a column pool of at least a sixteenth of that universe. |
| 268–270 | `Selectors.cube_balance`, `SparseRows.expansion`, `SparseRows.product_sign` | The one-state predictor bounds the normalization error by 40 times the number of supports divided by 2^⌊N/2^600⌋. Entry 270 gives cancellation under the stated sign-reversing permutations. |
| 271–274 | [ProtectedExtraction](lean/ProtectedExtraction.lean), `Witness.column_average`, `Information.column_excess` | The fourth moment removes the red factors before averaging over the columns. A violation gives a regular average with a gate blind to the sampled coordinates. |
| 275–278 | `PropagationScales.truncate`, `few_poles`, `Strong.budget_alternative` | The graph proof splits at D² = NW¹². In the smaller regime the working scale is ⌊D/W⁸⌋. A violation forces a regular excess with (2^18 J)² ≤ q. |
| 279–281 | [SquareRootTime](lean/SquareRootTime.lean), `SuperlinearTime.deadline_alternative` | The original graph and deadline hypotheses at R_D imply the square-root time bound **or** `Strong.excess N`. No assumption excludes this alternative. |

**Full error range.** The fixed-η result includes η > 1. The paper applies Appendix A.2 to trace signs and uses affine cancellation with the blue gate. The simple-pole estimate and the step from the abstract sampling bound to the exclusion of `Strong.excess N` are outside this Lean development. Entries 267 and 281 are separate checks. The linear-budget and common-input consequences beyond the restrictions in rows 219, 243 and 244 use the paper proof.

**Deterministic asymptotic.** The exact expression in §10 uses the binary enumeration to find affine cosets in both pools, completes a character sum on each coset and proves surjectivity. The formal count retains the individual imbalances. Replacing them by (−1)^b q^(−t) and simplifying the error asymptotically are paper arguments. Entry 239 proves existence, exact running time and the Hamming-ball lower bound of Proposition 6.

### Fractional covers and the local entropy coefficient

In entries 200–203 and 211, k bounds the graph witness while t is the selector horizon. The selectors may overlap or miss some members of the designated set. Their average selection weight there must be at least one. The graph is unconstrained in size. The finite selector family is represented on a common finite state type, which can be achieved by padding with unreachable states. Only the selector clock has a logarithmic lower bound here. The application to graphs with small selector families is conditional on producing such a family.

The activity set in entry 204 can have dependent exterior coordinates. For a bit in this set, the proof pairs a word with its flip, charges the union of the two sets of marks and uses the tangent to the exponential before averaging. The example in entries 205–210 has a single active fair bit and 2r independent label clocks. In entry 210, negligible means a(h)/h tends to zero as h decreases to zero. This is a limitation of the local inequality. No closure under flips enters Lemma 9 or Theorem 1.

The five-factor product comparison in Table 1 uses the cited external probability estimate. Entry 134 covers only the numerical consequence of the separate Kernel R hypothesis. Entry 121 is for polynomial width. The general layer conversion also uses the disjoint-layer simulation and the bound on the cost of recording time.

The law in entry 227 is given by conditional weights w(x,i) with marginal μ(i). The variable q is the actual success probability. The sum of natural-log costs is |L| times the mutual information in nats. Dividing by |L| ln 2 gives the bit convention in the paper. The budget inequality allows equality and q = 1. No advice string or efficient procedure for finding a witness is assumed.

The deterministic graph of entry 239 uses two control bits and two field registers. Its order decreases strictly even on silent transitions. Entries 228–234 check the transition semantics and the exact test count. Entries 235–238 encode the input by a fast word and a tag, with a separate treatment when all row coefficients vanish. The count is cross-multiplied, and nonemptiness of the denominator is proved.

Entries 240–242 in [ComplementaryLabels](lean/ComplementaryLabels.lean) count the change sets avoiding all red slots for c copies of every h-subset. Filtering further by return to the endpoint class cannot increase this count. The counting statement is independent of any error guarantee. The paper describes the endpoint graphs separately. Proposed stronger propagation estimates and proposed simulations by selectors in Section 10 remain questions.

## Components of the arguments

| Paper | Entries to inspect | Boundaries |
| --- | --- | --- |
| Lemma 1 | `binary_rank`, `factor` | Arbitrary nonzero row multipliers before taking the trace. The ranks are over the binary field. |
| Lemma 2 | `four_corners`, `binary_rank`, `one_record` and its callees | In the free-column step one needs both the mixed difference and the count of nonzero rows. The analytic four-input inequality alone does not supply this conclusion. |
| Lemma 3 | `exact_degree`, `quartic_degree`, `fiber_density` | The ambient length includes padding. Both signs are addressed. |
| Lemma 4 | `lemma4`, `clock_lemma4`, `clockSeparation`, `sampling`, `many_changes` | The total budget is on the initial certificates. The continuous proof and discrete proof each reach the finite conclusion. `uniform_formula` identifies sampling without replacement. |
| Lemma 5 | `certificate_cost`, `uniform_cost` | Restrict to positive mass and remove fixed coordinates before invoking the positive-marginal form. This does not assume all marginals in the input law are positive. |
| Lemma 6 | `finite_graph_protected`, `finite_cube_protected`, `finite_protected_bound`, `invertPropagation` | The fixed-exponent implication is verified. The selectable scale is treated separately in entries 271–281. Parameters are chosen from t and η when applying the finite statement. R and the multiplier refer to the original program. |
| Lemma 7 | `Ladder.excess`, `one_report`, `Protection.limit` | Both reports at level zero are counted. The deterministic cases use the zero cost of a frozen bit. |
| Lemma 8 | `Protection.step`, `support`, `Window.tail_bound`, `Window.doubling` | One report law throughout a doubling, with the density reoptimized at each grid point. |
| Lemma 9 | `Schedule.progress`, `Schedule.space`, `meanStart`, `propagateMean`, `propagate` | The clock starts at 1/(16H). The two geometric tolerances keep both deficit and width quadratic in Hs*. |
| Lemma 10 | `Disclosure.logDistance`, `Model.logExtraction`, `terminal`, `extract` | The generating-function comparison gives an exponential price per changed bit. The formal matching argument permits a window containing the exact split and uses j ≤ 4s. |
| Lemma 11 | `fixed_interval`, `fixed_error`, `fixed_grid`, `fixed_slots` | The fixed-layer estimates have their own parameters. They are distinct from the adaptive grid of §8.3. |
| Proposition 1 | `one_record`, `Events.both` | Two optional local tests see their own full trajectories. A shared input-dependent choice of these tests is outside the statement. |
| Proposition 2 | `unsampled_bias`, `unsampled_time`, `unsampled_limit` | The finite estimate is unconditional at an admissible scale. Its time implication requires actual advantage at least δ, including the seeded version. The definition of `Lower` already tests the readout hypothesis. |
| Proposition 3 | `normalize`, `menu_state` | Pointwise control of excluded tables and a bound on the permitted menu. |
| Proposition 4 | `sparse_bias`, `dense_bias`, `accuracy` | Sampling costs are included in the fixed-scale hypotheses. |
| Proposition 5 | [PrefixErrorRates](lean/PrefixErrorRates.lean), [ErrorThreshold](lean/ErrorThreshold.lean) | Row 110 treats the full sequence. Row 199 gives both directions of the threshold for each K ≥ 1 and each target. A positive liminf is expressed by the existence of a positive eventual lower bound. The Lean hypothesis permits 0 < ε ≤ 1 eventually. |
| Proposition 6 | [UnitVectorThreshold](lean/UnitVectorThreshold.lean) | Entries 228–239. A single deterministic DAG per target works at every radius. The older bound from nine rows is separately available in [NineRowCutoff](lean/NineRowCutoff.lean). |
| Proposition 7 | [SubcubeEntropy](lean/SubcubeEntropy.lean) and [ComplementaryLabels](lean/ComplementaryLabels.lean) | Row 204 uses an average budget, independent retention and closure under active flips. Rows 205–209 compute the realized load, both entropies, positivity and both gaps for the opposing labels. Row 210 proves the necessary local coefficient with a one-sided little-o condition. |

The product inequality in Appendix A.3 uses `holder` and per-coordinate multiplicities. The register, tape and direct-evaluation witnesses include `instruction`, `localTransition`, `exact_time`, `polynomial_time`, `direct_eq` and `quadratic`. The quadratic count charges field operations. The bit-time statement has a polynomial upper bound.

## Companion paper on bit-test coverage

T1 denotes the codebook estimate. P1–P6 refer to the six propositions. The simulation tag concerns bit paths and symbol queries. Twelve applications compile after the library. The original unweighted declarations remain available for comparison.

### The optimum at zero short errors

| Result | Starting assumptions | Conclusion | External input |
| --- | --- | --- | --- |
| [CodeVolume](lean/CodeVolume.lean), `optimalVolume` | Finite field, distinct completion indices, zero diagonal, nonzero mixed coefficients, common injective code | One finite DAG covers exactly the eligible inputs. All sound-at-T graphs are bounded by this set. Counts are sandwiched by affordable tuples with two or one coordinate removed. | None |
| [VolumeGrowth](lean/VolumeGrowth.lean), `gap`, `nearMinimum`, `linearSlack` | Nonnegative integral costs, m = n−2, n ≤ q ≤ 2^ℓ and the respective budget inequalities | Multiplicative factors 2^((3+4ℓ)ℓ) and 2^((3+8u)ℓ). The integer u can be ⌈1/ε⌉. | None |
| [CodebookCoverage](lean/CodebookCoverage.lean), `Optimum.codebook` | n ≥ 2, prime q > n, arbitrary common injection into ℓ bits and T ≥ 0 | Both graph quantifiers, both count bounds, positivity and both gap estimates in one theorem. The bound works with any chosen symbol b, so take a cheapest one. | None |

The two reserved words are paid for by adding 2ℓ to the tuple cost before comparing with T. This gives zero affordable prefixes when T < 2ℓ. Lean counts the tuples directly. The generating polynomial and the logarithmic presentation of the integer inequalities are explanatory notation.

Let n be a power of two, n < q < 2n an odd prime, ℓ = log₂ n + 1 and M = nℓ. All counts are over legal **field vectors**. The numerator counts distinct zeros with a compatible accepting walk of at most T bit tests. E counts distinct nonzeros with such a walk at that very T. Long accepting walks on nonzeros are irrelevant. The upper bounds have no size condition. An address has one owner and returns a Boolean function of that symbol. The general upper bounds allow collisions. Ordinary digits encode the least nonnegative residue.

| Claim | Core declarations | What is checked |
| --- | --- | --- |
| Proposition 1 | [WeightedCharges](lean/WeightedCharges.lean) — `Weighted.arbitraryCode`, `Weighted.ordinaryDigits`, `Weighted.digitMoment` | Same graph, same deadline and distinct legal inputs. The coefficient at q is n + binom(n,2)/Lq. At q·2ⁿ it is 7/4 + 2/(3√n). The digit volume there is q·2^(T+2n). |
| General quadratic estimate | [QuadraticErrorBounds](lean/QuadraticErrorBounds.lean) — `deletions`, `tangent`, `joint_charge`, `golden_split` | Zero diagonal and nonzero mixed coefficients give the coefficient (3+√5)/2. The more specialized bound below uses the actual dyadic Sylvester matrix. |
| Compatible pairs | [SlopeClasses](lean/SlopeClasses.lean), [SlopeDistribution](lean/SlopeDistribution.lean) — `compatibleBound`, `concentration` | Use the full sign matrix. In Lean, classification by squared slopes and a bound on neighbourhood size isolate a self-paired class with more than three quarters of the indices whenever the compatible mass exceeds 5n²/8. |
| Weighted graph charges | [FlatDirections](lean/FlatDirections.lean), [SlopeRestoration](lean/SlopeRestoration.lean), [WeightedPairs](lean/WeightedPairs.lean), [WeightedCharges](lean/WeightedCharges.lean) | The local inequality uses the tenth power of the product. Restoring two coordinates at once preserves nonzero slopes at the other members of a large class. Split the pair count into 5/8 for all zeros and 3/8 for zeros with many flat directions. n = 2 uses the ordered-pair count directly. The original sign estimate is in [SylvesterCharges](lean/SylvesterCharges.lean). |
| Meshulam refinement after Proposition 1 | [Meshulam](lean/Meshulam.lean) — `pairs_bound`, `mass_reflect`, `family`, `subcover`, `product_bound`, `meshulam`, `Sylvester.subcubeBound` | A finite deletion induction proves the set-pair inequality used in the paper’s ordering argument. The shrunken subcubes bound the cardinality of the subcover. The volume charge is B per **original** product. Both B = q and B = q·2ⁿ occur in one graph theorem. |
| Normalized bounds | `arbitrary_bound`, `normalized`, `ordinary_rate`, `edge_rate`, `Transfer.at_edge` | Three additive remainders in the base-two exponent. The edge bound uses a finite distance-to-power-of-two hypothesis. Its use at the greatest prime is a separate implication. |
| Proposition 2 | `first_windows`, `first_tight`, `error_matching` | The elementary binomial argument leaves room for a reserved prefix at the least prime. A construction uses a common injective word code. Different examples may use different codes. |
| Proposition 3(i) | `last_book`, `error_equal`, `error_closed` | Every admissible prime works for 0 < η ≤ δ < 1, including equality. The paper gives the low-bit omission argument throughout. Lean separates equality from the easier strict inequality. |
| Proposition 3(ii) | `budget_mix`, `mixed_on`, `numerator`, `finite_lower`, `Transfer.choose_scale`, `Transfer.choose_prime`, `Transfer.least_pair`, `first_rate` | At the least prime the logarithm of the zero-short-error numerator is at least δM − 2n − 3ℓ + 4 eventually. One graph suffices for each stated lower bound. In `BinaryAchieved` dropping the extra zero-error flag retains the full finite error constraint. |

| Proposition 4 | [IntervalTransfer](lean/IntervalTransfer.lean) — `greatest`, `right_rate`, `separate`, `widen`, `at_boundary` and [PrimeComparison](lean/PrimeComparison.lean) — `last_rate`, `strict_exponent` | At the greatest prime, the rate is bounded using s = 1/θ with 1/2 ≤ θ < 1. A single positive separation constant is chosen before d at both primes when θ < δ < 1 and η > 1−δ. In the part of the separation region outside the matching range below this is only an upper bound on coverage. |
| Proposition 5 | [ExactCover](lean/ExactCover.lean) — `criterion`, `attained`, `necessary`, `standard`, `cost_formula`, `top_forced`, `cheapest`, `optimal` | An injective common word code yields the exact eligible set. One finite DAG attains it. Any competing graph with E = 0 covers a subset. For ordinary digits `forced` counts precisely the legal XOR neighbours, and `ones` measures popcount. The minimum is attained at q−1. |
| Proposition 6 | `no_short`, `gap_min`, `empty_edge`, `empty_transfer`, `empty_last` | T < (n−1) popcount(q−1) precludes every short acceptance at zero short errors. The greatest-prime transfer works for 0 ≤ θ < 1 and δ < 1−θ. The published specialization is strict at 19/40. There is no claim at equality. |

### Greatest prime and dependence on labels

[BinaryExtremes](lean/BinaryExtremes.lean) adds two graph results to [QuadraticCoverage](lean/QuadraticCoverage.lean).

* `Encoded.greatestPrimeRate` fixes 1/2 ≤ θ < 1 and assumes `Transfer.LeftInterval θ`. For 0 < η ≤ δ < 1 and η ≤ (1−δ)/θ, it gives both sides of the exponent in (7), for every ε > 0 and all sufficiently large d. The theorem chooses the greatest prime below 2·2^d, proves primality and the bit length, constructs a finite DAG with coverage at least 2^(−(η+ε)M), and bounds **every** graph by 2^(−(η−ε)M). `maximumCoverage` proves attainment by finiteness of the possible numerators. `greatestPrimeLimit` proves convergence of the negative base-two logarithm of the maximum divided by M. Its arbitrary convention at nonprime indices has no effect once the interval bound applies. The explicit linear remainder before absorption is in `Transfer.right_rate`. Both endpoint equalities are included.
* `Optimum.labelDependence` gives the permutation identity for the costs and exact graph optima 0 and 17 at n = 4, q = 5, T = 3. `profile` gives costs 3,2,2,2,1. `onlyLine`, `ordinaryEmpty`, `switchedAxes` and `switchedCount` identify the eligible sets and count the axes. Both optima include attainment by a finite DAG and the upper bound for every graph. This example is below the threshold in Theorem 1.

### Twelve graph results

[Applications.lean](results/bjs/Applications.lean) imports only `QuadraticCoverage`. It is compiled in a second fresh directory after the project. Its [type manifest](results/bjs/applications.sha256) and [transcript](evidence/applications.log) are separate from the 407 core entries. In the namespace `Branching.Program.Encoded.Applications` the following checks remove intermediate hypotheses at the application boundary.

| Declaration | Output |
| --- | --- |
| `subcubes` | Both Meshulam charges for the specified Sylvester quadratic and arbitrary bit owners, stated with `win` and `err`. |
| `least_log` | From the interval input and 1/2 ≤ θ < δ < 1, obtain the least-prime specification, word length, one finite DAG, test cutoff, zero errors, positive numerator and finite logarithmic lower bound. No supplied gap estimate. |
| `common_rate` | Matching rate η for every admissible prime when 0 < η ≤ min(δ,1−δ), including the transition η = 1−δ when δ ≥ 1/2. |
| `edge_zero` | Greatest-prime moment bound with E = 0 and no artificial η parameter. |
| `optimum` | The arbitrary injective-code criterion on the paper's quadratic with explicit E = 0 on the realizing graph and every competitor. |
| `empty` | At q₊ and δ < 19/40, the same T ≤ δM gives `err = 0 → win = 0`. This does not constrain longer walks. |
| `sylvesterCoverage` | The earlier unweighted estimate takes the smaller of the dimension and Meshulam counts with both matching error terms. |
| `promiseCertificates` | A single fixed exceptional set suffices in both directions. A finite DAG realizes the eligible positives simultaneously, even with collisions. Taking the maximum over exceptional sets of size at most E gives the paper’s formulation. |
| `upperGap` | The earlier argument derives the finite ordinary-digit moment inequality at s = 1/θ from the gap, without assuming a profile or moment estimate. The short-error coefficient is 2 + 2/(3√n). |
| `sharedBudget` | Maximizes over one set of at most E negative field inputs. Returns a finite DAG and bounds every competing graph. Collisions are permitted. |
| `weightedCoverage` | Uses the smaller of the two subcube counts at each threshold and the new error coefficient at q·2ⁿ. |
| `weightedGap` | Derives the ordinary-digit estimate from the stated gap for dyadic n ≥ 2 and q > n, with the weighted coefficient. |

The [finite regression](results/bjs/finite_cases.json) checks all 3,035 field vectors for (n,q) = (2,3), (4,5), (4,7). It tests the equation for ordered pairs using independent line-root enumeration. A separate three-bit example distinguishes individual errors from a shared exception set. It checks the compatible-pair and weighted inequalities using integers, all deadlines for 336 labelled injections and 56 further codebooks (3,080 combinations), and a numerical comparison at n = 16. It also enumerates 48,452 local side-size and flatness profiles. Two explicit inputs for n = 8 and n = 16 give 20 and 128 internal restorations in a large self-paired class. These tests complement the general proofs.

### External inputs and scope across the two papers

* `Transfer.LeftInterval θ` quantifies over all sufficiently large **real** X. It asks for a natural prime p with X−X^θ ≤ p ≤ X. It is an explicit premise. [PrimeTransfer.lean](lean/PrimeTransfer.lean) defines the 21/40 specialization used for [Baker, Harman and Pintz, Theorem 1](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf#page=1). The finite inequalities, Proposition 2, Proposition 3(i), Proposition 5 and the two Boolean lower bounds require no such input.
* The statements of [Li, Theorem 1](https://arxiv.org/pdf/2308.04458v8#page=2) and [Li, Theorem 3](https://arxiv.org/pdf/2610.18923v2#page=5) are discussed as preprint inputs. The latter implies the δ = 13/25 comparison via θ = max(1/2, 13/25−c). No prime-interval proof or numerical sieve certificate is supplied.
* The symbol-query simulation uses `simulation`, `all_answers` and cutoff lemmas. The decomposition theorem of Beame, Jayram and Saks is an external citation. Its one-sided comparison uses g ≤ f. It does not supply the bit-test conclusions with short errors.
* The historical papers, the internal manuscript, the prime number theorem and the BSSV theorem used in Appendix A.4, bibliographic priority and the match between the written models and Lean definitions require independent reading. The finite Meshulam bound itself is proved in the artifact.
* [KernelReplay.lean](scripts/KernelReplay.lean) is an external object reader. It replays safe, nonpartial declarations and traverses the axiom closure of theorem roots. It uses Lean's IO and replay APIs outside the imported proof graph. It trusts Lean and the pinned upstream libraries. The [enumeration](results/bjs/finite_cases.py) is a separate regression test.

## Reading the replay

The [main report](evidence/kernel-main.log) covers the 316 modules imported by [WitnessCovers](lean/WitnessCovers.lean). Its 44 dependency checks follow the proof bodies, including the reduction to an exceptional column average, the independent kernel estimate, the entropy profile and the finite selector inequality. See the separate [companion report](evidence/kernel-bjs.log) and [combined report](evidence/kernel-all.log) for the 25 additional dependencies and the twelve graph applications. The two libraries share 13 modules. Thus the combined run reads 383 library files and one application object. The [combined index counts](evidence/summary.json) exclude those twelve applications.
