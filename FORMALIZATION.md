# Short witnesses and state prediction

The [complete index](results/main/declarations.tsv) gives the defining module and exact name for each of 476 statements in the 316-module development. Row numbers below count data rows from one. The [reading list](results/main/current.tsv) has 404 entries. The 72 [earlier results](results/main/earlier.tsv) include auxiliary two-color and column estimates reused by the present proofs. All three lists refer to the same sources and are checked in one run.

## What the supplement proves

| Article | Scope in Lean |
| --- | --- |
| Theorem 1, both targets | Full error range and common deadline at the two-color rate. The square-root rate and part (iii) have paper proofs. |
| Corollaries 1–2 | Fixed linear budgets, conversion to vertex counts, ordinary strong read-once, and the existential quota per coordinate. |
| Corollary 3 | Individual and joint exceptional fractions at the two-color cutoff, including every allowed D. |
| Theorem 2 and Corollaries 4–5 | Finite state advantage, asymptotic inversion, seeded prediction, weighted selection and the finite mutual information inequality. |
| Theorem 3 | Finite tagged midpoint bound with the original deadline and the per-slot merger test. The proof includes coloring, the list count and the signed splice for arbitrary groups. The asymptotic comparison remains on paper. |
| Theorem 4 | Exterior restriction, controlled deficit, light-tail entropy, averaging over the fibers, and the original product mask. Repair and the simultaneous return argument remain paper proofs. |
| Proposition 6 and the subsequent formula | The graph, exact query count, per-support bias and exponentially accurate conditional volume, with one graph for every admissible radius. |
| Section 10 | The sufficient condition for a common light restriction is a paper result. The addressing example following it is also a paper result. It imposes no target or error condition. |

### Deadline and variable error budget

In [WitnessCovers](lean/WitnessCovers.lean), `Branching.Program.SuperlinearTime.full_budget` quantifies one absolute real threshold before the input length, integer error exponent B, integer deadline T, finite state type, graph, target, real space allowance and set L. B is the paper's D. The assumptions are B ≤ N, at most 2^S vertices, at most 2^(N−B) distinct short negatives, nonempty L consisting of short positives, and a ratio above the threshold. With d = N − log₂ |L|, the conclusion is

$$T \ge 2^{-301} N \frac{\sqrt{\ln R_D}}{\ln\ln R_D}, \qquad R_D=D/(S+d+2).$$

The harmless B = 0 case cannot meet the large-ratio premise. The source vertex forces S ≥ 0. The type has no rank, bias, regularity, minimum sample size or column-excess premise. The threshold and the explicit constant are those obtained by rounding and inverting the two-color schedule in [SquareRootTime](lean/SquareRootTime.lean). The same theorem covers real space allowances and both targets. `protectedDeadline` provides the corresponding fixed-η estimate.

The proof first applies `deadline_alternative`. The only additional branch is a regular rectangle whose expected signed mass exceeds a cutoff. In `Columns.active`, the three rational numerators leave at least 64j usable rows among 2048j candidates. `row_average` cancels by individual flips, expands the simultaneous zero tests over row masks and uses `column_mean` to remove masks failing a sampled column. The residual Boolean factor may vary with the sample and all coordinates outside the designated bits. `ordered_sum` counts each unordered sample once. `separated` applies the simple-pole bound to the difference of two masks. The resulting input to `ColumnSampling.kernel_bound` gives `sample_bound`, hence `no_excess`. The kernel check for `full_budget` requires the actual graph reduction, sampling, character sum and mask argument. The fixed-η case does not require the small-sample branch.

### Three returns

All the following names are in [WitnessCovers](lean/WitnessCovers.lean). Names beginning with `Graph` are in `Branching.Program.Witness.Graph`. The walk, coloring and moment arguments are in `Branching.ThreeReturns`.

| Location | Declarations | Precise boundary |
| --- | --- | --- |
| §§4.1–2 | `Graph.balanced_slots`, `segment_by_capacity` | Integer capacities sum to T, and a compatible walk splits into timed segments. |
| §§4.1–2 | `Graph.endpoint_words`, `endpoint_class`, `ordered_words`, `total_words` | From one short witness on each covered input, a common endpoint class has size at least the covered count divided by the number of vertices to the power p. The first compatible words are ordered and their total length is at most T. |
| §8.3 | `Branching.Program.Protection.Schedule.prescribedTime` | For the ordered-label model at the stated real time and density, the actual average charge suffices. The code starts the doubling schedule at a backward dyadic subdivision of the endpoint. |
| §4.2 | `prescribed_size`, `color_variance`, `nearest` | The loss in the size conversion is bounded given the mass, variance and monotonicity conditions. The coloring argument gives a nearest bad ternary string and the mean distance bound. |
| §4.2 | `Walk.return_from_entropy` | Given a nonempty cell domain, tag map, active injection, t > 0 and mean natural log cell size at least $at$ with 0 < a ≤ 1 and 4t ≤ na, some point has more than (na/4)^(2t) returning words of length 2t. The hypothesis sums over injections, with each unordered mask having the same multiplicity. |
| §4.3 | `Graph.shared_walk`, `splice_deadline`, `cube` | Shared segment words give a walk by the sum of the capacities. Three Cauchy–Schwarz steps eliminate factors on pairs of independent strings. |
| §4.3 | `Graph.shared_of_labels`, `triple_count`, `signed_splice` | With r returning strings per pool on each good center, the signed count is at least the good count times r³ minus the timely error count times the number of all triples. Agreement of the visible labels implies a shared word for each slot. |
| §4.3 | `row_moment`, `kernel_words` | For distinct nonempty directions of length at most 4t, represented without repetitions and away from the rows, a word in the left kernel is counted by its trivial character. The upper bound uses the weighted rank theorem on successive subsets. |
| §4.3 | `square_root_rate` | Numerical inversion once the comparison of the two exponential bounds is supplied. |

For the walk step, `cell_eq` is the bijection between flip decisions and the points of a fixed residual cell. `all_strings` embeds the distinct-address strings among all lazy strings. `distinct_gain` absorbs the falling factorial loss. `split_walk`, `chord` and `lazy_bound` compare return counts using reversibility and Cauchy–Schwarz. No spectral assumption is made.

For the matrix step, `rowTrace` evaluates the parity on a vector in the actual column pool. `group_of_rows` calls the pivot construction on the nonzero-weight rows. `pivot_moment` uses triangular toggles. `join_groups` takes the convex combination with weight 1/128 on a group that contains at least 1/64 of the remaining rows. The resulting estimate for n rows is at most 2 exp(352t)(16nt)^(2t) words, out of n^(4t), in the range 1 ≤ t ≤ n and n ≤ q ≤ 16n. It needs no independence between the groups. The variance proxy uses $128a+256(128/127)b\le256(a+b)$ for $b\le63a$. At $\sqrt{t/n}$ the log cost is at most $(256+32+64)t$. This is an exponential-moment proof of the order obtained in the paper by the triangle inequality.

### From timed walks to the entropy comparison

The last 32 entries in the index extend the fixed-time argument. Row numbers refer to the complete main index.

| Rows | Results and hypotheses |
| --- | --- |
| 399–402 | `Protected.budget_count` through `common_budget` apply the graph theorem to a family with a common error exponent. The family need not have a common witness. The cutoff uses the two-color rate. |
| 403–413 | `slot_spec` through `endpoint_entropy` order the observed words and bound the total number of letters by the deadline. On a nonempty subclass of the common endpoint set the label ranks, literal lists, average charge and prescribed-time estimate are derived from the partition. The numerical hypotheses of the schedule still apply. |
| 414–419 | `joint_count` through `return_dichotomy` compare the three successful walks with the short errors. The alternative is a large subset on which one of the three pools has few returns for a choice of coloring. |
| 420–424 | `transcript_cost` through `Model.adaptive` bound the information paid for a choice, retained labels and additional certificates for a fixed mask. The last charge counts hits of the mask by the extra slots. |
| 425 | `subcritical_exponent` is an arithmetic implication from a bound on the scale. It does not derive the scale from a program. |
| 426–430 | `selected_subset` through `bad_disclosure` instantiate the charges for actual visible words of the partition. A scarce choice forces a strict upper bound on the adjusted entropy summed over injections into the given pool. |

**Open formal steps.** It remains to average over the random coloring and compatible pool masks, bound the mean extra literal charge and exclude the scarce alternative. A complete graph proof also needs the identification of the splice sign with the quartic third difference and the final numerical comparison. The ordered-certificate estimate (E16) in the technical appendix and Proposition 8 have paper proofs only. No declaration in this library derives the larger rates of Theorem 1 from the graph.

### Tagged midpoints, local certificates and the scope of the inequalities

Rows 431–476 belong to [WitnessCovers](lean/WitnessCovers.lean). The first 430 rows retain their type fingerprints. A location in the index names a mathematical argument, and may refer to only one of its steps.

| Data rows | Meaning |
| --- | --- |
| 431–432 | For a family of involutions and arbitrary finite tags, count ordered strings ending in a set of state–tag pairs. Squaring their number and splitting a reversible walk gives the upper bound in Theorem 3. All strings in a start-dependent set of free directions give the lower bound. |
| 433–440 | For a common endpoint partition, local reachability of the mixed assignments suffices to concatenate a walk with the original capacities. The signed comparison subtracts **distinct** timely errors. The finite alternative is stated below. |
| 441 | For a slot and fixed perturbations, a coarsening preserves local reachability exactly when it separates the conflicting pairs of old codes. |
| 442–451 | A comparison weight of mean at most one bounds the cost of predicting the actual bit from its exterior. Conditional on inclusion of a site, the other sites in its certificate are still sampled independently at the original rate. These estimates give a lower bound on the mean number of sites safe at both bit values. |
| 452–458 | The sites in an adaptive cylinder depend only on exterior data. Double counting its full volume proves the mean deficit inequality for each fixed first mask. The deletion of expensive fibers uses that same deficit. |
| 459–465 | Restriction restores the exterior bits, retains the ranks of the ordered labels and deletes the fixed literals. The initial deficit now involves the free dimension alone. Each retained fiber satisfies the light-tail estimate at the requested density. |
| 466–467 | The finite restriction theorem and its application to a common class obtained from the original timely walks. |
| 468–469 | Finite absorption of the first-window cost and positive drift in (B10) and (D19) of the technical appendix. The hypotheses of these algebraic implications still require the analytic argument. |
| 470–472 | From slot supports to a common coloring, a product bound on visible lists and the signed splice. For the canonical words only the slot capacities, total time and matching list sizes are used. |
| 473 | Nonconsecutive slots can be grouped. Each slot must satisfy its own local reachability condition. List volume and both cost sums count each group once. |
| 474 | A polynomial inequality giving the obstruction for the two widths in Section 47 of the technical appendix. |
| 475–476 | Aggregate over the random fibers, remove the extra observations, and identify the resulting product mask on the original set. The graph statement supplies the partition. |

**Theorem 3.** The declaration `Branching.Program.Witness.Graph.endpoint_multiplicity` begins with a nonempty set of positive inputs, each with a timely walk. With any positive number of slots it selects a common class of size at least the given size divided by the number of vertices raised to the slot count. The class is fixed before choosing any disjoint pools, coloring, walk length or return threshold. The conclusion applies to its actual words and to any codes satisfying the per-slot reachability test. Codes use the word type as an alphabet. A group code can be repeated at its constituent slots with a common color.

For a fixed coloring, either the signed count reaches the stated lower bound or a single pool satisfies the following test. If at least 13/16 of the centers have at least $m$ directions whose length-$t$ strings all land in a set $B$ of tagged midpoints, then $|\Omega|m^{2t}\le16|B|r$ for return threshold $r$. The tag used in Lean is the set of centers sharing the visible tuple. Copies of a tuple have exactly the same tag. This is the finite content of the proof by reversal. Rows 470–473 carry the argument from matching lists to the signed count. `colored_splice` counts the list tuples at each midpoint after suppressing hidden slots. An empty list contributes a factor of one to the upper bound. To find a common coloring, discard sites touching more than $h$ slots and weight the remaining monochromatic events by $3^{d_v}$. Distinct sites with disjoint incident slots have covariance zero. Charging the other pairs to shared slots bounds the variance by $3^{2h}\sum_j|C_j|^2$. The resulting constants differ from the direct bounded differences proof in the article.

`endpoint_lists` starts with timely walks and allows arbitrary supports and any per-slot labels that preserve the mixed-point test for each coloring. `word_splice` specializes to the original selected words and supplies the moment bounds. For pool size $n>0$, maximum slot capacity $M=\lceil T/p\rceil$, total list volume $V=2^{N+A_0}$, degree cutoff $h>0$, number $m$ of free directions, midpoint time $t$ and integral return threshold $r$, its three numerical tests are

$$4\cdot 3^h m \le n,\quad 64(nT+h\,9^h MT)\le hn^2,\quad 16Vr<|\Omega|m^{2t}.$$

The conclusion is a signed sum at least $|\Omega|r^3/4-E n^{6t}$, where $E$ counts distinct timely errors. The costs above are computed from the chosen slot class, under the same graph hypotheses as in the paper. There is no input specifying a favorable coloring or fixing the slots of the timely walks. A single partition works for all pool embeddings of the given index type. For arbitrary nonempty groups, `endpoint_groups` pulls a code and a color back to each constituent slot. The group map is onto, so equality on the visible slots is equivalent to equality on the visible groups. The support costs and tuple counts therefore use one entry per group. Its local hypothesis tests the mixed assignment separately at each slot, for the selected perturbations and all group colorings. Both the grouped and ungrouped statements use an integer threshold $r$ on the number of successful strings. The asymptotic elimination of these parameters and the quartic upper bound for the signed average remain paper arguments.

**Two widths in the appendix.** `Branching.OrderedCosts.width` uses $r,b,J,L>0$, $M\ge0$, $J\le Cr^2$, $rbL,r uL\le 1$ and $J\le uM$. It proves $k^6 L^4\le C^2\max\{k^2/(bJ),M\}^4$. Here $u$ is the appendix parameter $\lambda$. The result explains one limitation of the current proof. It leaves open the entropy cost for other choices of experiment.

**Theorem 4.** `Branching.Program.Witness.Graph.endpoint_slices` uses the same quantifier order. It counts the number of slot certificates containing a site after repetitions within each slot have been removed. On a pool with at least 31/32 of pairs admitting short certificates, take **any** nonempty subclass of relative size at least 1/8. A first mask is one color class of a uniformly random coloring, with at least $64b_0$ colors. The mean retained size is at least $55/256$ times the mean mask size minus $(4+h)$ times the subclass deficit in nats, where $h=8/(e^a\ln2)$. At every retained fiber the reindexed model has normalized entropy at least $\exp(-4y(1+8192d))$ at clock time $s$ and log density $a+32y/d^4$. The parameter $d$ here is the small window parameter in the entropy proof. The input deficit is a separate parameter. The proof checks $d_v\le y/s$, which follows from $d_v\le l$ in the application. The equality case at the fiber deficit cutoff is discarded. The individual certificates may read the tested site.

The graph theorem `endpoint_mask` continues to the original product experiment. Write $A$ for the subclass, $q=1/|C|$ for a uniform color class, $\theta=\exp(a+32y/d^4)$, $\beta=\exp(-4y(1+8192d))$, and $\Delta_A^{\rm nat}=\ln(2^N/|A|)$. The expected log cell size in bits on $A$, hiding coordinates of the pool with probability $q\theta$ and independently disclosing the original labels at time $s$, is at least

$$
\theta\beta\left(\frac{55}{256}|V|q-(4+h)\Delta_A^{\rm nat}\right).
$$

Here $V$ is the pool of coordinates. The proof lifts each cell by restoring all fixed bits. Averaging over the adaptive fibers removes those extra observations. Sampling with a uniform color and then thinning gives the product law even for a test that depends on the order of the surviving coordinates. The pointwise transfer uses that the entropy test itself is invariant under a permutation of coordinates. No disclosure of the first mask or of a chosen fiber appears in the conclusion.

The article uses binomial truncation, repairs a random disclosure and applies three-way cancellation. This assembly, the general grouped lightness result, the parity example and the final asymptotic lower bounds still rely on paper proofs. The two new results are necessary conditions on fast graphs. The general pure exponent $2/3$ remains open.

### Exact early fraction

`Branching.Program.SparseRows.fast_inputs` uses N ≥ 2^1400 to make the support and normalization estimates simultaneous. This lower cutoff belongs to the error estimate. The smaller finite evaluator theorem remains in [UnitVectorThreshold](lean/UnitVectorThreshold.lean). The canonical lists `rows`, `left` and `right` correspond to U, Y and Z. The single acyclic deterministic graph has at most 4096 N⁴ vertices. Its short-acceptance predicate is exactly the target condition together with the weight-dependent deadline. The graph is chosen before r, including r = 0.

For n = ⌊N/5⌋, q = 2^degree(N), and (4096r)² ≤ q, the formal absolute error after multiplying the early fraction by 2^n is at most 2^(−⌊N/2^601⌋). The main term is the sum over 0 ≤ j ≤ r of binom(n,j)(1 + (−1)^b q^(−j)). A prescribed support has sign mean q^(−j) before the target sign is included. The ordering of field points matters. This calculation is for the canonical binary enumeration.

`PoleEstimate.trace_bound` proves the complete twisted character estimate for arbitrary distinct candidate poles and a nonzero residue vector, allowing some zero coefficients. `interpolate` subtracts two coefficient arrays with matching low coefficients. At one genuine pole, `rect_order` and `rect_nonzero` separate the two multiplicities modulo q. `jet` and `auxiliary` count the roots away from the denominator zeros. `trace_count` permits all the candidate poles in the unfavorable direction and counts each trace value directly. The code uses a linear twist. A constant term in the paper merely exchanges trace values.

`complete_sum` instantiates this estimate, closing the intermediate hypothesis of `sparse_distribution`. An aligned block in each coordinate pool yields separation by additive characters. The per-support identity, sum and normalization use `slice_bias`, `volume_sum` and `volume_error`. The public theorem has no character estimate as an input.

## Main paper and scope of the comparison

Theorem 1 is the same-deadline statement. Part (i) fixes η > 0 before choosing the threshold. Part (ii) chooses one absolute threshold before the graph, the target, the integer error exponent and the cutoff. Part (iii) fixes a positive exponent loss in the logarithmic factor. The bound uses only negatives accepted by T. Theorem 2 gives a finite prediction bound for total states. The prediction problem has its own proof, separate from the entropy argument for witnesses.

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
| Two-color consequence of Theorem 1(i) | [SquareRootTime](lean/SquareRootTime.lean) — `WitnessTimeBounds.protectedDeadline`, `filter_iff`, `filter_short` | Fix η > 0 and then a threshold R₀. For any graph, target, deadline and nonempty subset of positives with one timely witness each, the same cutoff defines the negative count. With R = N/(S+d+2) ≥ R₀, the bound is 2^(−301) N √(ln R)/ln ln R. Nonnegative S follows from the source vertex. |
| Corollary 1 | [WitnessLowerBound](lean/WitnessLowerBound.lean) — `linearDeadline` | For fixed K and η > 0 one coefficient and starting length work for every integer T ≤ KN. The hypothesis charges only negatives with a witness by T. Cycle deletion and the exact counter filter permit the use of `short_witnesses`, which counts all accepted negatives of the filtered graph. |
| Corollary 2 | `weak_once`, `consistent_length`, `readKVertices`, `ordinaryReadOnce` | Distinguish universal bounds on consistent paths from a separate witness for each positive, with a simultaneous bound on every variable. The historical ordinary-model conversion accounts for a possible new vertex. The adversarial strategy game is outside this result. |
| Corollary 3 at the two-color rate | [ProtectedCoverage](lean/ProtectedCoverage.lean) — `WitnessTimeBounds.protectedTail`, `Protected.power_count`, `Protected.power_fraction`, `Protected.everyPath` | Every function a tending to infinity gives the two strict inequalities at T < 2^(−301) N √a(N)/ln a(N), with U = exp(a(N)). The joint and conditional exponents have offsets 2 and 6. For polynomial size fix 0 < α < 1 and use γ = (1+α)/2. The fraction uses the exact cutoff with a(N) = (1−γ) ln N. |
| Theorem 2 | `finite_bias`, `predictionTime`, `jointCounts` | The sum of the absolute differences of joint counts is divided by 2^N. Verify both the factor 10 and the strict inequality. The program has at most 2^S total states. |
| Corollary 4 | `real_observer`, `randomized_prediction`, `seeded_time`, `prediction_limit` | An independent seed can select a separate deterministic program. The observer may know the seed. Its real score lies in [−1,1]. The time and state caps hold seed by seed. |
| Corollary 5 | [DeterministicCover](lean/DeterministicCover.lean) | Entry 223 counts each selector’s own negative inputs. Entries 201–203 bound the result by the graph error term. The limiting assertion follows with the same clocks. Entries 224–227 handle the joint law and mutual information. |

The two kernel checks for prediction follow the actual proof bodies. The finite theorem `MainTheorems.finite_bias` must reach `Quartic.SparseTable.sparse`, `table_count`, `cost_record`, `Dyadic.tail` and `Branching.Weighted.weighted_rank`. The limit theorem `prediction_limit` must reach `MainTheorems.finite_bias` and `seeded_time`. The zero-table argument for fixed advantage is indexed separately under Proposition 2. In an externally clocked width-W model, disjoint layers use at most (T+1)W states.


## Disclosure and the two-color comparison

1. [WeightedDisclosure](lean/WeightedDisclosure.lean) applies the ordered certificate inequality on a cell with any positive weights. Frozen bits are omitted before charging. [LiteralSurplus](lean/LiteralSurplus.lean) and [WeightedLiterals](lean/WeightedLiterals.lean) separate the light contribution from the heavy unhit mass. The tangent for a heavy sign costs an exponential term and a multiple of its unhit mass. [MaskCharges](lean/MaskCharges.lean) separately checks the fixed-mask averages for arbitrary common marginals, including empty masks.
2. [LikelihoodLevels](lean/LikelihoodLevels.lean) proves the adjacent-level sum for each sign. [ProtectionReports](lean/ProtectionReports.lean) moves the selected bit's report past the other reports. [ReportExcess](lean/ReportExcess.lean) charges the excess after this averaging and restores the original mass before applying `Model.missed`. This preserves the original clock law even for heavily biased posteriors.
3. [ReportedEntropy](lean/ReportedEntropy.lean) computes the derivative under independent retention. [ProtectionComparison](lean/ProtectionComparison.lean) proves both inequalities in the comparison with the unreported experiment. It uses the report (false, 0) for the lower comparison and an entropy tangent for the upper one. A right derivative suffices at the left endpoint of the maximizing interval.
4. [EntropyWindow](lean/EntropyWindow.lean) bounds the normalization and the terminal likelihood. [ProtectedWindow](lean/ProtectedWindow.lean) keeps one batch through a doubling. [DoublingSchedule](lean/DoublingSchedule.lean) budgets the successive tolerances from both endpoints. [EntropyPropagation](lean/EntropyPropagation.lean) proves `Schedule.propagateMean` for a uniform source on a nonempty cell with average active load at most K times its number of active coordinates. The derived `Schedule.propagate` uses `Model.Budget K`, the per-input total charge bound including exterior bits. Its explicit scale conditions are discharged inside `PropagationScales.terminal` for the original graph.
5. [PropagationScale](lean/PropagationScale.lean) chooses the least adequate spacing and proves a linear exponent for its cost. [ProtectedExtraction](lean/ProtectedExtraction.lean) fixes one set of blue labels before selecting the distance. The internal finite bound counts all accepted negatives. [ShortFilter](lean/ShortFilter.lean) makes these exactly the negatives that have an original walk by the same deadline.
6. [SquareRootTime](lean/SquareRootTime.lean) handles the error exponent, real space allowance, rounding and inversion. It fixes η before the threshold, without assuming exactness, a per-address quota or a lower bound on the fraction of positives covered. [ProtectedCoverage](lean/ProtectedCoverage.lean) derives both early fractions and takes T = ⌈Bₐ⌉ − 1 for the strict every-path interpretation. The exceptional set can vary with the graph.

The time in `Schedule.prescribedTime` is the real disclosure time. The time in `full_budget` counts tests. The two-color extraction and early fractions above use the smaller cutoff.

[LayerOverhead](lean/LayerOverhead.lean) proves the finite logarithmic loss used in the comparison of width with total states. Disjoint-layer simulation and the elementary little-o interpretation are explained in the article. The result for Kernel R still takes its external bound as an input.

### Fractional covers and the local entropy coefficient

In entries 200–203 and 211, k bounds the graph witness while t is the selector horizon. The selectors may overlap or miss some members of the designated set. Their average selection weight there must be at least one. The graph is unconstrained in size. The finite selector family is represented on a common finite state type, which can be achieved by padding with unreachable states. Only the selector clock has a logarithmic lower bound here. The application to graphs with small selector families is conditional on producing such a family.

The activity set in entry 204 can have dependent exterior coordinates. For a bit in this set, the proof pairs a word with its flip, charges the union of the two sets of marks and uses the tangent to the exponential before averaging. The example in entries 205–210 has a single active fair bit and 2r independent label clocks. In entry 210, negligible means a(h)/h tends to zero as h decreases to zero. This is a limitation of the local inequality. No closure under flips enters Lemma 8 or Theorem 1.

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
| Lemma 4 | See the three-return table | Components only. The older two-color masks are indexed under earlier results. |
| Lemma 5 | `certificate_cost`, `uniform_cost` | Restrict to positive mass and remove fixed coordinates before invoking the positive-marginal form. This does not assume all marginals in the input law are positive. |
| Lemma 6 | `Ladder.excess`, `one_report`, `Protection.limit` | Both reports at level zero are counted. The deterministic cases use the zero cost of a frozen bit. |
| Lemma 7 | `Protection.step`, `support`, `Window.tail_bound`, `Window.doubling` | One report law throughout a doubling, with the density reoptimized at each grid point. |
| Lemma 8 | `Schedule.prescribedTime`, `density_mono`, `iterate`, `meanStart` | Real clock endpoint, average load, and the prescribed final density. |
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

[Applications.lean](results/bjs/Applications.lean) imports only `QuadraticCoverage`. It is compiled in a second fresh directory after the project. Its [type manifest](results/bjs/applications.sha256) and [transcript](evidence/applications.log) are separate from the 556 core entries. In the namespace `Branching.Program.Encoded.Applications` the following checks remove intermediate hypotheses at the application boundary.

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

The [main report](evidence/kernel-main.log) covers the 316 modules imported by [WitnessCovers](lean/WitnessCovers.lean). Its 81 dependency checks follow the proof bodies, including elimination of the exceptional column average, the full deterministic volume formula, the lazy return and trace-matrix estimates, the finite selector inequality, and the signed bound for original and grouped lists, and the lift from light restrictions to the original mask. See the separate [companion report](evidence/kernel-bjs.log) and [combined report](evidence/kernel-all.log) for the 25 additional dependencies and the twelve graph applications. The two libraries share 13 modules. Thus the combined run reads 383 library files and one application object. The [combined index counts](evidence/summary.json) exclude those twelve applications.
