# Scope of the machine checks

This edition has two papers and one unchanged proof development. The main paper retains Theorems 1–2, Corollaries 1–4, Lemmas 1–9 and Propositions 1–6. The companion numbers the former Appendix A.4 Propositions 7–12 as 1–6. Its displays (1)–(2) were (26)–(27).

[The crosswalk](editorial/statement-map.tsv) gives the current location, original tag, module and fully qualified name of each entry in [results.tsv](lean/results.tsv). The first paper accounts for 131 entries and the companion for 82. This partitions the index by topic. Both use [Paper.lean](lean/Paper.lean) and the same 330-module dependency graph. The six additional applications at the end of this document belong to the companion. The map includes chains of consequences, sometimes through stronger intermediate results or equivalent normalizations.

| Location in the main paper | Original location | Subject |
| --- | --- | --- |
| §6.3 | §1.2 | Seed averaging and proof of Corollary 4 |
| §8.3 | §1.1 | Time inversion and proof of Corollary 3 |
| §9.3 | §9.3 | Fixed-layer interval and cutoff count |
| §9.4 | §§9.4, 9.6–7 | Prediction, early stopping, reproduction, clock proof and local tests |
| Appendix C.1 | §9.5 | Discrete proof of Lemma 4 |
| Appendix C.2 | §9.8 | Turing machine simulation and field-operation count |

The following table gives implementation details for mathematical descriptions in the text. Supporting definitions and lemmas can occur outside the selected endpoint index.

| Argument | Module | Declaration |
| --- | --- | --- |
| Ordinary strong conversion in §9.2 | [RefereeOrdinary](lean/RefereeOrdinary.lean) | `Branching.Program.RefereeJR.ordinaryStrong` |
| Per-coordinate bound and vertex count in §9.2 | [RefereeClaims](lean/RefereeClaims.lean) | `Branching.Program.Paper.Referee.readKVertices` |
| Finite count in Appendix B | [TimeAudit](lean/TimeAudit.lean) | `TimeAudit.finite_count` |

The matching window in §8.3 uses [`Branching.Program.Strong.select_size`](lean/ClockCounts.lean#L11) as applied in [FineClock](lean/FineClock.lean#L396). Appendix C.1 uses the rational approximation developed in [RationalLog](lean/RationalLog.lean). For its layer scale [`height p`](lean/SemanticScale.lean#L34) is 2^(2p+16) and the [upper endpoint](lean/SemanticScale.lean#L78) is 2^(height p) times the lower endpoint. Substituting q for the number of groups gives A_q = 2^(2q+16) and M = 2^(A_q), in agreement with §9.2. This check reads the existing sources.

## Main paper and scope of the comparison

Theorem 1, Corollaries 1–4 and Theorem 2 retain their earlier hypotheses, constants and quantifier order. In Theorem 1 the error assumption counts all accepted negatives. Corollaries 2 and 3 count negatives with an accepting path by the specified deadline. Theorem 2 and Corollary 4 concern prediction under the uniform law. The earlier Lean sources, manifests of Lean types, scripts and transcripts are preserved byte for byte. Lean was not rerun for this revision.

The comparison in Sections 1.1 and 1.3 uses a separate function from [Xiao and Huang](https://arxiv.org/abs/2612.38952v1). The implication for Jukna’s length-N problem, the deduction for some (1+c)N, and the odd-parity branch with its exact completion are arguments on paper. The count of zero inputs and the zero-query advantage use their equation (4). No Lean declaration in this distribution asserts these claims about their function. Their work supplies no hypothesis to either main proof here. See [the contribution record](PROVENANCE.md) for sources and a comparison of the two models.

## Two models

An accepting witness is a walk whose tested literals fit the input. Silent choices are free. The vertex budget counts all vertices. The walk formulation allows cycles. Deleting loops preserves compatibility and cannot increase the query count. A layering argument must include the clock in the state when layer-specific transition functions are used.

| Paper | Lean entries | Interpretation checked |
| --- | --- | --- |
| Theorem 1 | `short_witnesses`, `rareFalsePositives`, `exponential_error`, `oneWitness` | Each positive in an arbitrary nonempty selected set has some short walk. The error condition concerns all accepted negatives. The constants and eventual cutoffs can be fixed before the graph. |
| Corollary 1 | `weak_once`, `consistent_length`, `readKVertices`, `ordinaryStrong` | Distinguish universal bounds on consistent paths from a separate witness for each positive, with a simultaneous bound on every variable. The historical ordinary-model conversion accounts for a possible new vertex. The adversarial strategy game is outside this result. |
| Corollary 2 | `filter_iff`, `filter_short`, `paper_time`, `time_bound` | Truncate before pricing errors. Both sets of short witnesses use one cutoff. For R = N/(S+d+2) the constant in front of N √(ln ln R)/ln ln ln R is 2^(-45). |
| Corollary 3 | `paper_pair`, `joint_bound`, `joint_exact`, `power_countFine`, `power_fractionFine`, `power_everyFine` | Cube mass and mass conditional on the correct fiber have different constants. Fix 0 < α < 1 first. For the all-walk statement use exact recognition and the strict integer cutoff. |
| Theorem 2 | `finite_bias`, `predictionTime`, `jointCounts` | The total absolute difference uses unconditioned joint masses. Verify both the factor 10 and the strict inequality. The program has at most 2^S total states. |
| Corollary 4 | `real_observer`, `randomized_prediction`, `seeded_time`, `prediction_limit` | An independent seed can select a separate deterministic program. The reader may know that seed. The time and state caps hold seed by seed. |

## Components of the arguments

| Paper | Entries to inspect | Boundaries |
| --- | --- | --- |
| Lemma 1 | `binary_rank`, `factor` | Arbitrary nonzero row multipliers before taking the trace. The ranks are over the binary field. |
| Lemma 2 | `four_corners`, `binary_rank`, `one_record` and its callees | In the free-column step one needs both the mixed difference and the count of nonzero rows. The analytic four-input inequality alone does not supply this conclusion. |
| Lemma 3 | `exact_degree`, `quartic_degree`, `fiber_density` | The ambient length includes padding. Both signs are addressed. |
| Lemma 4 | `lemma4`, `clock_lemma4`, `clockAtPublishedType`, `sampling`, `many_changes` | The total budget is on the initial certificates. The continuous proof and discrete proof each reach the finite conclusion. `uniform_formula` identifies sampling without replacement. |
| Lemma 5 | `certificate_cost`, `uniform_cost` | The information estimate uses positive marginals on its active coordinates. The paper describes removing deterministic coordinates. |
| Lemma 6 | `paper_finite`, `advanceFine`, `rate_bound` | The internal enlargement H = h + 2^360 occurs after the published hypotheses. The logarithmic time inversion is also checked. |
| Lemma 7 | `eq22`, `paper_grid`, `correlated`, `mesh` | Equal marginals price the expected budget. The starting bound and small gaps across the grid are separate assumptions of the intermediate result. Independent masks supply a choice in the application. |
| Lemma 8 | `obtain_fine`, `selectFine`, `select_size` in the supporting proof | This is an application-level correspondence. The formal proof can use a distance window including the required layer. A window statement alone does not force every selected bit to change. |
| Lemma 9 | `fixed_interval`, `fixed_error`, `fixed_grid`, `old_slots` | The fixed-layer estimates have their own parameters. They are distinct from the adaptive grid of §8.3. |
| Proposition 1 | `one_record`, `Events.both` | Two optional local tests see their own full trajectories. A shared input-dependent choice of these tests is outside the statement. |
| Proposition 2 | `unsampled_bias`, `unsampled_time`, `unsampled_limit` | The unsampled proof and its precision restriction remain separate. |
| Proposition 3 | `normalize`, `menu_state` | Pointwise control of excluded tables and a bound on the permitted menu. |
| Proposition 4 | `sparse_bias`, `dense_bias`, `accuracy` | Sampling costs are included in the fixed-scale hypotheses. |
| Proposition 5 | `subexponential_explicit` | The prefix program permits false positives. The explicit estimates supply the little-o statement. |
| Proposition 6 | `finite_zero`, `LinearSlice.one`, `paper_obstruction`, `paper_simple` | An exact zero slice, the unit-row program and the nine-row variant. The conclusion excludes a uniform exponent c ≥ 1/5. |

The product inequality in Appendix A.2 uses `holder` and per-coordinate multiplicities. The register, tape and direct-evaluation witnesses include `instruction`, `localTransition`, `exact_time`, `polynomial_time`, `direct_eq` and `quadratic`. The quadratic count charges field operations. The bit-time statement has a polynomial upper bound.

## Companion paper on bit-test coverage

The numbers below are local to the companion. Original index tags P7–P12 stand for Propositions 1–6, in order. The six applications concern Propositions 1 and 3–6. The old simulation tag covers the conversion from bits to symbol queries.


Let n be a power of two, n < q < 2n an odd prime, ℓ = log₂ n + 1 and M = nℓ. All counts are over legal **field vectors**. The numerator counts distinct zeros with a compatible accepting walk of at most T bit tests. E counts distinct nonzeros with such a walk at that very T. Long accepting walks on nonzeros are irrelevant. The upper bounds have no size condition. An address has one owner and returns a Boolean function of that symbol. The general upper bounds allow collisions. Ordinary digits encode the least nonnegative residue.

| Claim | Core declarations | What is checked |
| --- | --- | --- |
| Proposition 1, (1)–(2) | `local_sharp`, `standard_sharp`, `golden_all_codes`, `golden_digits`, `pair_weight`, `harmonic_count` | Each minimum bounds one numerator on the same graph. The first branch uses q and the coefficient n + binom(n,2)/Lq. The second uses q·2ⁿ and κ = (3+√5)/2. The second-branch digit volume is q·2^(T+2n). |
| Joint error charge | [Strengthening](lean/Strengthening.lean) — `deletions`, `tangent`, `joint_charge`, `golden_split`, `golden_moment` | A chosen path supplies a large product. A deletion bound for every coordinate gives a pointwise tangent inequality. Single changes and ordered double changes are decoded from the same error vector. The proof includes E = 0. No disjointness of products is assumed. |
| Meshulam refinement after Proposition 1 | [Meshulam](lean/Meshulam.lean) — `pairs_bound`, `mass_reflect`, `family`, `subcover`, `product_bound`, `meshulam` | A finite deletion induction proves the set-pair inequality used in the paper’s ordering argument. The shrunken subcubes bound the cardinality of the subcover. The volume charge is B per **original** product. Both B = q and B = q·2ⁿ occur in one graph theorem. |
| Normalized bounds | `arbitrary_bound`, `normalized`, `ordinary_rate`, `edge_rate`, `Transfer.at_edge` | Three additive remainders in the base-two exponent. The edge bound uses a finite distance-to-power-of-two hypothesis. Its use at the greatest prime is a separate implication. |
| Proposition 2 | `first_windows`, `first_tight`, `error_matching` | The elementary binomial argument leaves room for a reserved prefix at the least prime. A construction uses a common injective word code. Different examples may use different codes. |
| Proposition 3(i) | `last_book`, `error_equal`, `error_closed` | Every admissible prime works for 0 < η ≤ δ < 1, including equality. The paper gives the low-bit omission argument throughout. Lean separates equality from the easier strict inequality. |
| Proposition 3(ii) | `budget_mix`, `mixed_on`, `numerator`, `finite_lower`, `Transfer.choose_scale`, `Transfer.choose_prime`, `Transfer.least_pair`, `first_rate` | At the least prime the logarithm of the zero-short-error numerator is at least δM − 2n − 3ℓ + 4 eventually. One graph suffices for each stated lower bound. In `BinaryAchieved` dropping the extra zero-error flag retains the full finite error constraint. |
| Proposition 4 | [IntervalTransfer](lean/IntervalTransfer.lean) — `greatest`, `right_rate`, `separate`, `widen`, `at_boundary` and [PrimeComparison](lean/PrimeComparison.lean) — `last_rate`, `strict_exponent` | At the greatest prime, the rate is bounded using s = 1/θ with 1/2 ≤ θ < 1. A single positive separation constant is chosen before d at both primes when θ < δ < 1 and η > 1−δ. The greatest-prime exponent in that strict regime is an upper estimate on coverage. Its optimality is open. |
| Proposition 5 | [ExactCover](lean/ExactCover.lean) — `criterion`, `attained`, `necessary`, `standard`, `cost_formula`, `top_forced`, `cheapest`, `optimal` | An injective common word code yields the exact eligible set. One finite DAG attains it. Any competing graph with E = 0 covers a subset. For ordinary digits `forced` counts precisely the legal XOR neighbours, and `ones` measures popcount. The minimum is attained at q−1. |
| Proposition 6 | `no_short`, `gap_min`, `empty_edge`, `empty_transfer`, `empty_last` | T < (n−1) popcount(q−1) precludes every short acceptance at zero short errors. The greatest-prime transfer works for 0 ≤ θ < 1 and δ < 1−θ. The published specialization is strict at 19/40. There is no claim at equality. |

### Six direct applications

[Applications.lean](validation/Applications.lean) imports only `Paper`. It is compiled in a second fresh directory after the project. Its [type manifest](validation/applications.sha256) and [transcript](validation/applications.log) are separate from the 213 core entries. In the namespace `Branching.Program.Paper.Encoded.Article` the following checks remove intermediate hypotheses at the application boundary.

| Declaration | Output |
| --- | --- |
| `subcubes` | Both Meshulam charges for the specified Sylvester quadratic and arbitrary bit owners, stated with `win` and `err`. |
| `least_log` | From the interval input and 1/2 ≤ θ < δ < 1, obtain the least-prime specification, word length, one finite DAG, test cutoff, zero errors, positive numerator and finite logarithmic lower bound. No supplied gap estimate. |
| `common_rate` | Matching rate η for every admissible prime when 0 < η ≤ min(δ,1−δ), including the transition η = 1−δ when δ ≥ 1/2. |
| `edge_zero` | Greatest-prime moment bound with E = 0 and no artificial η parameter. |
| `optimum` | The arbitrary injective-code criterion on the paper's quadratic with explicit E = 0 on the realizing graph and every competitor. |
| `empty` | At q₊ and δ < 19/40, the same T ≤ δM gives `err = 0 → win = 0`. This does not constrain longer walks. |

### External inputs and scope across the two papers

* `Transfer.LeftInterval θ` quantifies over all sufficiently large **real** X. It asks for a natural prime p with X−X^θ ≤ p ≤ X. It is an explicit premise. [PrimeTransfer.lean](lean/PrimeTransfer.lean) defines the 21/40 specialization used for [Baker, Harman and Pintz, Theorem 1](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf#page=1). The finite inequalities, Proposition 2, Proposition 3(i), Proposition 5 and the two Boolean lower bounds require no such input.
* The statements of [Li, Theorem 1](https://arxiv.org/pdf/2308.04458v8#page=2) and [Li, Theorem 3](https://arxiv.org/pdf/2610.18923v2#page=5) are discussed as preprint inputs. The latter implies the δ = 13/25 comparison via θ = max(1/2, 13/25−c). No prime-interval proof or numerical sieve certificate is supplied.
* The symbol-query simulation uses `simulation`, `all_answers` and cutoff lemmas. The decomposition theorem of Beame, Jayram and Saks is an external citation. Its one-sided comparison uses g ≤ f. It does not supply the bit-test conclusions with short errors.
* The historical papers, the internal manuscript, the prime number theorem and the BSSV theorem used in Appendix A.3, bibliographic priority and the match between the written models and Lean definitions require independent reading. The finite Meshulam bound itself is proved in the artifact.
* [KernelAudit.lean](validation/KernelAudit.lean) is an external object reader. It replays safe, nonpartial declarations and traverses the axiom closure of theorem roots. It uses Lean's IO and replay APIs outside the imported proof graph. It trusts Lean and the pinned upstream libraries. The enumeration is a separate regression test.
