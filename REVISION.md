# Time, short errors and the two exception probabilities

This revision follows [626f8df](https://github.com/Inaccessible-Aleph/short-witnesses-lean/commit/626f8df95884c4bfe2be8499b49e582f51f30aef). The earlier TeX and PDF have SHA-256 prefixes `4e1c7abf39b1da8b` and `794669133a301a6c`. All 274 earlier Lean proof and check files retain their original bytes. The author and affiliation macros remain blank. The internal matrix manuscript is excluded. [PROVENANCE.md](PROVENANCE.md) records its fingerprints and the limits of the attribution.

## Results

| Location | Revision |
| --- | --- |
| Abstract and §§1–2 | The proof guide leads to the uniform finite bound. The table in §2.3 follows the initial deficit, the endpoint and parity cost, the surviving entropy, the selected distance and the mass remaining after two free-block choices. |
| Corollary 2 | For R = N/(S+d+2) sufficiently large in terms of η alone, the time bound is now N(ln ln R)^(1/160)/2^21. The same cutoff T governs the witness on each chosen positive and the budget of at most 2^((1−η)N) negative inputs with a short witness. The sharper inversion uses the same finite clock bound. |
| Corollary 3 | At any divergent rate a, put B = Na(N)/2^22 and U = exp(exp((a(N)/2)^160)). For integer T < B with the given error budget, the joint probability of a positive input and early acceptance is strictly below 2^(S+2−N/U). Conditional on the target fiber the bound is 2^(S+6−N/U). At a(N) = (ln ln N)^(1/160), U simplifies to exp((ln N)^(2^−160)). This gives the strict 2^(−N^α) bound for each fixed 0 < α < 1 at polynomial size. |
| §§8.2–8.3 and 9.3 | Lemma 6 now follows the entropy argument. Lemmas 7 and 8 isolate the recurrence on a growing grid and the choice of one distance. The older interval estimate stays in §9.3 as Lemma 9, with the distinction between the paper's alternative fixed-size proof and the discrete formal proof stated at the start of §9. |
| §10, Propositions 5–6 | The prefix example concerns a larger error budget. The new unit-vector construction is exact. A single row works for either sign. An acyclic graph with at most 8192N⁶ vertices accepts at least a 2^(−⌊N/5⌋−3) fraction of the target fiber in N tests. It rules out a general exception bound 2^(−cN) for c > 1/5. Smaller positive constants remain open. |

## Comparisons

* Section 1.3 and Appendix A.4 use [BJS Corollary 3](https://homes.cs.washington.edu/~beame/papers/branch.pdf#page=9) and [Lemma 5](https://homes.cs.washington.edu/~beame/papers/branch.pdf#page=11) to bound partial coverage in the absence of short false positives. The deduction applies to the truncated predicate. The denominator counts positives of the original target. The symbol length, binary encoding length and cost of the dummy initial query are explicit.
* Section 8.2 credits the [general area theorem](https://arxiv.org/pdf/cs/0511039#page=3) for the erasure-channel EXIT identity at a fixed time with side information. The argument here normalizes the entropy and controls all times using one retention parameter.
* Sections 1.3 and 3 compare [Zhou and Li, §4.2](https://arxiv.org/pdf/2612.18599v2#page=6) with the weighted rank condition inherited from the internal draft. The rank required on every pair of disjoint index sets is stronger than a full-matrix rank guarantee in the relevant respect. The internal date establishes no public priority.

## Verification

The [new stage](joint/manifest.json) includes the review calculations on the exponent, the general rate and live successors. It also checks the closed-form window, power tails, actual graphs for the unit-vector example and the asymptotic obstruction. The [coverage map](FORMALIZATION.md#short-witness-consequences) gives the endpoint statements and proof paths. The statements `rate_bound` and `finite_unit` include the probability ratios as displayed in Corollary 3 and Proposition 6. The [joint transcript](joint/JointChecks.log) includes 58 axiom reports. The nine new Lean sources are included in the same fresh project build as the other 274.

The [parent](lean/verify.py) checks the sets of objects and collects per-transcript counts only after each child succeeds. The [ledger](validation/verified.json) includes the generated application at the discrete type. The second compilation of TimeDistribution contributes no additional transcript. The [clock driver](stronger/verify.py) reports only its local results. See the [regression test](checks/stage_regression.py), [test output](validation/regression.log), [full run](validation/full.log) and [separate kernel replay](validation/kernel.log). The finite [mask checks](checks/mask_audit.py) are another diagnostic, independent of the proof counts.
