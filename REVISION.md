# Time and the distribution of short accepting witnesses

This revision builds on [ee9e022](https://github.com/Inaccessible-Aleph/short-witnesses-lean/commit/ee9e022e7598cf4e01a09c11eddfca80ec86b2aa). The previous regular source and PDF have SHA-256 prefixes `a7ababcddfdbbee5` and `aad2da3d487255d5`. The quartic and both main theorems are unchanged. The earlier corollary statements and all 229 original proof modules remain available.

## Reading the changes

| Location | Revision |
| --- | --- |
| Abstract and §1.1 | The time of a positive input is its minimum number of compatible accepting tests. Corollary 2 combines the two earlier consequences. It considers an arbitrary integer T and counts only negatives that can be accepted by T. A negative with many short paths counts once. |
| Proof of Corollary 2 | Replacing paths independently in p segments can raise the total cost to p⌈T/p⌉. Filtering before replacement avoids this rounding problem. The counter stops at min(T,V−1), so doubling log space suffices. Treating both sides of the moving cutoff in §9.3 keeps the multiplier free until inversion. |
| Corollary 3 | The entire early-positive event is bounded by an absolute fraction 2^(−√N+S+4) under the all-error hypothesis. For an exact program of size at most N^C, the conditional fraction on the positive fiber is eventually below 2^(−√N/2). The strict inequality defining early witnesses leaves equality on the hard side. |
| §§1.3 and 2.3 | The historical discussion separates symbol queries from bit queries. The proof overview explains why choosing omitted lists after seeing the input could reveal bits needed for cancellation. The model conversions are grouped with the older lower bounds. |
| §9.3 | The same cutoff works for all finite accepting walks. Reachable sets stabilize after fewer than V increases on each input. No acyclicity promise is needed for the stronger Lean interface. |
| §10 | Proposition 5 now exposes the explicit rate in Lean. The discussion uses the finite construction to handle oscillating budgets and explains why a padded fallback can miss most positives at the cutoff. The two-sided question for the short predicate is retained. |

## Attribution and model assumptions

| Comparison | Scope |
| --- | --- |
| [Beame, Jayram and Saks, JCSS 2001](https://doi.org/10.1006/jcss.2001.1778) | [§2.2](https://homes.cs.washington.edu/~beame/papers/branch.pdf#page=6) measures the longest path in symbol queries. [Theorem 6 and Corollary 7](https://homes.cs.washington.edu/~beame/papers/branch.pdf#page=11) yield a nondeterministic n log log n time scale with n ≤ q < 2n. One encoded bit query can be simulated by one q-way query on valid encodings. This gives only a sublinear scale in n⌈log₂ q⌉ through this simulation. Their Boolean Theorem 9 treats deterministic programs. |
| [Research Problem 16.12](https://web.vu.lt/mif/s.jukna/boolean/probl16-12.pdf), [author's note](https://web.vu.lt/mif/s.jukna/boolean/1NBPa.html) and [Research Problem 17.5, printed p. 477](https://web.vu.lt/mif/s.jukna/boolean/bool-V7.pdf#page=484) | In Corollary 1, (i) implies (ii), which supplies a short witness on each accepted input. These questions follow from the same theorem. Counting silent edges in the second problem only strengthens its hypothesis. |
| [Jukna and Razborov, TR96-037, §4, p. 14](https://eccc.weizmann.ac.il/report/1996/037/download/#page=14) | Corollary 1(iii) covers ordinary strong read-once programs. An existential quota-respecting path suffices. [The translation](checks/RefereeOrdinary.lean) preserves the ordered tests and adds one sink. In the [Definition 3.4 game](https://eccc.weizmann.ac.il/report/1996/037/download/#page=10) a corrupter controls over-quota answers. The paper makes no claim for that game or its relaxed rejection rule. Page and theorem numbers refer to the report. |
| [Jukna 2009, author version, p. 2](https://web.vu.lt/mif/s.jukna/ftp/tradeoff-web.pdf#page=2) | The kn budget applies to the n word coordinates on one accepting computation. The n² input matrix entries permit unrestricted reads. Here each literal test is a bit query and counts towards the chosen witness budget. Selection per input and grouping by endpoints have precedents. |
| [BSSV, Theorem 6.6 and Corollary 6.7](https://homes.cs.washington.edu/~beame/papers/randomts.pdf#page=30) | Table 1 compares the first bound for T ≥ n. Both published guarantees concern each input. Fixing a seed in the small-error proof uses uniform error. Repeating on one input need not amplify average advantage. The last two rows concern distinct fixed-coefficient functions. BSSV's Theorem 6.9 uses large-domain queries. |
| [Matrix provenance](PROVENANCE.md) | Only the comparison and digests of the internal manuscript are included. The two main results rely on the weighted rank argument reproduced here. The quadratic comparison uses the earlier argument and an external result. |

## Proofs and reproducibility

The 14 existing sources under `corollaries/` retain their bytes. Five further files are incorporated from the technical review. [Combined](corollaries/Combined.lean), [RareEarly](corollaries/RareEarly.lean) and [Explicit](corollaries/Explicit.lean) give the stronger statements. [RefereeTypes](corollaries/RefereeTypes.lean) and [ProofLinks](corollaries/ProofLinks.lean) check concrete applications and dependencies. [TimeDistribution](checks/endpoints/TimeDistribution.lean) supplies the general finite-walk and conditional-probability conclusions.

The [fresh run](validation/full.log) includes 25 transcript comparisons and 263 axiom reports. The [audit summary](validation/audit.json) enumerates the checkpoints and finite tests. The [environment record](validation/environment.json) distinguishes newly compiled project objects from pinned upstream dependencies. The retained historical reports under `checks/` concern earlier revisions.

## AI disclosure

The closing disclosure identifies OpenAI Codex's role in early research, the precursor, mathematical derivations, the manuscript, the Lean proofs, the additional model checks, verification software and finite tests. It also reports the use of Undermind for literature discovery and citation tracing. The authors remain responsible for the work.

The [STOC 2027 call](https://acm-stoc.org/stoc2027/stoc2027-cfp.html) and [FOCS 2026 call](https://focs.computer.org/2026/call-for-papers-2/) informed the presentation. They apply different identity rules. For a named submission fill in the author and affiliation macros and confirm the current venue's requirements. For double-anonymous review omit acknowledgments and use a screened copy of both the paper and supplement. The presence of this file, historical records and the repository URL can identify a distribution. The authors must confirm the venue-specific disclosure and submission requirements before submission.
