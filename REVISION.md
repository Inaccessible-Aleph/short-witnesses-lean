# Revision notes

This revision builds on [6d416444](https://github.com/Inaccessible-Aleph/short-witnesses-lean/commit/6d416444157fc58cc642f42d503bb8e0e71b9639). The earlier paper has SHA-256 prefixes `03168c029adf35a5` for the source and `eabf85fca4a3acfa` for the PDF. Both main theorem statements, the explicit quartic, and the two proof routes for Lemma 4 are retained. The new Corollaries 2 and 3 shift the prediction corollary to number 4.

## Changes after technical review

| Location | Change and reason |
| --- | --- |
| Abstract and §1.1 | Separate all false positives from false positives with a short witness. The clock construction preserves the ordered word and costs at most ⌊KN⌋+1 copies of each vertex. Theorem 1 remains available with its original hypothesis. |
| §§1.1 and 9.3 | Corollary 3 gives an explicit superlinear bound. Its proof treats lengths below the moving cutoff before inverting the finite coefficient. The exact polynomial-size case returns one hard positive input. |
| §1.2 | State count and observation time are shared bounds for every seed. The observer may use the seed. A stopping-time claim would require an additional argument. |
| §1.3 and Appendices A.1 and A.3 | The body identifies the unpublished matrix manuscript, distinguishes its three related results and gives its status. See the [full version fingerprints and comparison](PROVENANCE.md). The earlier manuscript is excluded from the bibliography and distribution. Table 1 marks T ≥ n as our comparison range. |
| §§2.3–2.4 | The opening proof sketch gives the conditional product mass bound, the common retention scale on a grid and the role of the original total budget. It explains union avoidance under red translation, positivity after averaging the changes, and the partition before drawing auxiliary sets. The counts fix the sample prefixes and the visits determine all recolorings. |
| §§8.1–8.2 | The uniform reference case is credited to [Rossman's Equation (5)](https://drops.dagstuhl.de/storage/00lipics/lipics-vol185-itcs2021/LIPIcs.ITCS.2021.70/LIPIcs.ITCS.2021.70.pdf#page=9). The high-degree contribution now derives the factor 3/ln 2 explicitly. |
| §10 | Proposition 5 gives an acyclic graph for any subexponential absolute error budget. It accepts every positive but can be slow outside a selected prefix. The open question charges both missed positives and false positives of the short predicate. The time question now asks about the gap to N log(N/S). |

### Attribution and model assumptions

| Comparison | What the revision establishes |
| --- | --- |
| [Research Problem 16.12](https://web.vu.lt/mif/s.jukna/boolean/probl16-12.pdf), [author's note](https://web.vu.lt/mif/s.jukna/boolean/1NBPa.html) and [Research Problem 17.5, printed p. 477](https://web.vu.lt/mif/s.jukna/boolean/bool-V7.pdf#page=484) | In Corollary 1, (i) implies (ii), which supplies a short witness on each accepted input. These questions follow from the same theorem. Counting silent edges in the second problem only strengthens its hypothesis. |
| [Jukna and Razborov, TR96-037, §4, p. 14](https://eccc.weizmann.ac.il/report/1996/037/download/#page=14) | Corollary 1(iii) covers ordinary strong read-once programs. An existential quota-respecting path suffices. [The translation](checks/RefereeOrdinary.lean) preserves the ordered tests and adds one sink. In the [Definition 3.4 game](https://eccc.weizmann.ac.il/report/1996/037/download/#page=10) a corrupter controls over-quota answers. The paper makes no claim for that game or its relaxed rejection rule. Page and theorem numbers refer to the report. |
| [Jukna 2009, author version, p. 2](https://web.vu.lt/mif/s.jukna/ftp/tradeoff-web.pdf#page=2) | The kn budget applies to the n word coordinates on one accepting computation. The n² input matrix entries permit unrestricted reads. Here each literal test is a bit query and counts towards the chosen witness budget. Selection per input and grouping by endpoints have precedents. |
| [BSSV, Theorem 6.6 and Corollary 6.7](https://homes.cs.washington.edu/~beame/papers/randomts.pdf#page=30) | Table 1 compares the first bound for T ≥ n. Both published guarantees concern each input. Fixing a seed in the small-error proof uses uniform error. Repeating on one input need not amplify average advantage. The last two rows concern distinct fixed-coefficient functions. BSSV's Theorem 6.9 uses large-domain queries. |

## Proofs and reproducibility

The four review files in [corollaries/](corollaries/) retain their original bytes. Nine further proof modules derive the real-parameter short-error bound, time estimate, hard-input statement, and prefix program with an explicit vanishing rate. [Claims](corollaries/Claims.lean) exposes theorem signatures and key definitions. The [coverage guide](FORMALIZATION.md#short-witness-consequences) distinguishes the claims proved by each source.

The [full log](validation/full.log) covers 242 proof modules, the check files, 19 transcript comparisons and 253 axiom reports, including explicit applications. The [environment record](validation/environment.json) describes the fresh project build using the pinned upstream libraries. The earlier records under `checks/` concern the versions identified in those files. The [prefix cases](corollaries/prefix_check.log), [stress test](checks/stress.py) and [sanity test](checks/sanity.py) supplement the Lean proofs.

## AI disclosure

The closing disclosure identifies OpenAI Codex's role in early research, the precursor, mathematical derivations, the manuscript, the Lean proofs, the additional model checks, verification software and finite tests. It also reports the use of Undermind for literature discovery and citation tracing. The authors remain responsible for the work.

The [STOC 2027 call](https://acm-stoc.org/stoc2027/stoc2027-cfp.html) and [FOCS 2026 call](https://focs.computer.org/2026/call-for-papers-2/) informed the presentation. They apply different identity rules. For a named submission fill in the author and affiliation macros and confirm the current venue's requirements. For double-anonymous review omit acknowledgments and use a screened copy of both the paper and supplement. The presence of this file, historical records and the repository URL can identify a distribution. The authors must confirm the venue-specific disclosure and submission requirements before submission.
