# Revision notes

## Changes after technical review

The reference version is [25ac893d](https://github.com/Inaccessible-Aleph/short-witnesses-lean/commit/25ac893d23981b7bc17e9e93227188a57409de4f). Its paper source and PDF have SHA-256 prefixes `646141b506e982fd` and `8cf12055cb93a521`. The new manuscript retains the statements of both main theorems and the same explicit quartic. The author and affiliation slots remain blank.

### Attribution and model assumptions

| Comparison | What the revision establishes |
| --- | --- |
| [Research Problem 16.12](https://web.vu.lt/mif/s.jukna/boolean/probl16-12.pdf), [author's note](https://web.vu.lt/mif/s.jukna/boolean/1NBPa.html) and [Research Problem 17.5, printed p. 477](https://web.vu.lt/mif/s.jukna/boolean/bool-V7.pdf#page=484) | In Corollary 1, (i) implies (ii), which supplies a short witness on each accepted input. These questions follow from the same theorem. Counting silent edges in the second problem only strengthens its hypothesis. |
| [Jukna and Razborov, TR96-037, §4, p. 14](https://eccc.weizmann.ac.il/report/1996/037/download/#page=14) | Corollary 1(iii) covers ordinary strong read-once programs. An existential quota-respecting path suffices. [The translation](checks/RefereeOrdinary.lean) preserves the ordered tests and adds one sink. In the [Definition 3.4 game](https://eccc.weizmann.ac.il/report/1996/037/download/#page=10) a corrupter controls over-quota answers. The paper makes no claim for that game or its relaxed rejection rule. Page and theorem numbers refer to the report. |
| [Jukna 2009, author version, p. 2](https://web.vu.lt/mif/s.jukna/ftp/tradeoff-web.pdf#page=2) | The kn budget applies to the n word coordinates on one accepting computation. The n² input matrix entries permit unrestricted reads. Here each literal test is a bit query and counts towards the chosen witness budget. Selection per input and grouping by endpoints have precedents. |
| [BSSV, Theorem 6.6 and Corollary 6.7](https://homes.cs.washington.edu/`beame/papers/randomts.pdf#page=30) | Table 1 compares the first bound for T ≥ n. Both published guarantees concern each input. Fixing a seed in the small-error proof uses uniform error. Repeating on one input need not amplify average advantage. The last two rows concern distinct fixed-coefficient functions. BSSV's Theorem 6.9 uses large-domain queries. |

### How to read the first ten pages

The three witness conditions appear together on the opening page. The state model charges every state and lets the observer use the seed. Sections 2 and 3 show how two sparse changes leave a weighted bilinear form. The first-match example explains why the exceptional lists require an existential test. The logarithmic integral selects one retention scale over the entire grid. Truncation precedes the choice of one omitted set. For prediction the four-corner mean is nonnegative only after averaging the changes. Blue runs, including their answers, determine the subcubes without using the auxiliary free sets. A 17-point calculation explains why the sampling argument normalizes separately for each input.

Section 8.1 spells out the support reduction. Section 9 distinguishes the discrete schedule inside the main proof from the two proofs of the general lemma. Section 9.8 specifies the output flag and final transition. Appendix A.1 separates the two interpolation estimates. Appendix A.2 cites [Finner](https://doi.org/10.1214/aop/1176989534) for the product inequality. Appendix A.3 gives the quadratic comparison below.

## Proofs retained from the earlier full version

- Section 9.8 gives a fixed multitape Turing machine, its bit-time bound and the direct field-operation count. The compilation proof uses finite controls, unit head movements and a polynomial bound for every intermediate accumulator. It includes the choice of field in the full machine computation. The direct count starts with the chosen representation.

- Section 9.7 records the proof of Proposition 1 for arbitrary local trajectory predicates and the independent Hölder argument in Appendix A.2. The checks also cover the general state bound for a visit menu, limiting coefficients, the layered clock, algebraic degree, binary rank and a polynomial unary scan cost.

- The opening pages give both models, the positive-input quantifier, the two implications for Jukna's questions, and a comparison under explicit input and error conventions.
- Section 2 identifies the two proof mechanisms and compares the loss in the rectangle guarantee of [BSSV, Theorem 5.3](https://homes.cs.washington.edu/~beame/papers/randomts.pdf#page=23) with the signed sum over records. The functions in Table 1 differ.
- Section 5 obtains the leading coefficient 3/50 without sampled addresses when log log(20/δ) is lower order than log Rδ. Section 6 obtains 1/20 with a dense table throughout the stated precision range and 3/50 with a sparse table. All three use the fixed-record estimate proved in Section 7.
- Section 8 compares the uniform reference distribution with [Rossman's Equation (5)](https://drops.dagstuhl.de/storage/00lipics/lipics-vol185-itcs2021/LIPIcs.ITCS.2021.70/LIPIcs.ITCS.2021.70.pdf#page=9). It specifies how literal costs are used after conditioning on previous disclosures.
- Section 9.5 outlines the second proof of Lemma 4 in Lean. Grouping and fixing a common set of expensive groups derives bounded joint tests from the original total cost. A single Hamming difference suffices for the general statement. The proof returns to the uniform law on the full domain and derives both limits.
- Section 9.6 describes the Lean proof of the original clock argument in §8.2. It gives the survival law at arbitrary observation times, the average over each history, a uniform choice of the error parameter and the order of truncation and distance selection. The step constant in §8.2 is now explicit. Section 9.5 is unchanged.
- Section 9 names the real-parameter theorems and records the scope of the Lean checks. The repository link in the paper is enabled by default for the nonanonymous version. The author and affiliation fields remain empty.

## Boundary with the matrix precursor

The manuscript cites the unpublished technical draft *Explicit Binary Matrices with Robust Submatrix Rank and Applications to Boolean Branching Programs*. The version consulted is identified by its source file `binary-rank-revised.tex`, SHA-256 `6893bad014a0bc16e27ebdf36127f33ee25bbe90a20267512648c5f2c7f05d19`. The digest identifies the local version and gives no evidence of public priority. The draft is not included in this distribution.

| Material in that draft | Use in this paper |
| --- | --- |
| Section 2, first part of the elementary interpolation lemma | Same arbitrary nonzero row weights, threshold 8√q and rank bound w/32. Lemma 1 and Appendix A.1 give a self-contained proof. |
| Section 3, quadratic forms with fixed coefficients | Appendix A.3 derives row three of Table 1 for f = 1, g = 0. It applies [BSSV, Theorem 6.3](https://homes.cs.washington.edu/`beame/papers/randomts.pdf#page=29), chooses the parameters and tracks the space overhead of random shifts, a parity pass and majority. The draft's excess success probability equals half the advantage in this paper. |
| Higher poles, further rank scales and syntactic read restrictions | These results are outside the dependencies of the two theorems here. |

The present proofs use the quartic after two sparse changes, an entropy argument for several ordered labels, and local simulations checked on the original cube. The prediction theorem applies to a different function from both the precursor's quadratics and BSSV's Hankel-input function.

## Reproduction and formalization

The [independent run](checks/independent.json) used a fresh clone of [e6314fb](https://github.com/Inaccessible-Aleph/short-witnesses-lean/commit/e6314fbb2eb8280f98d8bb749b79f4957e0354ba), a new elan home, an empty Mathlib cache and the original README command. All 169 listed checksums matched. Lean rebuilt the 153 modules, checked all 21 declarations and elaborated all five applications. The type transcript matched the archived bytes. The earlier [rebuild log](checks/rebuild.log) used a preinstalled toolchain and remains as historical evidence.

The old driver checked 21 axiom reports but did not detect a deleted anonymous example. The five examples now have names and explicit target types. The driver checks their source digest, exact report order and axiom sets. The original 153 modules and both archival manifests retain their original bytes. A second check file audits the new proofs.

The [full audit](checks/release.json) uses a new directory, the version above and the [integrated checks](FORMALIZATION.md#model-and-statement-checks). The nine pinned upstream libraries were installed before this run. The driver starts with zero project objects and compiles 229 modules. It checks the two main sources, the 11 supplementary Lean files and the application generated by [routes.py](checks/routes.py) against 14 archived transcripts. The [log](checks/release.log) records 200 main, 19 supplementary and 6 additional model and statement reports. These include repeated applications. The new selected-dependency traversal adds no axiom report.

During integration the first full run compiled all 229 modules. A supplementary process exited without diagnostic output while checking the filtered dependency traversal. The driver now prints the process status on failure, limits concurrent auxiliary checks, runs that traversal alone and offers an optional fresh directory for inspection. The release record describes the subsequent run from zero project objects. The same Lean files and expected outputs were used in both attempts.

The separate [stress test](checks/stress.py) and [sanity test](checks/sanity.py) exercise finite cases. The clock and discrete proofs share only `PaperLimits` in their project import closures. The cross-application uses just the clock imports and the exact finite-sum statement from the discrete test. See [the coverage map](FORMALIZATION.md) for the distinction between checks at a type and proof-body dependencies.

## AI disclosure

The closing disclosure identifies OpenAI Codex's role in early research, the precursor, mathematical derivations, the manuscript, the Lean proofs, the additional model checks, verification software and finite tests. It also reports the use of Undermind for literature discovery and citation tracing. The authors remain responsible for the work.

The [STOC 2027 call](https://acm-stoc.org/stoc2027/stoc2027-cfp.html) and [FOCS 2026 call](https://focs.computer.org/2026/call-for-papers-2/) informed the presentation. They apply different identity rules. For a named submission fill in the author and affiliation macros and confirm the current venue's requirements. For double-anonymous review omit acknowledgments and use a screened copy of both the paper and supplement. The presence of this file, historical records and the repository URL can identify a distribution. The authors must confirm the venue-specific disclosure and submission requirements before submission.
