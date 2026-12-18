# Revision notes

## Which arguments changed

- The opening pages give both models, the positive-input quantifier, the two implications for Jukna's questions, and a comparison under explicit input and error conventions.
- Section 2 identifies the two proof mechanisms and compares the loss in the rectangle guarantee of [BSSV, Theorem 5.3](https://homes.cs.washington.edu/~beame/papers/randomts.pdf#page=23) with the signed sum over records. The functions in Table 1 differ.
- Section 5 obtains the leading coefficient 3/50 without sampled addresses when log log(20/δ) is lower order than log Rδ. Section 6 obtains 1/20 with a dense table throughout the stated precision range and 3/50 with a sparse table. All three use the fixed-record estimate proved in Section 7.
- Section 8 compares the uniform reference distribution with [Rossman's Equation (5)](https://drops.dagstuhl.de/storage/00lipics/lipics-vol185-itcs2021/LIPIcs.ITCS.2021.70/LIPIcs.ITCS.2021.70.pdf#page=9). It specifies how literal costs are used after conditioning on previous disclosures.
- Section 9 describes the finite interfaces. The 153 proof modules retain their archived digests. The checks in `lean/Check.lean` and the optional Python tests are separate from those archived modules.

## Boundary with the matrix precursor

The manuscript cites the unpublished technical draft *Explicit Binary Matrices with Robust Submatrix Rank and Applications to Boolean Branching Programs*. The version consulted is identified by its source file `binary-rank-revised.tex`, SHA-256 `6893bad014a0bc16e27ebdf36127f33ee25bbe90a20267512648c5f2c7f05d19`. The digest identifies the local version and gives no evidence of public priority. The draft is not included in this distribution.

| Material in that draft | Use in this paper |
| --- | --- |
| Section 2, first part of the elementary interpolation lemma | Same arbitrary nonzero row weights, threshold 8√q and rank bound w/32. Lemma 1 and Appendix A.1 give a self-contained proof. |
| Section 3, quadratic forms with fixed coefficients | The earlier results use the matrix criterion of BSSV, Theorem 6.3. Their constant-advantage reduction uses a uniform shift and a linear correction. Table 1 records this baseline. |
| Higher poles, further rank scales and syntactic read restrictions | These results are outside the dependencies of the two theorems here. |

The present proofs use the quartic after two sparse changes, an entropy argument for several ordered labels, and local simulations checked on the original cube. The prediction theorem applies to a different function from both the precursor's quadratics and BSSV's Hankel-input function.

## Verification boundary

The current supplement adds a Lake project for the 153 proof modules and `Check.lean`. The first research workspace had a different target list and an empty dependency manifest. The distributed lockfile follows the Mathlib checkout used for the recorded build, including all eight transitive dependency revisions. The proof sources and the earlier verification transcripts are unchanged.

The [clean build progress log](checks/rebuild.log) records a fresh build of the 153 local proof modules with three workers and no core cache. The 21 printed declarations passed the axiom checks. The five explicit applications in Check.lean elaborated in the same run. The compiler and Mathlib dependencies were prebuilt. The [finite test script](checks/sanity.py) passed on 5,100 certificate cases, 999,426 integer precision cases and 998,977 alternative scales.

The discrete witness argument and finite state inequality have Lean proofs. The continuous proof of the ordered-label lemma, the derivation without a visit table, the dense-table variant and the asymptotic comparisons are mathematical arguments in the paper. The five type checks elaborate applications of existing finite theorems. They are not five additional lower bounds.

## AI disclosure

Section 9 describes how OpenAI Codex contributed to the formalization and finite tests. The closing disclosure covers the earlier research, the matrix precursor, the proofs and the English text. It distinguishes the use of Undermind for literature discovery and citation tracing from the comparisons made with Codex.

The submission follows the placement specified in the [STOC 2027 call](https://acm-stoc.org/stoc2027/stoc2027-cfp.html) and the [FOCS 2026 call](https://focs.computer.org/2026/call-for-papers-2/). FOCS requests a separate disclosure during anonymous review and omits acknowledgments. For an IEEE publication version, include the disclosure in the acknowledgments under the [IEEE Author Center policy](https://conferences.ieeeauthorcenter.ieee.org/author-ethics/guidelines-and-policies/submission-policies/).
