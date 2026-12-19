# Revision notes

## Which arguments changed

- Section 9.8 now gives a fixed multitape Turing machine, its bit-time bound and the direct field-operation count. The new compilation proof uses finite controls, unit head movements and a polynomial bound for every intermediate accumulator. It includes the choice of field in the full machine computation. The direct count starts with the chosen representation.

- Section 9.7 records the proof of Proposition 1 for arbitrary local trajectory predicates and the independent Hölder argument in Appendix A.2. The new checks also cover the general state bound for a visit menu, limiting coefficients, the layered clock, algebraic degree, binary rank and a polynomial unary scan cost. Sections 1–8 and the two proofs in §§9.5–9.6 retain their previous source.

- The opening pages give both models, the positive-input quantifier, the two implications for Jukna's questions, and a comparison under explicit input and error conventions.
- Section 2 identifies the two proof mechanisms and compares the loss in the rectangle guarantee of [BSSV, Theorem 5.3](https://homes.cs.washington.edu/~beame/papers/randomts.pdf#page=23) with the signed sum over records. The functions in Table 1 differ.
- Section 5 obtains the leading coefficient 3/50 without sampled addresses when log log(20/δ) is lower order than log Rδ. Section 6 obtains 1/20 with a dense table throughout the stated precision range and 3/50 with a sparse table. All three use the fixed-record estimate proved in Section 7.
- Section 8 compares the uniform reference distribution with [Rossman's Equation (5)](https://drops.dagstuhl.de/storage/00lipics/lipics-vol185-itcs2021/LIPIcs.ITCS.2021.70/LIPIcs.ITCS.2021.70.pdf#page=9). It specifies how literal costs are used after conditioning on previous disclosures.
- Section 9.5 gives a second proof of Lemma 4. Grouping and fixing a common set of expensive groups derives bounded joint tests from the original total cost. A single Hamming difference suffices for the general statement. The proof returns to the uniform law on the full domain and derives both limits.
- Section 9.6 describes the Lean proof of the original clock argument in §8.2. It gives the survival law at arbitrary observation times, the average over each history, a uniform choice of the error parameter and the order of truncation and distance selection. The step constant in §8.2 is now explicit. Section 9.5 is unchanged.
- Section 9 names the real-parameter theorems and records the scope of the Lean checks. The repository link in the paper is enabled by default for the nonanonymous version. The author and affiliation fields remain empty.

## Boundary with the matrix precursor

The manuscript cites the unpublished technical draft *Explicit Binary Matrices with Robust Submatrix Rank and Applications to Boolean Branching Programs*. The version consulted is identified by its source file `binary-rank-revised.tex`, SHA-256 `6893bad014a0bc16e27ebdf36127f33ee25bbe90a20267512648c5f2c7f05d19`. The digest identifies the local version and gives no evidence of public priority. The draft is not included in this distribution.

| Material in that draft | Use in this paper |
| --- | --- |
| Section 2, first part of the elementary interpolation lemma | Same arbitrary nonzero row weights, threshold 8√q and rank bound w/32. Lemma 1 and Appendix A.1 give a self-contained proof. |
| Section 3, quadratic forms with fixed coefficients | The earlier results use the matrix criterion of BSSV, Theorem 6.3. Their constant-advantage reduction uses a uniform shift and a linear correction. Table 1 records this baseline. |
| Higher poles, further rank scales and syntactic read restrictions | These results are outside the dependencies of the two theorems here. |

The present proofs use the quartic after two sparse changes, an entropy argument for several ordered labels, and local simulations checked on the original cube. The prediction theorem applies to a different function from both the precursor's quadratics and BSSV's Hankel-input function.

## Reproduction and formalization

The [independent run](checks/independent.json) used a fresh clone of [e6314fb](https://github.com/Inaccessible-Aleph/short-witnesses-lean/commit/e6314fbb2eb8280f98d8bb749b79f4957e0354ba), a new elan home, an empty Mathlib cache and the original README command. All 169 listed checksums matched. Lean rebuilt the 153 modules, checked all 21 declarations and elaborated all five applications. The type transcript matched the archived bytes. The earlier [rebuild log](checks/rebuild.log) used a preinstalled toolchain and remains as historical evidence.

The old driver checked 21 axiom reports but did not detect a deleted anonymous example. The five examples now have names and explicit target types. The driver checks their source digest, exact report order and axiom sets. The original 153 modules and both archival manifests retain their original bytes. A second check file audits the new proofs.

The [release verification](checks/release.json) started from [a72cabc](https://github.com/Inaccessible-Aleph/short-witnesses-lean/commit/a72cabcf9f188371bb9f37847fe8ab7bcbc6bc63) with a fresh toolchain and pinned upstream libraries. All 216 previous proof modules are byte-for-byte unchanged. The 13 added modules give 229 modules in the [source build](checks/release.log). Its [200 reports](README.md#what-the-driver-checks) include 48 new targets. [The independent complexity check](checks/complexity.log) checks one shared output statement and 28 dependencies across both proofs. Six negative tests checked rejection of altered or extra source files. The [three event checks](checks/events.log) independently inspect state recovery, the full two-sided record inequality and the coloring thresholds. [A separate proof inspection](checks/dependencies.log) follows 53 required dependencies from nine results.

A separate Lake build compiled both Lemma 4 import graphs from source. [Sampling.lean](checks/Sampling.lean) displays the discrete conclusion as an exact rational probability. [The comparison](checks/routes.log) applies the clock proof at that same type without importing the discrete argument. These three reports and the twelve [standalone estimates](checks/disclosure.log) are counted separately. The [coverage map](FORMALIZATION.md) identifies the mathematical steps and the limits of the formalization. The finite tests in [sanity.py](checks/sanity.py) cover 5,100 certificate cases, 999,426 precision choices and 998,977 alternative scales.

## AI disclosure

Section 9 describes how OpenAI Codex contributed to the formalization and finite tests. The closing disclosure covers the earlier research, the matrix precursor, the proofs and the English text. It distinguishes the use of Undermind for literature discovery and citation tracing from the comparisons made with Codex.

The submission follows the placement specified in the [STOC 2027 call](https://acm-stoc.org/stoc2027/stoc2027-cfp.html) and the [FOCS 2026 call](https://focs.computer.org/2026/call-for-papers-2/). FOCS requests a separate disclosure during anonymous review and omits acknowledgments. For an IEEE publication version, include the disclosure in the acknowledgments under the [IEEE Author Center policy](https://conferences.ieeeauthorcenter.ieee.org/author-ethics/guidelines-and-policies/submission-policies/).
