# Version and contribution record

Section 1.3 compares the paper with an internal manuscript titled *Explicit Binary Matrices with Robust Submatrix Rank and Applications to Boolean Branching Programs*. The copy bears the date 15 December 2026. According to the author it has no public posting, submission or publication. The date is internal. The digests below identify the files used in this comparison. They cannot establish when the files existed or public priority. The paper contains the proofs of all matrix facts used for its two theorems.

| Internal copy | SHA-256 of the original bytes |
| --- | --- |
| LaTeX | `6893bad014a0bc16e27ebdf36127f33ee25bbe90a20267512648c5f2c7f05d19` |
| PDF | `f153c28b0be267fea643265800f0ba4cda2ab653ed6755fed35d6430eab09e77` |

## What is inherited

| Internal result | Use in the present paper |
| --- | --- |
| Lemma 2.1, simple-pole part | Lemma 1 and Appendix A.1 credit the earlier weighted trace matrix bound, including arbitrary nonzero row weights, threshold 8√q, rank s/32 and interpolation argument. Only disjoint row and column sets are needed. |
| Theorem 3.1 | Table 1, third row, and Appendix A.3 use the quadratic member f = 1, g = 0 and the earlier shift, correction and amplification argument. This comparison invokes BSSV Theorem 6.3 externally. The main lower bounds do not use the quadratic tradeoff. |
| Theorem 8.1 | The earlier result concerns a different quadratic function, counts edges and imposes a syntactic read bound including inconsistent paths. Its hypothesis and conclusion are distinct from the existential witness condition in Theorem 1. Neither of the present proofs uses this result. |

## Public comparison

[Zhou and Li, CharRigid v2, §4.2](https://arxiv.org/pdf/2612.18599v2#page=6) describe a Cauchy–Trace matrix in public work predating the date on the internal copy. [Theorem B.2(a)](https://arxiv.org/pdf/2612.18599v2#page=16) gives whole-matrix rank D/2 in characteristic two for dimension D > 2. The case (q,m) = (2,1) has dimension 2 and rank 2. We credit the public construction of the reciprocal-difference trace matrix. Here the proof needs rank at least w/32 for **each** pair of disjoint w-element index sets with w ≥ 8√q and **every** nonzero row weighting before taking the trace. Knowing the rank of the full unweighted matrix does not certify these particular minors. No claim of public priority rests on the internal date or on the use of simple poles.

## What is contributed here

The quartic uses two sparse input changes to produce a weighted bilinear form. The witness argument applies a product-law inequality at successive conditional histories, using one retention parameter for the disclosure times. The uniform-reference step follows Rossman's useful-index proof, as explained in Section 8.1. The prediction argument controls a signed sum by replaying four trajectories and normalizes the sample across recolorings. For fixed disclosure time the erasure identity follows the [general area theorem](https://arxiv.org/pdf/cs/0511039#page=3). The proof uses a single retention parameter to control all disclosure times on a growing grid. Sections 1.1, 8.3 and 10 give the joint time and short-error bound, the distribution of shortest accepting witnesses, the prefix obstruction for absolute errors and nine disjoint unit-vector examples excluding c ≥ 1/5 on each fiber. Appendix A.4 derives the zero-short-error partial-coverage comparison from [Beame, Jayram and Saks](https://homes.cs.washington.edu/~beame/papers/branch.pdf#page=9). The bit bounds count valid field inputs. The thin-product dimension argument follows the indicator method credited to Aharoni and Holzman in [Ellis, Proposition 2](https://arxiv.org/pdf/1003.2960#page=4). [Meshulam's theorem](https://arxiv.org/pdf/1003.2960#page=6) supplies the sharper count of irredundant subcubes. The supplement includes a proof via the set-pair inequality. Appendix A.4 applies it separately at two volume thresholds.

The decoder and the extension of the clock argument to all equal-marginal laws grew out of earlier reviews. The final review of the 42-page text identified an erroneous charge for a large product after shrinking subcubes. The present version returns to the original products at their respective thresholds. The joint tangent estimate, the exact zero-short-error criterion and the transfer from general left prime intervals incorporate the three accompanying proof files, adapted to the compact development. The new subcover proof and six graph-level applications are included in this revision. These results concern legal field inputs and unrestricted graph sizes. None is attributed to the matrix manuscript.

This record contains the comparison and version fingerprints only. The internal manuscript is excluded from the distributed sources.
