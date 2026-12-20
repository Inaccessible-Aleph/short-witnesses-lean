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

## What is contributed here

The quartic uses two sparse input changes to produce a weighted bilinear form. The witness argument applies a product-law inequality at successive conditional histories, using one retention parameter for the disclosure times. The uniform-reference step follows Rossman's useful-index proof, as explained in Section 8.1. The prediction argument controls a signed sum by replaying four trajectories and normalizes the sample across recolorings. Sections 1.1, 9.3 and 10 give the joint time and short-error bound, the distribution of shortest accepting witnesses, and the prefix obstruction to larger absolute error budgets.

This record contains the comparison and version fingerprints only. The internal manuscript is excluded from the distributed sources.
