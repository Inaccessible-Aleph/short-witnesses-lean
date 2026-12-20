# Eighth-root bound, two endpoint obstructions and a bit-test comparison

This revision follows [5f54193](https://github.com/Inaccessible-Aleph/short-witnesses-lean/commit/5f54193d8f0c026a575c9f1a0667ade620791113). The previous proof modules are unchanged. Earlier exponents remain available in [stronger/](stronger/) and [joint/](joint/). The current results and independent applications are in [eighth/](eighth/).

## Main changes

| Location | Result and proof |
| --- | --- |
| Corollary 2 | The exponent is 1/8. The constant 2^−21, the original graph space, and the common cutoff for short positives and short errors are unchanged. The threshold depends only on η. |
| Corollary 3 | The variable cutoff uses U = exp(exp((a(N)/2)^8)). The eighth-root cutoff gives U = exp((ln N)^(1/256)). Both probabilities keep their original additive constants of two and six bits. |
| §8.3 | A multiplicative increment 1+2/(15y) spends 3/5 of the marginal entropy. Each remaining error term costs at most exp(−y)/128. The schedule reaches ln(2H) in H⁸ steps. Setting r = 9H⁸ suffices for all subsequent estimates. The factor nine is paid before the eighth root. The input allowance h stays unchanged. Only H = h+2^360 is padded. The thresholds are very large. We do not claim optimal constants or an optimal exponent. |
| §8.3 and §9 | The return event specifies both probability laws. The fixed-mask entropy bound averages over exterior values. The exact split and the window maximization keep a common blue set. The direct Lean applications expose the raw finite parameter, literal words, two denominators and real cutoff. |
| §10 | Proposition 6 retains its common row. Nine disjoint slices give a strict conditional fraction above 2^(−N/5) for either target. The zero slice has an even shorter witness. The remaining range for the exact-program question at this cutoff is 0 < c < 1/5. |
| Appendix A.4 | A product cell with two free symbols has at least one error among four injective images of every point. The resulting bound holds for arbitrary program size and counts errors only among short witnesses on valid encodings. The specialization uses the actual prime field, binary index signs and ceiling width. |

## Comparisons

* Section 1.3 and Appendix A.4 use [BJS Corollary 3](https://homes.cs.washington.edu/~beame/papers/branch.pdf#page=9) and [Lemma 5](https://homes.cs.washington.edu/~beame/papers/branch.pdf#page=11) to bound partial coverage in the absence of short false positives. The deduction applies to the truncated predicate. The denominator counts positives of the original target. The symbol length, binary encoding length and cost of the dummy initial query are explicit.
* Section 8.2 credits the [general area theorem](https://arxiv.org/pdf/cs/0511039#page=3) for the erasure-channel EXIT identity at a fixed time with side information. The argument here normalizes the entropy and controls all times using one retention parameter.
* Sections 1.3 and 3 compare [Zhou and Li, §4.2](https://arxiv.org/pdf/2612.18599v2#page=6) with the weighted rank condition inherited from the internal draft. The rank required on every pair of disjoint index sets is stronger than a full-matrix rank guarantee in the relevant respect. The internal date establishes no public priority.
* The elementary bit comparison is specific to the encoded quadratic for T = o(M). It is independent of the native symbol lower bound. The [contribution record](PROVENANCE.md) keeps the earlier manuscript private.

## Verification

The new stage brings the full build to 284 objects and 297 proof and check files. Its 72 axiom reports bring the combined count to 418 in 29 matched transcripts. See the [declarations](eighth/EighthChecks.log), [coverage map](FORMALIZATION.md), [parent run](validation/full.log), [kernel replay](validation/kernel.log) and [test summary](validation/audit.json). The [driver tests](checks/stage_regression.py) reject changed sources in both the joint and eighth-root stages. [Finite cylinder checks](checks/rectangles.py) enumerate two small codes and test the four-corner estimate separately.
