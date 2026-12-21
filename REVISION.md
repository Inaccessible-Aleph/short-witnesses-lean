# Short witnesses and state prediction

This edition follows [the harmonic-bound version](https://github.com/Inaccessible-Aleph/short-witnesses-lean/commit/a6301584ee3401b16043a8992e377b80b728dbeb). The separate [matrix manuscript](PROVENANCE.md) remains unpublished. Its digest identifies the copy used for comparison. No part of that file is included with the distribution.

## The first ten pages

The introduction starts with the effect of allowing a single short path and gives the tail estimate at the same error cutoff. It distinguishes the two historical path conditions and the ordinary strong model from the semantic games. The prediction statement uses an input-independent seed and common resource limits. The comparison with BSSV separates uniform advantage from repeated pointwise computation.

The overview highlights the choices shared across computations. The witness proof selects a set of blue indices by maximizing a sum over distances before choosing one distance. The prediction proof reuses one sample across all recolorings and retains the signed average on the entire cube. Sections 5.2 and 9.7 explain why early failure and complete replay have the same contribution.

## What changes for the encoded quadratic

BJS use the least prime at least n. Section 1.3 explains the loss when transferring the symbol bound to bit tests and gives the example at δ = 3/5. Appendix A.4 contains the quantifiers and rate table. Its input length M = nℓ counts bits for n field symbols. All fractions use the zero set of the field quadratic as denominator. The partial covers have no size bound.

| Result | New conclusion and proof |
| --- | --- |
| Proposition 7 | The earlier harmonic and dimension estimates remain available. At product size q 2^n, single-coordinate and ordered-pair charges contribute at most 2E and 4E. The decoder reconstructs the changed coordinates from the original error. The factor six is an upper bound at the larger threshold. |
| Ordinary digits | The legal interval splits into a full lower half and a shorter upper interval, or fits in one half. The same weights handle both the first moment and the higher moment near the next power of two. The remainders in the log of the covered fraction are linear in n. |
| Proposition 8 | The unrestricted encoding result retains its original range. One injective code can be used at every position within each construction. The graph and code may depend on the parameters. |
| Proposition 9 | At η = δ, fixing the last legal residue costs ℓ−1 bits. At the BJS prime, a mixture of tail words and full words gives the matching exponent for every 21/40 < δ < 1. This works even for a one-word tail. |
| Proposition 10 | At the greatest prime below 2n the higher moment gives a converse with factor 40/21 in the zero-short-error exponent. A positive gap persists for η > 1−δ in the range of Proposition 9(ii). The optimal exponent at the greatest prime is undetermined by this argument. |

The finite bounds and the endpoint η = δ use no short-interval theorem. Both ordinary-digit transfers at the extremal primes use [Baker, Harman and Pintz, Theorem 1](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf#page=1) as stated, with X−X^(21/40) on the left. Appendix A.3 uses the prime number theorem separately.

## Proofs and verification

The [new manifest](separation/manifest.json) contains the three integrated review files, nine further proof files and one file of direct applications and checks. The [proof map](FORMALIZATION.md#encoding-bounds-and-attainment) distinguishes unconditional bounds from the implications with a number-theoretic premise. The [verification instructions](README.md#reproduce-the-lean-checks) describe the fresh build and the separate kernel replay. The formal implications do not use any added project axiom. The Lean sources from the previous edition are retained unchanged, apart from the optional standalone kernel diagnostic.
