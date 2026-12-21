# Short witnesses and state prediction

This revision follows [the preceding version](https://github.com/Inaccessible-Aleph/short-witnesses-lean/commit/7edd0e0c2dde7523125d751e3473b0ef11b60fb1). The [matrix manuscript](PROVENANCE.md) remains a separate, unpublished work. Its fingerprint identifies the version used for comparison.

## Reading the first ten pages

The overview separates two uses of fixed segment endpoints. A nondeterministic witness is truncated before any replacements. Every blue path touching the free coordinates is removed before testing existence. For prediction the two colors replay their own trajectories with a common sample across recolorings. The proof controls the signed sum input by input.

Corollary 1 concerns ordinary compatible paths. The strong version of the semantic game with a passive corrupter on negative inputs still requires a winning strategy on positives. Neither game is claimed. BJS's symbol-query bound, the sound partial-cover consequence and the estimates for individual bit tests are distinct statements.

## Mathematical changes

* **Section 8.3.** At (22) the two tangents contribute two constants. Conditional expectation of the *sum* of the two heavy, previously unhit masses is at most exp(−A) after averaging over histories. This pays the mass term once. The finite bound counts all accepted negatives of the graph to which it is applied. In the truncated graph these are exactly the short errors.
* **Proposition 7.** Split at product size q. Decode from the negative and changed index set. Multiplicity gives a common coefficient n + binom(n,2)/L_q with L_q = min((log₂ q)²/4, √q−1). The coefficient is at most 32 n²/(ln n)² when 4 ≤ n ≤ q. For ordinary digits, counting fibers gives q 2^T H_q^(n−1) in place of qD_T.
* **Proposition 8.** A central binomial argument leaves a reserved prefix even for the least prime at least n, for every sufficiently large power of two n. The two constructions may choose different injective codes. Each uses one code at every position. The graph may be exponentially large.
* **Proposition 9.** With ordinary digits the short-error construction works at every admissible prime for η < δ. The sound construction permits a choice of prime and applies for δ > 21/40. Its asymptotic prime selection uses [Baker, Harman and Pintz, Theorem 1](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf#page=1). The paper uses the published result. The Lean file proves the implication with its exact statement as an explicit premise. No verification of that analytic number theory theorem is claimed.

## Verification

See the [proof map](FORMALIZATION.md#encoding-bounds-and-attainment) and [build instructions](README.md#reproduce-the-lean-checks). All earlier proof files are retained. The only edit among the earlier 349 Lean sources is a corollary number in a comment in [PaperPrediction](lean/PaperPrediction.lean). The 15 files in [harmonic](harmonic/manifest.json) include 16 independent checks, 46 named results and three further direct applications. The combined build checks 364 Lean sources, 351 compiled project objects, 36 transcripts and 693 reports. Reports include checked applications and definitions.
