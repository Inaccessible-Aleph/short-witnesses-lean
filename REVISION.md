# Equal marginals and short bit witnesses

This revision retains all 331 proof and check sources from [3c4c1c6](https://github.com/Inaccessible-Aleph/short-witnesses-lean/commit/3c4c1c627f5de555da7ae6bcb9c7157149dce1bd). The new [coding stage](coding/manifest.json) adds 18 sources and one transcript with 72 axiom reports. [CodingChecks](coding/CodingChecks.lean) also integrates nine expanded type applications from the review, updating the last one to the new finite encoding estimate. The paper keeps the two main bounds and their hypotheses.

## Guide to the changes

* **Sections 1–2.** The introduction states the two models and the time distribution before the technical estimates. The overview tracks the loss from fixing endpoints, the rare-symbol price, the entropy threshold and the two exponentials. Rounding, the counter graph and inversion are proved together at the end of §8.3.
* **Priority.** The comparison with [Zhou and Li, Theorem B.2(a)](https://arxiv.org/pdf/2612.18599v2#page=16) includes the rank-two exception at dimension two. Section 1.3 gives the ordinary and game references in Jukna and Razborov. [Provenance](PROVENANCE.md) records the role of the unpublished matrix draft. Its contents remain outside this distribution.
* **Section 8.3.** [EqualMarginal](coding/EqualMarginal.lean) derives the initial cost and the whole grid for a nonnegative law with common positive marginals. The existence arguments for a suitable product law and a suitable uniform layer remain distinct.
* **Sections 9–10.** Section 9.3 states the finite interval lemma. Appendix B proves it, including the boundary at distance 2a′. The zero slice and all unit vectors give the main two-target obstruction in Proposition 6. Nine rows give a smaller alternative graph. Linearity counts positives, and two accumulators make detection fast.
* **Appendix A.4.** The native BJS theorem, the deduction for sound partial coverage and the bit-test results have separate assumptions. Proposition 7 recovers a positive from one negative and the one or two changed indices. For arbitrary tests the first term uses the Aharoni–Holzman dimension method. Meshulam's finite bound is included for comparison. Ordinary binary digits give a separate estimate for every fixed test fraction below one.
* **Proposition 8.** Sharpness is over injective codes at unbounded powers of two and suitable prime alphabets. Both the sound construction and the error-dominated construction have complete Lean proofs, including the choice of primes. The graphs can be large. No sharpness claim is made for the standard binary code.

## Reproduction

Use the [single-command build](README.md#reproduce-the-lean-checks). It checks 336 objects from 349 sources and matches 631 axiom reports across 34 transcripts. The optional [kernel replay](validation/KernelAudit.lean) checks the safe nonpartial declarations and 35 named dependency closures. [FORMALIZATION.md](FORMALIZATION.md) records the exact scope and identifies literature comparisons that are external to the proofs.
