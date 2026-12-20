# A finer entropy estimate and its consequences

This revision follows [3c5d0d5](https://github.com/Inaccessible-Aleph/short-witnesses-lean/commit/3c5d0d530eaf7dcd0768d0437460ff05f1c72d59). The 297 proof and check sources of that release retain their bytes. The new development is in [fine/](fine/). The [coverage map](FORMALIZATION.md) links each statement to its typed application.

## Changes to the mathematics

| Location | Change and scope |
| --- | --- |
| §1, Corollary 2 | For fixed η > 0 and sufficiently large R, the bound is 2^(−45) N√(ln ln R) / ln ln ln R. The set of short positives can depend on the graph. Only negative inputs with a short witness at the same cutoff count as errors. The fifth-root consequence is also checked. |
| §§2 and 8.3 | A tangent to the entropy cost of a rare symbol gives a term proportional to (2+A) exp(−A). The variable v grows by 1/v² per step, and the retained entropy is at least exp(−v²). After L_H³ steps the clock reaches ln(2H) with log₂ p = 64 L_H². Both the initial and terminal estimates use the original total certificate budget. |
| Corollary 3 | For any divergent a, the new cutoff is N√a(N)/(2^47 ln a(N)) and the denominator scale is exp(exp(a(N)/4)). The exact-program statement quantifies over all compatible accepting walks. |
| §9.3 | The earlier proof used a grid lemma with incompatible hypotheses. The new proof uses a local step at H = 4h, m = H^150 and 66z ≤ w/128. The stopping argument, layer identity, common layer, moment bound, counting and graph contradiction are checked separately from the discrete proof. The height is denoted by Aₚ. |
| §10 | At ⌊N/5⌋ ≥ 4096 the finite zero-slice proof obtains strictness from existence of a one input. For target one, linearity in Y allows a direct count with one erased bit. A separate nine-row construction gives a smaller graph. The strict obstruction at c = 1/5 applies separately for both choices of the target. |
| Appendix A.4 | Thin products are covered using a space of dimension at most ∑_{j≤min(T,M)} binom(M,j). Every remaining early positive lies within one or two symbol changes of a short error. The finite minimum and the linear-in-M range T ≤ δM, δ < 1/2, are proved on the field input space. |

## Comparisons

* Section 1.3 and Appendix A.4 use [BJS Corollary 3](https://homes.cs.washington.edu/~beame/papers/branch.pdf#page=9) and [Lemma 5](https://homes.cs.washington.edu/~beame/papers/branch.pdf#page=11) to bound partial coverage in the absence of short false positives. The deduction applies to the truncated predicate. The denominator counts positives of the original target. The symbol length, binary encoding length and cost of the dummy initial query are explicit.
* Section 8.2 credits the [general area theorem](https://arxiv.org/pdf/cs/0511039#page=3) for the erasure-channel EXIT identity at a fixed time with side information. The argument here normalizes the entropy and controls all times using one retention parameter.
* Sections 1.3 and 3 compare [Zhou and Li, §4.2](https://arxiv.org/pdf/2612.18599v2#page=6) with the weighted rank condition inherited from the internal draft. The rank required on every pair of disjoint index sets is stronger than a full-matrix rank guarantee in the relevant respect. The internal date establishes no public priority.
* The elementary bit comparison uses individual tests of a bit owned by one symbol and the uniform law on field tuples. The bound is uniform in graph size and the coding map. The [contribution record](PROVENANCE.md) documents the private matrix manuscript and distinguishes the inherited claims.

## Verification

The [parent driver](lean/verify.py) checks each stage and collects the [counts](validation/verified.json) only after all stages finish. The [new stage](fine/verify.py) checks 34 source hashes and four transcripts. Three review files and their reports are included unchanged. The five scalar estimates in `ReviewStep` check a different schedule. The stronger endpoint is obtained from the tangent estimate and the input-level finite lemma.

The [optional kernel replay](validation/KernelAudit.lean) extends the preceding diagnostic with dependency checks on the new endpoints. The fixed-mask graph proof is checked for the adjacent-layer identity and all three parameter bridges. The current time proof is checked for the tangent estimate and its own graph contradiction. Neither route may use the earlier completed time bounds. The [replay report](validation/kernel.log) records exclusions by the Lean replay interface. The [regression test](checks/stage_regression.py) exercises the altered-source check on the new stage as well. The [additional enumeration](checks/CheckBJS.py) is separate from the kernel proofs.

The [environment record](validation/environment.json), [full build output](validation/full.log), [cross-checks](validation/audit.json) and [checksums](SHA256SUMS) identify the distribution and verification scope. The initial project object directory was empty. Only the pinned Lean installation and upstream package builds were reused.
