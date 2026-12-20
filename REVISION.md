# Finite clock bounds and short accepting witnesses

This revision builds on [5c4d03d](https://github.com/Inaccessible-Aleph/short-witnesses-lean/commit/5c4d03d9c4ee9c56f599233663e1c4cab80df327). The previous TeX and PDF have SHA-256 prefixes `cf9075a1cd3088ef` and `ba860d9051ae07cb`. The quartic, both main theorem statements and all 262 earlier Lean sources keep their previous definitions or bytes. The author and affiliation fields remain open. Only [fingerprints and attribution](PROVENANCE.md) are supplied for the unpublished matrix draft.

## What changed

| Location | Result and proof |
| --- | --- |
| Abstract, proof guide, §§1.1 and 2.3 | The proof guide points directly to the uniform finite argument. The opening comparison distinguishes absolute counts on the cube from fractions on the target fiber. Section 2 explains the dependence of the grid on the time multiplier. |
| Corollary 2 | For a set L of positives with deficit d, let R = N/(S+d+2). One T-short witness per input suffices. At most 2^((1−η)N) negatives may have any such witness. The lower bound is N(ln ln R)^(1/200)/2^21 for large R, uniformly at fixed η > 0. Longer erroneous witnesses are unrestricted. |
| Corollary 3 | Set B = N(ln ln N)^(1/200)/2^22. The absolute fraction of positives with witnesses shorter than B is below 2^(−N^γ+S+2) for each fixed 0 < γ < 1 under the same short-error budget at ⌈B⌉−1. At polynomial size this yields a conditional bound below 2^(−N^α) for each fixed 0 < α < 1. For exact recognition every compatible accepting walk on every other positive has length at least B in literal tests. |
| §1.3 | An explicit simulation of the cutoff by symbol queries preserves acceptance on legal encodings. With M encoded bits and m = min(T,V−1), it has at most 3+VMm nodes and longest path at most m+1. Exactness on all legal encodings remains essential to apply [BJS Corollary 7](https://homes.cs.washington.edu/~beame/papers/branch.pdf#page=11). The simulation costs one symbol query per bit test and one dummy query at the source. |
| §9.3, Lemma 6 | The clock proof no longer takes a fixed-grid limit inside a growing-time argument. The proof gives one interval, blue set and distance and tracks parity, the class density, disjointness, both free blocks and the factor of two for errors. The finite coefficient is W^32 for W = 2^(p^4), p = 2^(H^160) and H ≥ 2^20(t+1). |
| §9.3, Lemma 7 | A separate proof of the original k* cutoff gives the common integer layer by a harmonic sum, derives the Hamming separation and checks the two floors. This proof uses fixed-size masks and clock disclosure. The existing Lean theorem uses batches. The paper also states the bound for an arbitrary set, including the empty set, with the cost of a full cutoff counter. |
| §§8.2, 9.5 and 9.6 | Both proofs of the original ordered-certificate lemma are retained. The new time proof uses the finite clock estimates, with an explicit grid replacing the qualitative stopping argument. |

## Formalization and evidence

The [proof map](FORMALIZATION.md#short-witness-consequences) gives the exact assumptions. [TimeAudit](stronger/TimeAudit.lean) incorporates both review results, `finite_count` and `every_walk`, preserving the earlier rates. [StrongerChecks](stronger/StrongerChecks.log) prints the new statements and checks 23 declarations, including the clock calculation, graph and canonical cube theorems, time inversion, strict event, all-walk quantification, comparison with the former cutoff and symbol simulation.

The [default full run](README.md#reproduce-the-lean-checks) compiles from an empty project output directory. It includes 274 proof and check files, 261 compiled project objects, 27 transcripts and 288 axiom reports counting repeated applications. The [run record](validation/environment.json) distinguishes the stages used to produce this release from the single command for independent builds. Historical reports in `checks/` refer to earlier revisions. All reference transcripts and sources are covered by [SHA256SUMS](SHA256SUMS).

The time exponent and constants are sufficient for the argument. No optimality claim is made. The comparison with BJS concerns the transfer of their particular bound. Historical priority, external results and assessment of conference readiness are outside the proof checker.
