# Revision record

## Two papers, 30 December 2026

The [43-page signed source](https://github.com/Inaccessible-Aleph/short-witnesses-lean/blob/a865c8ce87da0ab56a47b5d1a85ab4c513b6f30e/short-witnesses-revised.tex) remains in the parent commit. The new main paper has 32 pages. The nine-page companion develops the bit-test results of Appendix A.4. Each has an independent title, abstract, bibliography and disclosure.

* The two-paragraph main abstract introduces short witnesses and adaptive prediction. The first ten physical pages include the comparison table, the four-input cancellation, the witness reduction and the proof without a sampling table. The organization paragraph ends §1.
* The proofs of Corollaries 3 and 4 now close §§8.3 and 6.3 respectively. The discrete proof of Lemma 4 and the Turing machine simulation occupy Appendix C. The paper gives mathematical descriptions of the formal statements. [FORMALIZATION.md](FORMALIZATION.md) retains the exact names and scopes.
* The [audit](MATHEMATICAL-AUDIT.md) records every statement, proof body and bibliography transfer. The unaltered Lean sources and archival verification evidence cover both papers. This revision has no new Lean run.

### Final checks on the split edition

* Appendix C.1 now writes M = 2^(A_q) with A_q = 2^(2q+16), matching §9.2 and the existing discrete proof. Both references in Appendix B already reached the square-root bound (23). Its label and number remain unchanged.
* The introductory links now lead directly to the two corollary proofs. Section 9.4 gives the repository URL, branch and reproduction command. The review copy instead uses its enclosed supplement.
* Section 3 points to the interpolation proof in A.1. Appendix A.3 defines the quadratic directly. The original attribution and the unpublished manuscript's precise internal numbering remain in the contribution record.
* The main bibliography now has 24 items. The finite-field aside and SCPmath note have been removed. The Beame–Jayram–Saks entry points to Theorem 6, Corollary 7 and Theorem 9. The companion keeps its original references and PDF.
* The original 27 statement environments are intact. The only change inside a proof body replaces the name of the matching lemma by a description. See the exact source checks in [the audit](MATHEMATICAL-AUDIT.md).

## Earlier signed edition

The following history uses the section, page and proposition numbers of the former combined manuscript.

## Total test budgets and the related read-once bounds

This revision keeps the 43-page length, the theorem and equation numbers, and the two main proofs. The opening now starts with two scans of an N-bit input. It distinguishes a bound for every fixed multiple of N from the growing lower bound on the shortest path, and separates both from the question of predicting an output from an adaptive state.

Sections 1.1 and 1.3 credit Xiao and Huang, explain the consequence for Jukna’s second question by sensitivity and compare the shift and finite-field constructions. The parity example on printed page 4 shows how their function can enforce a full scan and still admit short witnesses for over half of its zeros. Section 2.2 explains why the cuts in our witness argument may overlap. The [contribution record](PROVENANCE.md) gives the references. The [formalization map](FORMALIZATION.md) identifies the limits of the unchanged Lean evidence. No Lean compilation was performed for this edition.

In both PDFs link text is blue (`#0000FF`). Other text, formulas, headings and rules are black (`#000000`).

## Earlier changes from the 42-page manuscript

## Correction to the subcube comparison

For a fixed threshold B first find a minimal cover of the small-product part. Shrink the ambient binary subcubes around private vertices to bound the number of original products. The shrunken cubes need not cover the original set. Each **original** product costs at most B. The two applications use q and q·2ⁿ. In the old paragraph charging only q at the second threshold was wrong. Equations (26) and (27) had separate proofs independent of this step.

A concrete regression uses n = 4, q = 5 and the last two words fixed to zero. Six bit tests leave 25 legal vectors. The threshold q·2ⁿ is 80. There are 9 zeros and 16 errors, so even the number of zeros exceeds q. The [enumeration](validation/exact-test.json) records the nine vectors.

## Revised and new statements

* Proposition 7 charges single changes and ordered double changes together. With u = (√5−1)/2 the tangent inequality gives (2u−u²)H ≤ (2u+1)E. This replaces 6E by (3+√5)E/2 in the large-threshold branches and the higher moment. Optimality of this coefficient is open.
* Proposition 9 includes η = δ, a finite lower bound δM − 2n − 3ℓ + 4 on the logarithm of the numerator at the least prime, and the general short-interval transfer. Proposition 10 treats the same n at both primes and distinguishes the equality case η = 1−δ.
* Proposition 11 gives the exact eligible set and one simultaneous realizing graph. The minimum ordinary word cost is popcount(q−1). At zero short errors Proposition 12 precludes all short acceptances for the greatest prime at each fixed δ < 19/40 and all sufficiently large dyadic n.
* For a left interval exponent θ the corresponding threshold is δ < 1−θ. The moment argument uses 1/2 ≤ θ < 1. The published numerical choice remains 21/40. The two preprint implications are identified separately in the paper.

## Compact proof tree

The 326-module compact base retained 176 indexed declarations. The second-threshold charge now has a new proof. The revised graph has 330 modules, including [Strengthening](lean/Strengthening.lean), [ExactCover](lean/ExactCover.lean), [IntervalTransfer](lean/IntervalTransfer.lean) and a new [Meshulam](lean/Meshulam.lean) proof. The six [applications](validation/Applications.lean) are checked after the core build. The proof tree has one import root, with no legacy exponent directories.

Of the initial 176 indexed declarations, 170 retained the same raw type digest. The type of `edge_rate` differs only in the hygienic name of the automatically generated primality instance after moving from `LinearRemainder` to `PrimeComparison`. The five former endpoints `six_split`, `binary_both`, `moment_graph`, `local_six` and `standard_six` are replaced. Forty-two entries are new in the 213-entry list. Proof and dependency checks are distinct from digest comparisons.

See the [formalization map](FORMALIZATION.md) for differences between the written and machine-checked arguments and for the external literature inputs.

## Earlier typesetting corrections

Corollary 3 and Section 10 use the same cutoff `B_a` in (2). The overview states the zero-cost convention at zero marginal and includes the factor `1/ln 2` in the scale diagram. Theorem 2 also uses larger outer floor delimiters. Sections 4.2 and 5.1 and Appendix A.1 clarify the notation for block sizes, rounding and summation indices.

All 27 equation numbers and their page locations are unchanged. The Lean sources, scripts and verification transcripts are identical to those of the preceding 43-page version. This typesetting update did not rerun Lean.
