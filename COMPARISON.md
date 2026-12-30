# Comparison with the preceding public manuscripts

The baseline is [commit eaef1256](https://github.com/Inaccessible-Aleph/short-witnesses-lean/tree/eaef1256cf73480d1f205b8ff4c59f7945184f4f). The [earlier comparison](https://github.com/Inaccessible-Aleph/short-witnesses-lean/blob/eaef1256cf73480d1f205b8ff4c59f7945184f4f/COMPARISON.md) documents the division of the longer article into two papers.

## Main paper

| Earlier statement | Current statement | Relation |
| --- | --- | --- |
| Corollary 2 | Theorem 1 | Same deadline for coverage and false positives. The coefficient 2^(−45) is specified in the inversion proof in §8.3. |
| Theorem 1 and the fixed-K part of Corollary 2 | Corollary 1 | At a fixed linear budget only early negatives have to be counted. Counting all negatives suffices as a special case. Section 4 gives a separate proof after enforcing the deadline. |
| Corollary 1 | Corollary 2 | Unchanged text of the three path restrictions and the read-k extension. |
| Corollary 3 | Corollary 3 | The early deadline is written using one quarter of the coefficient in Theorem 1. |
| Theorem 2 and Corollary 4 | Same numbers | The finite prediction inequality and seed guarantee are unchanged. The observer sees the state and the optional independent seed. |
| Lemma 6 | Lemma 6 | Same finite parameters. The growth of the double logarithm of W is now explicit. |

The fixed-layer parameters from §§9.2–9.3 appear at the start of Appendix B. In the proof of Lemma 9 both applications of the square-root estimate refer to the numbered inequality with source label `oldStep`. Appendix C.1 uses the same A_q as Appendix B. Section 1.3 adds a versioned reference to the SCPmath working paper and its reduction.

## Bit-test coverage

The change to Proposition 1 is restricted to the large-product alternative. At threshold q·2ⁿ the error charge is now (2 + 2/(3√n))E. At threshold q both the small-product allowance and the error coefficient are unchanged. The term also improves the finite moment inequality in the proof of Proposition 4. Each application of the irredundant-subcube bound retains the volume of the original products. The leading exponents and the hypotheses of Propositions 2–6 are unchanged.

The certificate formulation fixes one common set D of negatives. Its converse constructs a single finite acyclic graph for all eligible positives. The identification of a codeword with the support of a constant-weight vector is credited in the proof of Proposition 2. Relevant sources appear in [the contribution record](PROVENANCE.md).

## Checking the comparison

Run `python -B -X utf8 scripts/compare_papers.py` from a checkout containing the baseline. In a shallow checkout supply `--baseline PATH` with a directory containing the two earlier LaTeX files. The script checks their SHA-256 digests and the label and numbering maps. It reports 27 formal statement environments and 26 proof environments. Five statement texts and eight proof bodies have edits, including changes to references. The proof count excludes arguments written directly in the text. Equality of source strings is a textual check. It does not establish mathematical equivalence.

The option `--anonymous PATH` compares a supplied unsigned source with the deterministic transformation of the main file. The option `--json` prints the [comparison record](evidence/comparison.json) with file and statement hashes, line numbers and formulas counted by matching LaTeX delimiters.
