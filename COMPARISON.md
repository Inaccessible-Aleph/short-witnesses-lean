# Changes to the two papers

The [previous public text](https://github.com/Inaccessible-Aleph/short-witnesses-lean/tree/df1daad9a0eee522392d0569a7f657103af29124) is the baseline. The [comparison record](evidence/comparison.json) lists each numbered statement by label, old and new position, source line and digest. The [proof guide](FORMALIZATION.md) describes the assumptions and the scope of the Lean checks.

## Short witnesses and state prediction

* Theorem 1 and its corollaries keep their statements. A positive needs one accepting witness by time T. Only negatives accepted by that same T are charged. Section 8.3 distinguishes the original graph from the filtered graph before bounding the error from splicing.
* Section 1.3 compares the layered model of [Kernel R](https://doi.org/10.5281/zenodo.25227544) with total states. The first inequality in its Theorem 10 yields the precision row of Table 1 after increasing the width allowance. [CorrelationPrecision](lean/CorrelationPrecision.lean) derives the numerical consequence with the external inequality as a hypothesis. The earlier bound is on a different explicit family. The discussion separates the degree of the data polynomial at fixed coefficients from the degree in all input bits.
* Proposition 2 now states its advantage premise. With only the growth conditions, a halting one-state machine at time zero and a target of one half would invalidate the time implication. The proof already used the actual readout advantage. The finite bound (12), Theorem 2 and Corollary 4 are unchanged.
* The introductory comparison and Sections 5–7 identify the shared proof steps. The same uniform degree-four function supports the two main theorems. The witness argument uses the first matching word for one color and existential acceptance for the other.

## Bit-test coverage

* Theorem 1 estimates the optimum for a fixed injective code, including codes with unequal isolation costs. With no short error there is at most one unrestricted coordinate. Dropping it bounds the count above. Two reserved coordinates give the lower bound. [CodebookCoverage](lean/CodebookCoverage.lean) combines attainment and the two estimates without a prime-interval assumption.
* Proposition 1 changes the error coefficient above volume q·2ⁿ from 2 + 2/(3√n) to 7/4 + 2/(3√n). [WeightedCharges](lean/WeightedCharges.lean) treats the entire graph at its original cutoff. The formula uses the real error count, even when some field vectors have equal encodings. The earlier unweighted estimate remains available. The smaller threshold q and the exponent comparisons are unchanged.
* Propositions 2–6 keep their statements. In particular, the greatest-prime exponent in Proposition 4 is an upper bound on the covered fraction. The certificate obstruction and the two completion coordinates explain why the logarithms in Theorem 1 are only taken above the indicated threshold.
* [Applications](results/bjs/Applications.lean) adds maximization over one common exceptional set, a weighted subcube bound and the corresponding prime-gap application. An opposite-label collision left in the promise gives infinite certificate cost for the affected positive.

## Checking the comparison

Run `python -B -X utf8 scripts/compare_papers.py` from a checkout with the baseline commit. Alternatively use `--baseline DIRECTORY` with the two old TeX files. The optional `--anonymous FILE` compares a supplied anonymous source with the output of [anonymous.py](scripts/anonymous.py).

The script checks the 28 statements and 27 explicit proof environments, cross-references and bibliographies. It identifies changed source text. It does not establish logical equivalence or include every argument written outside a proof environment. The two Lean indices contain every previous entry with the same type digest. The new entries and the additional graph applications are listed in the current type manifests.
