# Changes to the main article and its technical appendix

The [earlier sources](https://github.com/Inaccessible-Aleph/short-witnesses-lean/tree/a65d5f53a9f4f7c41f396113cc676e66dee4aab6) and [current article](main.tex) use the same explicit quartic and graph model. Success and error are measured at the same deadline. The unrestricted rate in Theorem 1(iii) retains its logarithmic loss.

| Passage | Main change |
| --- | --- |
| Introduction | Three levels of time bounds, their entropy inputs and the extent of machine verification. The layer and small-advantage calculations are in Appendix A.4. |
| Section 4.4, Theorem 3 | A tradeoff between time and the number of distinct visible labels possible at the same midpoint. Conflicts between classes characterize admissible mergers. The parity construction separates uniqueness of the complete walk from local ambiguity. |
| Section 4.5, Theorem 4 | Small certificates of low local load allow a first mask to expose a large set of light coordinates using only exterior bits. Every sufficiently fast graph must violate this condition on many pairs in some pool. |
| Section 10.1 | The repair cost uses the second moment of the certificate sizes on the chosen fiber. Labels for the splice must be fixed before the bad sets are selected. |
| Technical appendix, Sections 1, 10, 13, 34, 39–44 | A conditioning table and explicit integrations for selected deletions, packet patterns, length restrictions and the product of adapted tests. |
| Technical appendix, Sections 24 and 31 | The correct logarithm of the density factor is small relative to the exponent reserve. The comparison of the flattened slope uses its actual logarithmic derivative. |
| Technical appendix, Sections 36, 45–47 | The coupling controls adjacent starting lengths before summation. The two absorptions are separated and the width loss in the present parameter choice is quantified. |
| Lean | The [formalization guide](FORMALIZATION.md) details 46 new indexed results. They include the signed count from grouped lists, restoration of the original product mask after restriction, and algebraic checks of the two budgets and the width tradeoff. |

The [text comparison](evidence/comparison.json) checks 25 numbered statements and 23 proof environments of the main article. All 23 previous statement bodies remain unchanged. The proof of simultaneous returns makes its unit conversion explicit, and two proofs have been added. A comparison of text cannot certify mathematical correctness. The companion article has seven statements and seven proof environments, with the entire source unchanged.

Run `python -B -X utf8 scripts/compare_papers.py` with the baseline commit available, or supply `--baseline PATH` containing both earlier articles. Use `--anonymous PATH/main.tex` to check the unsigned article and appendix together. Use `--json` to print the comparison record.
