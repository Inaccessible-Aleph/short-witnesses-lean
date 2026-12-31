# Theorem statements and proof coverage

The [previous article](https://github.com/Inaccessible-Aleph/short-witnesses-lean/tree/36b3e7701afeea2e054b38c1907d98307fab1c09) and the current article use the same quartic, coordinate ordering, test cost and definition of a timely error. The [source comparison](evidence/comparison.json) records changes to statement bodies, proof environments and formulas. The [formalization map](FORMALIZATION.md) gives the mathematical scope of the proof library.

| Result | Earlier article | Present article | Lean |
| --- | --- | --- | --- |
| Theorem 1, common deadline | N √(ln R_D) / ln ln R_D in order of growth | N √(ln R_D) | Earlier rate proved from the graph for every D. Several components of the stronger proof are checked. |
| Corollary 3 | Earlier cutoff | Larger cutoff, including the joint exceptional bound | Earlier cutoff for an individual graph. |
| Lemma 4 | A two-color extraction | Three simultaneous returns | Ordered words in a common endpoint class, mean distance, return from entropy and signed splice count. The full entropy conditioning and common coloring remain on paper. |
| Lemma 8 | An endpoint selected by the schedule | A prescribed time and density | Proved with the mean charge. |
| Theorem 2 and Corollaries 4–5 | State prediction, weighted selection and information | Same statements | The original type digests and dependency checks are retained. |
| Proposition 6 and the following volume formula | Graph proved, slice factors left unevaluated in Lean | Same graph and asymptotic, including radius zero | Uniform volume theorem with complete twisted character sums. |
| Section 10 | Conditional routes to improved rates | Transfer at constant disclosure time | The possible exponent 2/3 is conditional. |
| Companion paper | 7 numbered statements | Unchanged text and PDF | Unchanged sources, 126 checked entries and 12 applications. |

The main article now has 22 numbered statements and 20 explicit proof environments. Some arguments, including much of the proof of Theorem 1, are written directly in the text. In particular the **definition** of the deadline function immediately preceding Theorem 1 changes. The body of the theorem alone is identical. The comparison checks the two definitions separately. It also checks label uniqueness, unresolved references, the sets of cited keys, the bibliographies and the companion source. A matching text digest establishes textual identity only.

Run `python -B -X utf8 scripts/compare_papers.py` with the baseline commit available. For a source archive use `--baseline PATH` with the earlier pair of source files. The optional `--anonymous PATH` compares a supplied anonymous manuscript to the deterministic transform of the signed source. The `--json` option emits the comparison record.
