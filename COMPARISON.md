# Changes to the main article and its technical appendix

The [preceding release](https://github.com/Inaccessible-Aleph/short-witnesses-lean/tree/e5c0e59f1d86e285fd749f3fe699edf99b9c2bd3) and [this article](main.tex) measure success and error at the same deadline on the same explicit quartic. The general time bound retains the logarithmic loss in Theorem 1(iii). The square-root bound in Theorem 1(i)–(ii) now has a complete proof in Lean.

| Passage | Change |
| --- | --- |
| Introduction and Appendix A.6 | The comparison credits Pothula and Xiao and Huang. It distinguishes commit dates from public priority, records the reread threshold in the revised preprint, and derives a prefix bound for short errors from Pothula’s sound count. Section 1.3 also compares Li’s leaf-query budget for tree evaluation. |
| Section 4.4, Theorem 3 | The entropy bound uses the actual conditional distribution at a midpoint. Walks with half-lengths $t,2t,4t$ yield one set of starts and one pool simultaneously for every list predictor. The mean list length is charged over the entire cube. |
| Section 4.5, Theorem 4 | The statement spells out $N\ge5$ so the pool normalization is defined. The Lean proof now combines repair, low-load certification and the signed return for the grouped labels. |
| Section 9 | The proof map gives a finite inequality for the square-root rate and separates the technical appendix from the kernel checks. |
| Section 10, Proposition 8 | One pool and a large subclass are fixed before all restrictions to light coordinates. A joint law for choosing coordinates incurs a mutual information cost. |
| Appendix A.7, Proposition 9 | A joint law on a record triple and three perturbations receives credit for the conditional entropy of choosing them. For uniform draws on unused sites the three observers also face a common probability bound. |
| Appendix A.8 | At a coincidence one label can still be checked. A second coloring improves the list exponent from $1/7$ to $5/34$. The slot count can be used throughout the two structural theorems. |
| Appendix A.9, Proposition 10 | A common name certifies an entire rectangle of string pairs. Conditional mutual information bounds how well it can conceal each missing string. This estimate applies on a full largest endpoint class for every coloring. |
| Appendix A.10, Proposition 11 | The local word lists always share an entry on the prescribed pair. With high probability the overlaps are small in product even if each slot selects the most favorable pair after seeing the three shifts. |
| Appendix A.11, Proposition 12 | A random mask detects when a small number of positions can certify all the slots with small intersections. The alternative bound charges the ordered tuple of selected words once per position. |
| Appendix A.12, Theorem 5 | Public lists give a certificate bound on the scale of the pool, many large lists at one input, and a conditional entropy lower bound even after revealing some selected words. |
| Appendix A.13, Theorem 6 | Two disjoint pools and an independent row sample control a joint choice of words even for adaptive omissions. At the original input a linear number of row positions is needed to certify the slots with large lists at the shifted input. |
| Technical appendix | The guide traces the budgets. At (AP10)–(AP11) the selected time mass is tested for each individual choice before averaging. The proof handles the thin residual mass separately. The appendix has the same 47 sections. |
| Lean | The [formalization guide](FORMALIZATION.md) describes the 665 additional entries, the effective finite bounds and their quantifier order. |

The [text comparison](evidence/comparison.json) checks the signed texts against the release linked above. Of the 31 numbered statements in the main article, 22 have unchanged text, three have changed and six are new. Of the 29 proof environments, 20 are unchanged. The companion article with seven statements and seven proof environments is unchanged. These counts detect edits. Mathematical correctness requires separate review.

Run `python -B -X utf8 scripts/compare_papers.py` with that release in the local Git history, or supply `--baseline PATH` containing the three previous LaTeX files. Use `--anonymous PATH/main.tex` to check the unsigned article and appendix together. Use `--json` for the comparison record.
