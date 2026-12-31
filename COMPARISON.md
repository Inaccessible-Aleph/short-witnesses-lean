# Results and proof coverage

The [preceding public text](https://github.com/Inaccessible-Aleph/short-witnesses-lean/tree/e994f5e729480a7b385e03535d36a80953f418c5) is the baseline for the [source comparison](evidence/comparison.json). The main article has 25 numbered statements. The companion has seven. The companion source and its 80-module closure are unchanged.

## Main paper

* Theorem 1 and Lemma 6 state the full variable error range. The endpoint and entropy arguments use a working scale selected before the mask. The small-scale proof fixes the surviving rows independently of the column sample and bounds the blue tests before averaging the kernel size.
* Corollary 5 charges the weighted sum of the individual selector errors. The accompanying finite information bound applies to a channel that sees the input. The selector must be sound on every input it selects.
* Proposition 6 supplies a single deterministic evaluator for all radii. Section 10 computes the signed correction to its fast-input count using the binary order of the field elements.
* The light-tail result in §8.3 has an additional, explicit tail condition. The main theorem uses the mean-load estimate. The recutting obstruction in §10 preserves the order of tests and the number of slots.
* The [formalization map](FORMALIZATION.md) separates the graph reduction from the remaining finite-field arguments. The proof of the full-range theorem and the exact slice bias use mathematics outside the formal development.

## Reproduction

With the baseline commit available locally, run `python -B -X utf8 scripts/compare_papers.py` from the repository root. Use `--baseline DIRECTORY` to point to the two preceding standalone TeX files when working from an archive. The optional `--anonymous FILE` compares the supplied text with the author-free rendering of the signed source. The comparison checks statement labels and numbers, proof boundaries, citations, formula counts and the unchanged companion. Mathematical validity is checked separately.
