# Changes since the first square-root time bound

The [preceding version](https://github.com/Inaccessible-Aleph/short-witnesses-lean/tree/0ac07f3e6c058afa467ac56a3dcb02d25afb5819) is the baseline for [the source comparison](evidence/comparison.json).

## Main paper

* Both main theorems retain their statements. In particular, Theorem 1 still charges distinct negative inputs by the same deadline and requires only one timely witness for each covered positive.
* Corollary 3 has four times the earlier cutoff. Its joint and conditional exponents stay the same. The nine-row construction now has a direct statement for every diverging choice of scale.
* Corollary 5 gives a finite and an asymptotic bound for weighted selection. Ordinary and fractional covers are special cases. Weight at least one is required only on average. Selector time and witness time are distinct. Section 6.3 proves the transfer using an observer that abstains on unselected inputs.
* The small-advantage comparison includes the five-factor product. Proposition 2 spells out the bound on real readouts. Proposition 3 states the same sample guarantee more directly.
* Section 8.3 shows how the surplus charges sum in both directions and where to average the current report. It separates the single-step estimate, the doubling schedule and the inversion.
* Section 10 gives a pointwise prefix argument for oscillating budgets. Proposition 7 bounds entropy under active flips. The equality example has separate clocks for the two signs and positive entropy after the report. The local coefficient does not establish optimality of the general time exponent.

## Formalization

The [stable index](results/main/declarations.tsv) preserves the first 196 names, with one changed type at entry 195. The cutoff also enters definitions used by other declarations, so matching type digests alone do not certify unchanged meanings. The [guide](FORMALIZATION.md) identifies the revised definitions and the proof dependencies. The two filtered tables separate older estimates from current results. The quadratic paper, its Lean sources and its application statements are unchanged.

## Reproduction

With the baseline commit available locally, run `python -B -X utf8 scripts/compare_papers.py` from the repository root. Use `--baseline DIRECTORY` to point to the two preceding standalone TeX files when working from an archive. The optional `--anonymous FILE` compares the supplied text with the author-free rendering of the signed source. The comparison checks statement labels and numbers, proof boundaries, citations, formula counts and the unchanged companion. Mathematical validity is checked separately.
