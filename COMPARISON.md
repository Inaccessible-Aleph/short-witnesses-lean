# Changes to the two papers

This comparison uses [commit 488cb338](https://github.com/Inaccessible-Aleph/short-witnesses-lean/tree/488cb338a72dc97a3b8b774eb816dc12b17e7f13). The [source comparison](evidence/comparison.json) records the positions and digests of the numbered statements and proofs. The [Lean guide](FORMALIZATION.md) explains the mathematical scope of verification.

## Short witnesses and state prediction

* **Theorem 1.** The multiplier √(ln ln R)/ln ln ln R becomes (ln R)^(1/4)/ln ln R for the same quartic, either target and the same set of admissible graphs. The same deadline bounds one witness per covered positive and counts distinct negative inputs. Long witnesses for other inputs do not enter the hypotheses.
* **Corollary 3.** At the new time scale the denominator in the tail exponent is exp(a(N)). The two probability bounds use different denominators for the sample space. With polynomial size, choosing γ = (1+α)/2 works for each fixed 0 < α < 1. The constant for the resulting time bound can depend on α.
* **Lemmas 6–8.** Price an unpredictable literal relative to its entropy. Maximize weighted entropy over log retention density at each step and control the marginal gap at the maximum. A generating function then selects a distance with logarithmic loss per changed coordinate. One set of blue segments works throughout the distance sum. The earlier finite grid argument remains available in Lean.
* **Prediction.** Proposition 3 now computes the missing mass using a single exceptional event. Recoloring preserves the three block totals, so the normalization is determined before the local tests. Theorem 2, Proposition 2 and the precision comparison with [Kernel R](https://doi.org/10.5281/zenodo.25227544) have unchanged statements.

## Bit-test coverage

The seven numbered statements retain their hypotheses and conclusions. Two additions outside their statement environments are indexed separately.

* [Section 5](output/pdf/bjs-quadratic-coverage.pdf#page=10) intersects the error construction with the greatest-prime estimate. Assuming the left prime-interval input, the optimum has exponent η whenever 0 < η ≤ min{δ,(1−δ)/θ}. The arbitrary-slack statement includes equality in both comparisons. The zero-error problem in the strict separation range remains open.
* [Section 1](output/pdf/bjs-quadratic-coverage.pdf#page=3) and Proposition 5 give exact graph optima of 0 and 17 for two labelings of the same five words. The cost distribution alone loses the location of the cheapest field element. The example lies below the threshold in Theorem 1.

The earlier weighted Sylvester coefficient and the codebook volume bounds are retained. Neither of the new deductions changes the list of external results used by the papers.

## Reproducing the source comparison

In a checkout containing the preceding commit, run

```sh
python -B -X utf8 scripts/compare_papers.py
```

For a source archive, pass `--baseline PATH` with the directory containing the two previous TeX files. The optional flag `--anonymous PATH` compares the supplied main manuscript with the anonymous rendering. Use `--json` to reproduce the detailed record. This checks source changes, labels, citations and references. Mathematical correctness is addressed separately by the proofs and the kernel checks.
