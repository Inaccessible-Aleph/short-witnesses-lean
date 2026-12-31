# Changes since the fourth-root time bound

The [previous text](https://github.com/Inaccessible-Aleph/short-witnesses-lean/tree/db5b72ed5b1fe9b854e32fea35fc74f580215c9e) appeared with both articles in the same repository. The [source comparison](evidence/comparison.json) gives the digest and position of each statement and proof. The [formalization guide](FORMALIZATION.md) describes the correspondence with Lean.

## Short witnesses and state prediction

The new [36-page article](output/pdf/short-witnesses.pdf) strengthens Theorem 1 from a multiplier of $(\ln R)^{1/4}/\ln\ln R$ to $\sqrt{\ln R}/\ln\ln R$. The polynomial, targets, graph size, quantifiers on the covered positives and bound on distinct erroneous inputs by the same deadline are unchanged. The threshold can depend on the error exponent. Corollary 3 gives both the joint and conditional early fractions at the new cutoff. Its path statement concerns every accepting path outside the exceptional set for that graph.

### Why the loss decreases

The earlier proof controlled the cost of a common symbol by bounding the information in its rare complement. As entropy fell, the permissible tilt shrank with the total loss. Lemma 7 instead couples the costs of the same symbol under neighboring reports. The cost remaining at the last level is proportional to its unfavorable likelihood.

Lemma 8 uses one independent batch throughout a doubling of disclosure time. All intermediate observations use that batch. Discarding it at the end returns to ordinary entropy, so the next doubling can use a different channel. Lemma 9 schedules the tolerances from the two ends of the interval. Both the loss and the required width in log density are then quadratic in the product of load and time. A bound on the mean certificate load in the chosen class suffices.

Lemma 6 uses a single set of blue labels for the whole distance sum and the first adequate spacing in the rank estimate. The new finite scales put $\ln R=O(H^2\ln^2(2H))$. Section 8.3 inverts this inequality after applying the deadline filter to the original graph.

Theorem 2 on prediction is unchanged. The paper adds a comparison with padded epoch coloring. The earlier log-density derivative and gap estimates remain available for the direct linear-budget proof.

## Source and proof checks

* The main article has 23 numbered statements. Four existing statements change, namely Theorem 1, Corollary 3 and Lemmas 6 and 9 in the new numbering. Lemmas 7 and 8 are new. The other 17 statements retain their source text. The comparison records wording changes in proof bodies as well as mathematical changes.
* All 155 earlier main entries keep their names and type fingerprints. The 41 additional entries bring the main index to 196 declarations. The 18 new source modules include the equal-marginal estimates and the overhead for a layer index.
* The [12-page companion paper](output/pdf/bjs-quadratic-coverage.pdf), its source, and its proof modules are unchanged. The combined validation still covers its seven statements, 126 indexed declarations and twelve concrete graph applications.

Run the comparison from a checkout that contains the preceding commit.

```sh
python -B -X utf8 scripts/compare_papers.py --json
```

For a source archive, supply `--baseline PATH` with the two preceding TeX files. The option `--anonymous FILE` also checks the anonymous main source against the transformation in [anonymous.py](scripts/anonymous.py). The script checks numbering, labels, references and bibliographies. The formula counts are multiset intersections of source expressions. Mathematical equivalence requires reading the statements and proofs.
