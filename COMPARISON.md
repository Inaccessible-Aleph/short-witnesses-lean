# Changes to the main result

The [baseline](https://github.com/Inaccessible-Aleph/short-witnesses-lean/tree/abd297cce978c90e59df3da7561b20be50396b46) and [current article](main.tex) use the same quartic, coordinate ordering, test cost and error deadline. Write $G=\ln R_D$.

| Item | Baseline | Current scope |
| --- | --- | --- |
| Theorem 1 | $\Omega(N\sqrt G)$ | Parts (i) and (ii) retain this result. Part (iii) gives $\Omega_\varepsilon(NG^{2/3}/(\ln G)^{2/3+\varepsilon})$ for every fixed positive $\varepsilon$. |
| Lemma 4 | Three returns at a cost proportional to $K^2$ | Section 4.2 isolates the cost $P$. Section 8 proves the first choice of $P$ directly. The [technical appendix](entropy.tex) gives the second. |
| Corollary 3 | Exceptional fraction for a family | Same statement. Lean now proves the family version over the full error range at the two-color cutoff. |
| Proposition 8 | Absent | Low mutual information suffices to fix a light restriction. An addressing example shows why average load and common endpoints alone do not suffice. The example omits the target and error conditions. |
| State prediction and selection | Theorem 2 and Corollaries 4–5 | Unchanged statements and proof environments. |
| Quadratic companion | Seven numbered statements | Unchanged article and proof sources. |

The [comparison record](evidence/comparison.json) covers 23 numbered statements and 21 proof environments in the main paper and seven of each in the companion. Two existing main statements and two existing proof environments change. One statement and its proof are new. The script compares labels, citations and bibliography entries and checks the technical appendix for cross-references and key estimates. Some arguments appear outside proof environments. A text comparison cannot certify their mathematics. The [formalization map](FORMALIZATION.md) records the separate limits of the Lean results.

Run `python -B -X utf8 scripts/compare_papers.py` with the baseline commit available, or supply `--baseline PATH` pointing to the earlier sources. Use `--anonymous PATH/main.tex` to check both unsigned manuscripts in the same directory. Use `--json` to print the comparison record.
