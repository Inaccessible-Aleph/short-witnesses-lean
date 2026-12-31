# Short Witnesses and State Prediction in Boolean Branching Programs

Jiale Tang · Southern University of Science and Technology · 31 December 2026

| Paper | PDF | Standalone LaTeX |
| --- | --- | --- |
| Short Witnesses and State Prediction in Boolean Branching Programs | [36 pages](output/pdf/short-witnesses.pdf) | [main.tex](main.tex) |
| Bit-Test Coverage for the Beame–Jayram–Saks Quadratic | [12 pages](output/pdf/bjs-quadratic-coverage.pdf) | [bjs-quadratic-coverage.tex](bjs-quadratic-coverage.tex) |

[Statement comparison](COMPARISON.md) · [Formalization map](FORMALIZATION.md) · [Contribution record](PROVENANCE.md)

## Results

[Theorem 1](output/pdf/short-witnesses.pdf#page=2) charges both successes and errors by **the same deadline**. For either fiber of the quartic, let a program with at most $2^S$ vertices cover $2^{N-d}$ positives with at most $2^{(1-\eta)N}$ errors by time $T$, for fixed $\eta>0$. With $R=N/(S+d+2)$ tending to infinity, it requires

$$T=\Omega\left(N\frac{\sqrt{\ln R}}{\ln\ln R}\right).$$

[The Lean statement of Theorem 1](lean/SquareRootTime.lean) is `WitnessTimeBounds.protectedDeadline` (row 193 in the [main index](results/main/declarations.tsv)). The deadline counts bit tests with repetitions. Only distinct negative inputs with a timely witness count towards the error budget. A single batch of noisy reports controls the relative charge on each doubling interval. The [propagation lemma](lean/EntropyPropagation.lean) requires only the average load on the active coordinates. The proof recovers this premise from the original total certificate bound on each input of the fixed endpoint class.

Any fixed linear test budget forces $S+d=\Omega(N)$. [Corollary 3](output/pdf/short-witnesses.pdf#page=3) gives the exceptional fraction for early positives. In a polynomial-size exact graph, for each fixed $0<\alpha<1$, all but a $2^{-N^\alpha}$ fraction of positives require $\Omega_\alpha(N\sqrt{\ln N}/\ln\ln N)$ tests on every accepting path. [Section 1.3](output/pdf/short-witnesses.pdf#page=4) discusses Xiao and Huang’s earlier solution to the two Jukna problems and the SCPmath working paper on distinct rereads.

[Theorem 2](output/pdf/short-witnesses.pdf#page=3) bounds prediction from the final state on uniform inputs. The same polynomial has degree four in all its input variables and supports both results. [Kernel R](https://doi.org/10.5281/zenodo.25227544) obtained a logarithmic time–space bound on a different explicit family. [Table 1 and its discussion](output/pdf/short-witnesses.pdf#page=5) derive the small-advantage consequence of that preprint and explain the overlap in methods. [Proposition 2](output/pdf/short-witnesses.pdf#page=12) specifies the advantage required for the proof without a visit table.

[Theorem 1 of the companion](output/pdf/bjs-quadratic-coverage.pdf#page=2) estimates optimal zero-error coverage from the costs of isolating individual words in a fixed common injective code. At logarithmic word length the log-count gap is $O(\log^2 n)$ above the stated threshold and $O_\varepsilon(\log n)$ with constant fractional slack. There is no graph size constraint. [Proposition 1](output/pdf/bjs-quadratic-coverage.pdf#page=4) allows collisions and charges the part above volume $q2^n$ at most $(7/4+2/(3\sqrt n))E$, where $E$ counts all distinct false positives by the same deadline. [Proposition 5](output/pdf/bjs-quadratic-coverage.pdf#page=11) gives the exact soundness criterion. [Two codes with the same cost distribution](output/pdf/bjs-quadratic-coverage.pdf#page=3) have exact optima 0 and 17 at three tests. For ordinary binary digits at the greatest prime in $(n,2n)$ the [optimal coverage exponent](output/pdf/bjs-quadratic-coverage.pdf#page=10) is $\eta$ throughout $0<\eta\le\min\{\delta,(1-\delta)/\theta\}$ under the stated prime-interval hypothesis.

## Choose a proof development

| Command | Lean entry point | Modules | Indexed declarations | Graph applications | Dependency checks |
| --- | --- | ---: | ---: | ---: | ---: |
| `main` | [ProtectedCoverage](lean/ProtectedCoverage.lean) | 310 | [196](results/main/declarations.tsv) | 0 | 21 |
| `bjs` | [BinaryExtremes](lean/BinaryExtremes.lean) | 80 | [126](results/bjs/declarations.tsv) | [12](results/bjs/Applications.lean) | 25 |
| `all` | Both | 377 | 322 | 12 | 46 |

The two entry points share 13 modules. The module counts above cover the libraries. The quadratic and combined kernel reports count one additional object for the twelve proofs in `Applications.lean`, giving 81 and 378 objects respectively. Each index gives the section or proposition, the defining module and the fully qualified name of each result. [FORMALIZATION.md](FORMALIZATION.md) explains the mathematical scope, including the external inputs for the prime-interval results.

## Reproduce the proofs

Use Git, Python 3.10 or later, and elan with Lake. On Windows use a short checkout path. From a new shell run

```sh
git clone --branch short-witnesses --single-branch https://github.com/Inaccessible-Aleph/short-witnesses-lean.git
cd short-witnesses-lean
python -B -X utf8 scripts/verify.py main --fetch
```

For the quadratic paper alone or the combined development, run the appropriate command from that same repository root.

```sh
python -B -X utf8 scripts/verify.py bjs --fetch
python -B -X utf8 scripts/verify.py all --fetch
```

The [driver](scripts/verify.py) selects [Lean 4.34.1](lean/lean-toolchain) and obtains the upstream libraries for the selected imports. The [Lake manifest](lean/lake-manifest.json) pins Mathlib to `d13f23b723b8a846827a245b89c10fc7d3f11612`. If the nine locked upstream packages are already checked out with their compiled libraries, replace `--fetch` with `--packages /path/to/.lake/packages`.

* Run `python -B -X utf8 scripts/verify.py main --list` to inspect the local import closure without compiling. The other two commands accept the same option.
* Each normal run starts with an empty project object directory and defaults to two parallel processes. Use `--jobs 1` on a machine with limited memory. Use `--log-dir reports` to save the type and axiom transcripts, kernel output and a summary.
* To keep a fresh build, pass `--build-dir PATH` with a new directory. A later `--objects PATH` run rechecks that same scope, including source and object hashes. This option requires a completed build and cannot be combined with `--fetch`.

For each entry the driver checks the defining module, a digest of the Lean type including universe parameters, and the axioms. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. [KernelReplay.lean](scripts/KernelReplay.lean) replays project declarations against the upstream environment and checks selected proof dependencies. The quadratic and combined checks also compile twelve graph results and compare [finite enumerations](results/bjs/finite_cases.py) with fixed counts.

## Verification record

The [record](evidence/summary.json) covers a clean source build using the pinned upstream libraries. The build started with zero project objects. We compiled the 359 unchanged modules first and the 18 additions against that output in a second empty directory. The source and object fingerprints were checked before combining the disjoint sets. A fresh checkout runs the same import graph in one invocation. All twelve graph statements compiled separately. The standalone replays use the corresponding import closures of that build. The summary distinguishes a fresh build from a subsequent `--objects` check. The [main](evidence/main.log), [quadratic](evidence/bjs.log) and [application](evidence/applications.log) transcripts list the types and axioms. Kernel replay reports are available for [main](evidence/kernel-main.log), [bjs](evidence/kernel-bjs.log) and [all](evidence/kernel-all.log).

## Reading the source

The direct [linear-budget proof](lean/WitnessLowerBound.lean) makes the common cutoff explicit. For example, [StrongModel](lean/StrongModel.lean) converts the historical ordinary read-once model, [ShortWitness](lean/ShortWitness.lean) gives the read-bound application, and [CutoffBounds](lean/CutoffBounds.lean) gives the finite counting bound. [QuarticPrediction](lean/QuarticPrediction.lean) and [StatePrediction](lean/StatePrediction.lean) address the prediction theorem. [SquareRootTime](lean/SquareRootTime.lean) gives Theorem 1. Its proof uses [EntropyPropagation](lean/EntropyPropagation.lean), [LogDistance](lean/LogDistance.lean) and [ProtectedExtraction](lean/ProtectedExtraction.lean). [ProtectedCoverage](lean/ProtectedCoverage.lean) gives the two fractions in Corollary 3 and its every-path conclusion. [BinaryExtremes](lean/BinaryExtremes.lean) contains the two additional results for the companion.

Run `pdflatex -no-shell-escape main.tex` three times to typeset the main article. The companion uses `bjs-quadratic-coverage.tex` and includes its own bibliography. The command `python -B -X utf8 scripts/anonymous.py` writes the unsigned main source to standard output. The public repository and its history identify the author.

Both papers describe the roles of OpenAI Codex (GPT-6.3 Astra) and Undermind in their AI disclosures. [SHA256SUMS](SHA256SUMS) lists the distributed files except the checksum list itself.
