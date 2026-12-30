# Short Witnesses and State Prediction in Boolean Branching Programs

Jiale Tang · Southern University of Science and Technology · 31 December 2026

| Paper | PDF | Standalone LaTeX |
| --- | --- | --- |
| Short Witnesses and State Prediction in Boolean Branching Programs | [32 pages](output/pdf/short-witnesses.pdf) | [main.tex](main.tex) |
| Bit-Test Coverage for the Beame–Jayram–Saks Quadratic | [10 pages](output/pdf/bjs-quadratic-coverage.pdf) | [bjs-quadratic-coverage.tex](bjs-quadratic-coverage.tex) |

[Statement comparison](COMPARISON.md) · [Formalization map](FORMALIZATION.md) · [Contribution record](PROVENANCE.md)

## Results

[Theorem 1](output/pdf/short-witnesses.pdf#page=2) charges both successes and errors by **the same deadline**. For either fiber of the quartic, let a program with at most $2^S$ vertices cover $2^{N-d}$ positives with at most $2^{(1-\eta)N}$ errors by time $T$, for fixed $\eta>0$. With $R=N/(S+d+2)$ tending to infinity, it requires

$$T=\Omega\left(N\frac{\sqrt{\ln\ln R}}{\ln\ln\ln R}\right).$$

Any fixed linear test budget forces $S+d=\Omega(N)$. [Corollary 3](output/pdf/short-witnesses.pdf#page=3) gives the exceptional fraction for early positives. [Section 1.3](output/pdf/short-witnesses.pdf#page=4) discusses Xiao and Huang’s earlier solution to the two Jukna problems and the SCPmath working paper on distinct rereads.

[Theorem 2](output/pdf/short-witnesses.pdf#page=3) bounds the best prediction from the final state under uniform inputs. Polynomial size and constant advantage require $\Omega(N\log N)$ adaptive queries, even with an independent seed known to the observer. [Table 1](output/pdf/short-witnesses.pdf#page=5) distinguishes the accuracy guarantees. The [fixed-advantage proof](output/pdf/short-witnesses.pdf#page=10) uses no sample of addresses.

The [companion](output/pdf/bjs-quadratic-coverage.pdf#page=1) treats promises on legal field vectors. All short certificates share one set of exceptional negatives. The [Sylvester argument](output/pdf/bjs-quadratic-coverage.pdf#page=4) bounds the charge above volume $q2^n$ by $(2+2/(3\sqrt n))E$ for the original short-error count $E$. The [exact criterion](output/pdf/bjs-quadratic-coverage.pdf#page=9) connects minimum witness sets of codewords to directions on which the quadratic vanishes.

## Choose a proof development

| Command | Lean entry point | Modules | Indexed declarations | Graph applications | Dependency checks |
| --- | --- | ---: | ---: | ---: | ---: |
| `main` | [ShortWitnesses](lean/ShortWitnesses.lean) | 278 | [132](results/main/declarations.tsv) | 0 | 11 |
| `bjs` | [QuadraticCoverage](lean/QuadraticCoverage.lean) | 70 | [94](results/bjs/declarations.tsv) | [9](results/bjs/Applications.lean) | 17 |
| `all` | Both | 335 | 226 | 9 | 28 |

The two entry points share 13 modules. The module counts above cover the libraries. The quadratic and combined kernel reports count one additional object for the nine proofs in `Applications.lean`, giving 71 and 336 objects respectively. Each index gives the section or proposition, the defining module and the fully qualified name of each result. [FORMALIZATION.md](FORMALIZATION.md) explains the mathematical scope, including the external inputs for the prime-interval results.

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

For each entry the driver checks the defining module, a digest of the Lean type including universe parameters, and the axioms. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. [KernelReplay.lean](scripts/KernelReplay.lean) replays project declarations against the upstream environment and checks selected proof dependencies. The quadratic and combined checks also compile nine graph results and compare [finite enumerations](results/bjs/finite_cases.py) with fixed counts.

## Verification record

The [record](evidence/summary.json) covers one build starting with zero project objects using the pinned upstream libraries. All nine graph statements are compiled in a separate empty directory. The quadratic development also has a standalone build. The [main](evidence/main.log), [quadratic](evidence/bjs.log) and [application](evidence/applications.log) transcripts list the types and axioms. Kernel replay reports are available for [main](evidence/kernel-main.log), [bjs](evidence/kernel-bjs.log) and [all](evidence/kernel-all.log).

## Reading the source

The direct [linear-budget proof](lean/WitnessLowerBound.lean) makes the common cutoff explicit. For example, [StrongModel](lean/StrongModel.lean) converts the historical ordinary read-once model, [ShortWitness](lean/ShortWitness.lean) gives the read-bound application, and [CutoffBounds](lean/CutoffBounds.lean) gives the finite counting bound. [QuarticPrediction](lean/QuarticPrediction.lean) and [StatePrediction](lean/StatePrediction.lean) address the prediction theorem. The two entry points contain imports only.

Run `pdflatex -no-shell-escape main.tex` three times to typeset the main article. The companion uses `bjs-quadratic-coverage.tex` and includes its own bibliography. The command `python -B -X utf8 scripts/anonymous.py` writes the unsigned main source to standard output. The public repository and its history identify the author.

Both papers describe the roles of OpenAI Codex (GPT-6.3 Astra) and Undermind in their AI disclosures. [SHA256SUMS](SHA256SUMS) lists the distributed files except the checksum list itself.
