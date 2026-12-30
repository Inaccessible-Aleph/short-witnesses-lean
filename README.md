# Short Witnesses and State Prediction in Boolean Branching Programs

Jiale Tang · Southern University of Science and Technology · 30 December 2026

| Paper | PDF | Standalone LaTeX |
| --- | --- | --- |
| Short Witnesses and State Prediction in Boolean Branching Programs | [32 pages](output/pdf/short-witnesses.pdf) | [main.tex](main.tex) |
| Bit-Test Coverage for the Beame–Jayram–Saks Quadratic | [9 pages](output/pdf/bjs-quadratic-coverage.pdf) | [bjs-quadratic-coverage.tex](bjs-quadratic-coverage.tex) |

[Statement comparison](COMPARISON.md) · [Formalization map](FORMALIZATION.md) · [Contribution record](PROVENANCE.md)

The main paper proves two bounds for one explicit Boolean quartic. For either target and every fixed K ≥ 1, an exact nondeterministic program needs exponential size if each positive has an accepting path with at most KN bit tests. In a polynomial-size program almost every positive requires superlinear time on every accepting path. On uniform inputs, prediction with constant advantage from polynomially many states requires Ω(N log N) adaptive bit queries.

[Section 1](output/pdf/short-witnesses.pdf#page=2) credits Xiao and Huang for the earlier read-once solution and explains its consequence for the length-N question. [Section 1.3](output/pdf/short-witnesses.pdf#page=4) distinguishes total tests from distinct reread coordinates and gives the parity example. [Table 1](output/pdf/short-witnesses.pdf#page=5) compares prediction guarantees. The companion studies partial coverage on legal encoded field inputs, with short errors measured at the same cutoff.

The proofs of Corollaries 3 and 4 conclude [§8.3](output/pdf/short-witnesses.pdf#page=22) and [§6.3](output/pdf/short-witnesses.pdf#page=13), respectively. [Section 9.4](output/pdf/short-witnesses.pdf#page=24) contains the checkout and reproduction instructions. [Appendix C.1](output/pdf/short-witnesses.pdf#page=29) uses the height notation from §9.2.

## Choose a proof development

| Command | Lean entry point | Modules | Indexed declarations | Graph applications | Dependency checks |
| --- | --- | ---: | ---: | ---: | ---: |
| `main` | [ShortWitnesses](lean/ShortWitnesses.lean) | 278 | [131](results/main/declarations.tsv) | 0 | 8 |
| `bjs` | [QuadraticCoverage](lean/QuadraticCoverage.lean) | 68 | [82](results/bjs/declarations.tsv) | [6](results/bjs/Applications.lean) | 13 |
| `all` | Both | 333 | 213 | 6 | 21 |

The two entry points share 13 modules. The module counts above cover the libraries. The quadratic and combined kernel reports count one additional object for the six proofs in `Applications.lean`, giving 69 and 334 objects respectively. Each index gives the section or proposition, the defining module and the fully qualified name of each result. [FORMALIZATION.md](FORMALIZATION.md) explains the mathematical scope, including the external inputs for the prime-interval results.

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

For each entry the driver checks the defining module, a digest of the Lean type including universe parameters, and the axioms. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. [KernelReplay.lean](scripts/KernelReplay.lean) replays project declarations against the upstream environment and checks selected proof dependencies. The quadratic and combined checks also compile six graph applications and compare [finite enumerations](results/bjs/finite_cases.py) with fixed counts.

## Verification record

The [record](evidence/summary.json) covers one build from an empty project directory using the pinned upstream libraries. Each check used only its own import closure. The [main](evidence/main.log), [quadratic](evidence/bjs.log) and [application](evidence/applications.log) transcripts list the types and axioms. Kernel replay reports are available for [main](evidence/kernel-main.log), [bjs](evidence/kernel-bjs.log) and [all](evidence/kernel-all.log).

## Reading the source

Start with the relevant declaration index. For example, [StrongModel](lean/StrongModel.lean) converts the historical ordinary read-once model, [ShortWitness](lean/ShortWitness.lean) gives the read-bound application, and [CutoffBounds](lean/CutoffBounds.lean) gives the finite counting bound. [QuarticPrediction](lean/QuarticPrediction.lean) and [StatePrediction](lean/StatePrediction.lean) address the prediction theorem. The two entry points contain imports only.

Run `pdflatex -no-shell-escape main.tex` three times to typeset the main article. The companion uses `bjs-quadratic-coverage.tex` and includes its own bibliography. The command `python -B -X utf8 scripts/anonymous.py` writes the unsigned main source to standard output. The public repository and its history identify the author.

Both papers describe the roles of OpenAI Codex (GPT-6.3 Astra) and Undermind in their AI disclosures. [SHA256SUMS](SHA256SUMS) lists the distributed files except the checksum list itself.
