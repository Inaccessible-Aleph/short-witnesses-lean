# Short Witnesses and State Prediction in Boolean Branching Programs

Jiale Tang · Southern University of Science and Technology · 30 December 2026

| Paper | PDF | Standalone LaTeX |
| --- | --- | --- |
| Short Witnesses and State Prediction in Boolean Branching Programs | [32 pages](output/pdf/short-witnesses-revised.pdf) | [main.tex](main.tex) |
| Bit-Test Coverage for the Beame–Jayram–Saks Quadratic | [9 pages](output/pdf/bjs-quadratic-coverage.pdf) | [bjs-quadratic-coverage.tex](bjs-quadratic-coverage.tex) |

[Mathematical audit](MATHEMATICAL-AUDIT.md) · [Formalization map](FORMALIZATION.md) · [Revision notes](REVISION.md) · [Contribution record](PROVENANCE.md)

The main paper proves two bounds for one explicit Boolean quartic. For either target and every fixed K ≥ 1, an exact nondeterministic program needs exponential size if each positive has an accepting path with at most KN bit tests. In a polynomial-size program almost every positive requires superlinear time on every accepting path. On uniform inputs, prediction with constant advantage from polynomially many states requires Ω(N log N) adaptive bit queries.

[Section 1](output/pdf/short-witnesses-revised.pdf#page=2) credits Xiao and Huang for the earlier read-once solution and explains its consequence for the length-N question. [Section 1.3](output/pdf/short-witnesses-revised.pdf#page=4) distinguishes total tests from distinct reread coordinates and gives the parity example. [Table 1](output/pdf/short-witnesses-revised.pdf#page=5) compares prediction guarantees. The companion studies partial coverage on legal encoded field inputs, with short errors measured at the same cutoff.

The proofs of Corollaries 3 and 4 conclude [§8.3](output/pdf/short-witnesses-revised.pdf#page=22) and [§6.3](output/pdf/short-witnesses-revised.pdf#page=13), respectively. [Section 9.4](output/pdf/short-witnesses-revised.pdf#page=24) contains the checkout and reproduction instructions. [Appendix C.1](output/pdf/short-witnesses-revised.pdf#page=29) uses the height notation from §9.2.

The papers share one Lean development. The [paper index](editorial/statement-map.tsv) assigns 131 of the 213 indexed declarations to the main paper and 82 to the companion. Six further applications concern the companion. The sources, toolchain, type digests and historical logs are byte-identical to the signed 43-page edition. No Lean build was run for this editorial revision. The distribution contains no compiled project objects.

## Read or typeset the revision

Run `pdflatex -no-shell-escape main.tex` three times, and do the same with `bjs-quadratic-coverage.tex`. Each paper includes its references. The previous file name `short-witnesses-revised.tex` now loads `main.tex` for compatibility.

Run `python -B -X utf8 editorial/paper_audit.py` from a clone with the original commit in its history. The [audit](MATHEMATICAL-AUDIT.md) gives the shallow-clone option and explains the checks. The command `python -B -X utf8 editorial/make_anonymous.py` writes the main paper's review source to standard output. Redirect the output to a UTF-8 file and compile it separately. The repository and its history identify the author.

## Reproduce the full check

Use Python 3.10 or newer, Git and elan with Lake. Run from the repository root, preferably on a short local path on Windows. Allow space for the upstream Mathlib cache. A single command runs the core build, application tests, kernel replay and finite enumeration.

```sh
python -B -X utf8 validation/audit.py --fetch --jobs 2
```

The driver selects [Lean 4.34.1](lean/lean-toolchain) and obtains the upstream cache for the modules used by the paper. [The Lake lock](lean/lake-manifest.json) pins Mathlib to `d13f23b723b8a846827a245b89c10fc7d3f11612`. With an existing checkout of the locked upstream packages and their compiled libraries, replace `--fetch` by `--packages` and supply the actual parent of those packages. For instance, the following command retains the new project objects and separate logs.

```sh
python -B -X utf8 validation/audit.py --packages /path/to/.lake/packages --jobs 2 --build-dir objects --log-dir logs
```

Use a new path for `--build-dir`. Omit it to build in a fresh temporary directory. Use `--lean` for an explicit executable and a smaller worker count if memory is tight. The pinned upstream Git revisions are checked. Upstream libraries and their cache are trusted inputs. Existing project objects are excluded from a new build.

### What to expect

1. [The core verifier](lean/verify.py) checks that all 330 local proof modules are reachable from [Paper.lean](lean/Paper.lean), compiles them and checks [213 selected statements](lean/results.tsv). The last line of this stage reports **330 modules, 213 declarations, 213 axiom checks, 213 matching types**.
2. [Six applications](validation/Applications.lean) import the completed root in a fresh directory. Each has its own type and axiom check. Their graph-level statements cover companion Propositions 1 and 3–6.
3. [A separate Lean diagnostic](validation/KernelAudit.lean) starts from upstream imports and replays safe nonpartial declarations in all 331 proof objects. It traverses the axiom closure of the theorem roots and tests 21 dependency chains. Allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The diagnostic uses the Lean object reader outside the proof graph.
4. [Finite enumeration](validation/exact_test.py) must end the full check with **PASS finite enumeration and threshold regression**.

To audit an existing successful core build, use `python -B -X utf8 validation/audit.py --objects objects --packages /path/to/.lake/packages`. This skips the core build. For a new build always use the first or second command. The archived run used `--packages` with an initially empty project search path. The two stages were run separately, with the core output supplied to the audit.

## Inspect the evidence

* [Core log](validation/full.log), [source digests and counts](validation/verified.json), [core statements](validation/statements.log), [applications](validation/applications.log), [kernel replay](validation/kernel.log) and [small examples](validation/exact-test.json).
* [Core type digests](lean/types.sha256) and [application type digests](validation/applications.sha256) hash the JSON-quoted Lean representation of the universe parameters and type. These detect a changed declaration under an existing name. They depend on the Lean version and may change under generated binder renaming. They cannot by themselves detect changes hidden behind a definition.
* [SHA256SUMS](SHA256SUMS) covers distributed files except the manifest itself. On systems with GNU coreutils, use `sha256sum -c SHA256SUMS` from the root before building.
* [FORMALIZATION.md](FORMALIZATION.md) states the scope of each claim. The short-interval assertions in analytic number theory are explicit inputs. The main Boolean results, finite charges and exact isolation criterion are independent of them.
