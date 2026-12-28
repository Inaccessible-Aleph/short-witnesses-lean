# Short Witnesses and State Prediction in Boolean Branching Programs

Jiale Tang · Southern University of Science and Technology

[Read the paper](output/pdf/short-witnesses-revised.pdf) · [LaTeX source](short-witnesses-revised.tex) · [Formalization map](FORMALIZATION.md) · [Revision notes](REVISION.md) · [Contribution record](PROVENANCE.md)

This 43-page full version proves two bounds for a single explicit Boolean quartic. For either target and every fixed K ≥ 1, an exact nondeterministic program needs exponential size if each positive has even one accepting path of at most KN bit tests. The time bound also controls the fraction of positives with a short path. On uniform inputs, prediction with constant advantage from polynomially many states requires Ω(N log N) adaptive bit queries.

[Section 1](output/pdf/short-witnesses-revised.pdf#page=2) credits Xiao and Huang for the earlier Boolean read-once result and explains its consequence for the length-N problem. [The comparison](output/pdf/short-witnesses-revised.pdf#page=4) distinguishes total tests from distinct reread coordinates and gives a parity counterexample. The comparison is a written argument. The proof sources, indexed statements, dependency lock and verification transcripts are unchanged from the preceding edition. This revision did not rerun Lean.

Appendix A.4 studies the Beame–Jayram–Saks quadratic on legal field inputs. The distribution contains no compiled project objects.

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
2. [Six applications](validation/Applications.lean) import the completed root in a fresh directory. Each has its own type and axiom check. Their common graph-level statements cover Propositions 7 and 9–12.
3. [A separate Lean diagnostic](validation/KernelAudit.lean) starts from upstream imports and replays safe nonpartial declarations in all 331 proof objects. It traverses the axiom closure of the theorem roots and tests 21 dependency chains. Allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The diagnostic uses the Lean object reader outside the proof graph.
4. [Finite enumeration](validation/exact_test.py) must end the full check with **PASS finite enumeration and threshold regression**.

To audit an existing successful core build, use `python -B -X utf8 validation/audit.py --objects objects --packages /path/to/.lake/packages`. This skips the core build. For a new build always use the first or second command. The archived run used `--packages` with an initially empty project search path. The two stages were run separately, with the core output supplied to the audit.

## Inspect the evidence

* [Core log](validation/full.log), [source digests and counts](validation/verified.json), [core statements](validation/statements.log), [applications](validation/applications.log), [kernel replay](validation/kernel.log) and [small examples](validation/exact-test.json).
* [Core type digests](lean/types.sha256) and [application type digests](validation/applications.sha256) hash the JSON-quoted Lean representation of the universe parameters and type. These detect a changed declaration under an existing name. They depend on the Lean version and may change under generated binder renaming. They cannot by themselves detect changes hidden behind a definition.
* [SHA256SUMS](SHA256SUMS) covers distributed files except the manifest itself. On systems with GNU coreutils, use `sha256sum -c SHA256SUMS` from the root before building.
* [FORMALIZATION.md](FORMALIZATION.md) states the scope of each claim. The short-interval assertions in analytic number theory are explicit inputs. The main Boolean results, finite charges and exact isolation criterion are independent of them.

To typeset the standalone source, run `pdflatex -no-shell-escape short-witnesses-revised.tex` three times. All bibliography entries are embedded. The signed preprint is dated December 28, 2026. The [single TeX file](short-witnesses-revised.tex) contains the complete paper, including its references. Section 9 links back to this repository.
