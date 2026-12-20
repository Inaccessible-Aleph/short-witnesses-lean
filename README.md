# Short Witnesses and State Prediction in Boolean Branching Programs

[Revised full paper (PDF)](output/pdf/short-witnesses-revised.pdf) · [LaTeX source](short-witnesses-revised.tex) · [Revision notes and prior work](REVISION.md) · [Lean coverage](FORMALIZATION.md) · [Matrix attribution](PROVENANCE.md) · [Checksums](SHA256SUMS)

The paper gives two lower bounds for one explicit Boolean quartic. One concerns shortest compatible witnesses in nondeterministic graphs. The other concerns prediction from the state of an adaptive program on a uniform input.

* **Corollary 2.** Write R = N/(S+d+2), where S bounds log₂ of the number of vertices and d is the deficit of a nonempty set of positives with witnesses of at most T bit tests. For each fixed η > 0, at most 2^((1−η)N) negatives may have such a witness. Then T ≥ N(ln ln R)^(1/200)/2^21 once R exceeds a threshold depending only on η.
* **Corollary 3.** For each fixed 0 < α < 1, in any exact program with polynomially many vertices, less than a 2^(−N^α) fraction of the positives have a witness shorter than N(ln ln N)^(1/200)/2^22, for all sufficiently large N. The bound holds separately for both signs. The paper also bounds early acceptance under a short-error budget.

[Source repository](https://github.com/Inaccessible-Aleph/short-witnesses-lean) · [Full run](validation/environment.json) · [Base output](validation/full.log) · [Clock and simulation output](validation/stronger.log) · [Additional model checks](FORMALIZATION.md#model-and-statement-checks)

The source repository is private. A recipient of the complete archive can run the checks using the public toolchain and dependency downloads. The regular PDF includes a repository link. Defining `\AnonymousReview` before loading the TeX suppresses that link in the PDF only. For double-anonymous review use a separately screened source package and omit identifying metadata and historical records.

## Reading guide

| Question | Where to look |
| --- | --- |
| Which paths and which error guarantees are covered? | Section 1, Theorems 1–2 and Table 1 |
| Can the time limit vary while long false positives are ignored? | Corollary 2, [double-logarithmic time](stronger/DoubleLog.lean), [finite clock bound](stronger/ClockCube.lean), [fixed K](corollaries/ShortOnly.lean) |
| How many positives can have a fast witness? | Corollary 3 and §9.3, [absolute count and conditional fraction](stronger/EarlyPowers.lean), [earlier review checks](stronger/TimeAudit.lean) |
| Why does a subexponential absolute error budget fail? | Proposition 5, [prefix construction](corollaries/PrefixFailure.lean) and [explicit rate](corollaries/Explicit.lean) |
| What does the earlier symbol lower bound imply for bits? | §1.3 compares [Beame, Jayram and Saks, Theorem 6 and Corollary 7](https://homes.cs.washington.edu/~beame/papers/branch.pdf#page=11) in binary encoding length. See the [simulation](stronger/SymbolConversion.lean). |
| How do the two proofs exploit the quartic? | Sections 2–3 |
| How can an input with many witnesses be handled? | Sections 4 and 8 |
| How does the total budget suffice in Lemma 4? | Sections 8.2, 9.5 and 9.6 and [the proof map](FORMALIZATION.md#lemma-4-from-the-total-budget) |
| What can be proved with no sampled addresses? | Section 5, Proposition 2 |
| Why sample and compress visits? | Section 6, Propositions 3–4 |
| Why is conditioning on a successful record unnecessary? | Sections 5.2, 7 and 9.7, [the two tests](checks/Events.lean) |
| Where is the read-bounded Hölder inequality used? | Appendix A.2, [product laws and the coloring tail](FORMALIZATION.md#the-product-inequality-and-the-coloring-tail) |
| What does the polynomial running time count? | Section 9.8 and [the computation model](FORMALIZATION.md#turing-machine-and-field-operation-counts) |
| Which results are inherited from the matrix draft? | Section 1.3, Appendices A.1 and A.3, [version fingerprints](PROVENANCE.md) |
| Which quantifiers are checked for the ordinary strong model? | Corollary 1(iii), Section 9.2 and [the simulation](checks/RefereeOrdinary.lean) |
| Which results have Lean proofs? | Section 9 and the verification instructions below |

## Build the paper

The single source embeds its bibliography. The author and affiliation fields are intentionally blank. The macros `\PaperAuthors` and `\PaperAffiliations` are in the preamble. Use pdfLaTeX for the distributed pagination. From the repository root run the following command three times to resolve links and references.

```text
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=output/pdf short-witnesses-revised.tex
```

The distributed PDF includes the front page and the references. Its checksum identifies the supplied build. A local rebuild may have different creation metadata.

## Reproduce the Lean checks

For an independent run, use a fresh checkout or unpack the source archive into an empty directory. If you have repository access, clone it with

```text
git clone https://github.com/Inaccessible-Aleph/short-witnesses-lean.git
cd short-witnesses-lean
```

Install Git, Python 3.10 or later and [elan](https://github.com/leanprover/elan) with `lean` and `lake` on your PATH. The [toolchain file](lean/lean-toolchain) selects Lean 4.34.1. From the repository root, run

```text
python -B -X utf8 lean/verify.py --fetch --full
```

Use `python3` if that is the name of your Python executable. The first run needs network access. The driver runs Lake in [lean/](lean/) and requests the Mathlib imports of the main project and the full-mode companions, together with their transitive dependencies. The [Lake project](lean/lakefile.toml) pins [Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612](https://github.com/leanprover-community/mathlib4/commit/d13f23b723b8a846827a245b89c10fc7d3f11612). The [lockfile](lean/lake-manifest.json) also fixes all eight upstream packages. Keep the lockfile in place. No `lake update` is needed. The corollary modules need only imports in that closure, including `Mathlib.Data.Finset.Card` via `Mathlib.Data.Fintype.Prod`.

To prepare the dependencies separately, run `lake exe cache get` **inside [lean/](lean/)**. This requests the full Mathlib cache for the same revision and uses more disk space. With upstream packages ready, repeat all checks from the repository root with `python -B -X utf8 lean/verify.py --full`.

The driver builds the project modules from source in an empty temporary directory on every default run. It clears inherited Lean search paths and adds only that directory and the locked upstream libraries. Mathlib's binary cache supplies upstream dependencies. To isolate those as well, point `ELAN_HOME` and `MATHLIB_CACHE_DIR` to new empty directories before the first command. The elan shims must remain on PATH. An installed Lean toolchain in your ordinary elan home is unnecessary.

On Windows, use a short checkout path on a local drive that records file ownership. If Git reports “dubious ownership” on an external drive, move the checkout to a directory owned by your account and retry.

### Use previously downloaded upstream libraries

If you already have the matching compiler and dependencies, you can supply either or both paths directly.

```text
python -B -X utf8 lean/verify.py --full --bin LEAN_BIN --packages LAKE_PACKAGES --jobs 4
```

- Replace `LEAN_BIN` with the directory containing the matching Lean executable. The default uses PATH.
- Replace `LAKE_PACKAGES` with a built `.lake/packages` directory containing `mathlib/.lake/build/lib/lean` and the other dependencies. The default is `lean/.lake/packages`. The driver compares available Git revisions with the lockfile. Verify any packages without Git metadata independently.
- Use `--jobs 1` for a lower-memory run. Full mode rejects `--core-cache`. That development flag would trust 150 existing project modules.
- To inspect the compiler products after a run, add `--build-dir bp-inspection`. Its parent directory must exist and the target must be new. The driver refuses an existing target, even if empty. Without this option it removes the temporary objects on exit. This option is incompatible with `--core-cache`.
- The full audit uses at most two concurrent supplementary Lean processes. It runs the large [proof traversal](checks/RefereeDependencies.lean) by itself. A failing Lean subprocess reports its arguments, exit status and available output.

### What the driver checks

Full mode builds **261 project objects** in a fresh directory. The original manifests cover 153 base and 76 paper modules. The [consequence manifest](corollaries/manifest.json) covers 19 files, including Claims, RefereeTypes and ProofLinks. The driver also runs two main check files, eleven supplementary files, a generated application of the clock proof at the discrete theorem's type and the [final time and distribution checks](checks/endpoints/TimeDistribution.lean). The endpoint is also compiled as an import. The [last stage](stronger/verify.py) then builds [12 more files](stronger/manifest.json). In all, 274 distributed proof and check sources and **27 reference transcripts** are checked. Transcript comparisons normalize line endings and strip outer whitespace.

| Entry point | Checks | Transcript |
| --- | --- | --- |
| [Check.lean](lean/Check.lean) | 14 original declarations, 7 finite corollaries, 5 named applications at explicit types | [check.log](lean/check.log) |
| [PaperCheck.lean](lean/PaperCheck.lean) | 174 additional declarations, including the real witness bound, randomized prediction limit and both proofs of Lemma 4 | [paper-check.log](lean/paper-check.log) |
| [Supplementary checks](FORMALIZATION.md#reading-the-evidence) | 1 complexity, 3 events, 2 sampling, 12 disclosure, 1 cross-application and selected dependencies | [checks/](checks/) |
| [Six referee files](FORMALIZATION.md#model-and-statement-checks) | 6 axiom reports across five files and one traversal of selected proof references | [Model conversion](checks/RefereeOrdinary.log) · [Dependencies](checks/RefereeDependencies.log) |
| [Witness consequences](FORMALIZATION.md#short-witness-consequences) | 28 reports from the initial files and Claims, 7 from the five integrated files, including a traversal with no axiom queries | [All ten outputs](corollaries/logs/) |
| [TimeDistribution](checks/endpoints/TimeDistribution.lean) | Cutoff on finite walks and earlier rates | [Endpoint output](checks/endpoints/TimeDistribution.log) |
| [TimeAudit](stronger/TimeAudit.lean) | A finite count at every cutoff and the earlier every-walk formulation | [2 reports](stronger/TimeAudit.log) |
| [StrongerChecks](stronger/StrongerChecks.lean) | Finite clock estimate, double logarithm, strict tails, all compatible accepting walks and conversion to symbol queries | [23 reports](stronger/StrongerChecks.log) |

A successful full run includes the following messages.

```text
PASS: 200 main + 19 supplementary + 6 referee axiom reports = 225. All 14 transcripts matched.
PASS: 19 consequence files. All 10 transcripts matched (35 axiom reports).
PASS: 153 base modules, 76 extension modules, 21 statements, 5 explicit applications, 174 extension checks.
PASS: TimeDistribution matched (3 axiom reports). Subtotal: 263 axiom reports in 25 transcripts.
PASS: 12 strengthening files, 25 axiom reports in 2 matched transcripts.
PASS: Full verification totals 261 project objects, 274 Lean sources, 288 axiom reports and 27 transcripts.
```

The combined count is **225 + 35 + 3 + 25 = 288 axiom reports**. They include applications at explicit types and repeated uses of results. The driver rejects compiler errors and warnings, missing or reordered reports, unexpected dependencies in the compared output, and axioms outside `propext`, `Classical.choice` and `Quot.sound`. Full mode leaves the reference logs untouched. Omitting `--full` skips the supplementary checks in `checks/`, refreshes the two main transcripts and still runs the corollary stage. The endpoint and strengthening checks require full mode.

The [coverage guide](FORMALIZATION.md) gives the exact hypotheses, proof dependencies and scope of each result. Lean proves both main theorems. For Lemma 4, [the exponential clock proof](lean/PaperContinuous.lean) and [the discrete proof](lean/PaperLemmaFour.lean) each start from the total certificate budget for arbitrary ordered labels. See [the clock proof map](FORMALIZATION.md#the-continuous-proof-in-section-8) for the 24 clock checks and their relation to §§8.2 and 9.6.

| Source | Role |
| --- | --- |
| [MainResults](lean/MainResults.lean), [QThinMain](lean/QThinMain.lean) and their imports | The function and the finite witness and state bounds |
| [VertexGrowth](lean/VertexGrowth.lean) | From a list covering the edges to a vertex bound |
| [PublicClaims](lean/PublicClaims.lean) | One short witness, two consistent-path restrictions and the integer state inequality |
| [RareErrors](lean/RareErrors.lean) | Finite estimate with rare false positives |

Entries 68–126 in [PaperCheck](lean/PaperCheck.lean) cover the [general record bound](lean/PaperTrajectories.lean), the [product inequality](lean/PaperProductLaw.lean), the [three-block tail](lean/PaperColoring.lean), [state normalization](lean/PaperMenuState.lean), [alternative limits](lean/PaperAlternativeLimits.lean), [layered simulation](lean/PaperLayers.lean), [degree](lean/PaperExactDegree.lean), [binary rank](lean/PaperBinaryRank.lean) and [uniform scan cost](lean/PaperBitTime.lean). The last 48 entries cover compilation, Turing machine simulation and direct field evaluation. The earlier 126 targets retain their order. The supplementary and model checks add 19 and six reports. The corollary and endpoint stages add 35 and three reports. The final stage adds 25.

## Independent reproduction

The [run record](validation/environment.json), [audit summary](validation/audit.json), [base log](validation/full.log) and [last stage](validation/stronger.log) describe the fresh project build using the locked upstream libraries. Development checks were separate. The base stage was started while the new proofs were being written. Its last line counts the first 263 reports. The new stage continued on those fresh objects, and the integrated command now runs both stages. The final checks use only objects made in this run. [SHA256SUMS](SHA256SUMS) identifies the distributed files. The previous [release record](checks/release.json) and [fresh clone report](checks/independent.json) concern earlier revisions.

### Optional kernel replay

The separate [kernel diagnostic](validation/KernelAudit.lean) reads the 261 compiled modules as data, imports their external prerequisites and replays the safe, nonpartial project entries using the same version of the Lean kernel. It rejects added project axioms and checks the presence of the quantitative endpoints. It is an optional diagnostic outside the 274 proof and check files. Its [output](validation/kernel.log) records the entries skipped by Lean's replay rules.

For this extra check, start a fresh `--full` build with `--build-dir bp-inspection` from the repository root. After it completes, run the following from `lean/`, using the same Lake dependencies.

```text
lake env lean --run ../validation/KernelAudit.lean ../bp-inspection
```

### Replay individual checks

The full driver has already performed the Lean checks below. These optional commands let you inspect one result at a time through Lake. By default the driver's temporary objects disappear on exit. The individual Lake commands therefore build the needed imports again. For the six additional files see [the exact imports and outputs](FORMALIZATION.md#model-and-statement-checks).

## Check the machine and the direct evaluator

After the main build, run the following commands from [lean/](lean/).

```text
lake build +PaperHeadTime +PaperFieldCost
lake env lean ../checks/Complexity.lean
```

[Independent.complexity](checks/Complexity.lean) puts both bounds in one statement. A single finite control and a single polynomial work for every input. The final bit equals the canonical quartic, and the field evaluator gives the same bit in at most 2N² field operations with every inversion valid. The check also traverses the two proof bodies for 28 required dependencies. Compare the [transcript](checks/complexity.log) and [formalization guide](FORMALIZATION.md#turing-machine-and-field-operation-counts). Full mode uses the imports from the same fresh main build. The commands here rebuild them through Lake.

## Check the two local events

After fetching the upstream libraries, run the following commands from [lean/](lean/).

```text
lake build +PaperTrajectories +PaperAccuracy
lake env lean ../checks/Events.lean
```

[Events.lean](checks/Events.lean) proves that the ordered local log determines every visited state, applies Proposition 1 with predicates on the state lists and the address–answer logs, and checks both thresholds in equation (8) under a common coloring. Compare the [three type and axiom reports](checks/events.log). For the release run, the imports for this check came directly from the main source build in its isolated directory. The commands above rebuild the same imports through Lake.

## Inspect the proof dependencies for Section 9.7

From [lean/](lean/) use the following commands to check the proof bodies of nine conclusions. The checker requires 53 specific dependencies, including use of the general product inequality in the coloring estimate. See [Dependencies.lean](checks/Dependencies.lean) and the [expected output](checks/dependencies.log).

```text
lake build +PaperAccuracy +PaperTrajectories +PaperMenuState +PaperAlternativeLimits +PaperLayers +PaperBitTime +PaperExactDegree +PaperBinaryRank
lake env lean ../checks/Dependencies.lean
```

## Check the statement of Lemma 4 using finite sums

The main run proves the general lemma twice. As a further check of its interpretation, [Sampling.lean](checks/Sampling.lean) rewrites the sampling law using Mathlib's `Finset.powersetCard` and `Nat.choose`. Its second theorem displays the original hypotheses and the full conclusion without the project's label, cost or probability definitions in its signature. See the [printed types and axiom reports](checks/sampling.log).

After fetching the dependencies, run these commands from [lean/](lean/). The driver uses its own output directory, so Lake builds the dependencies of this theorem again in its own build directory.

```text
lake build +PaperLemmaFour +PaperContinuous
lake env lean ../checks/Sampling.lean
```

The [two additional reports](checks/sampling.log) check `Independent.sampling` and `Independent.many_changes` on the discrete side. Then return to the repository root and run

```text
python -B -X utf8 checks/routes.py
```

The [comparison script](checks/routes.py) reads the statement of `Independent.many_changes` directly from the source. It checks both import graphs, compares the two finite-sum statements and asks Lean to apply `clock_lemma4` at that type with only `PaperContinuous` imported. It also follows references in the proof bodies to all 24 clock targets and ten earlier ingredients. See the [application and axiom report](checks/routes.log). Use `--sources-only` for the graph and source checks alone. The two sampling reports and this application are separate from the 200 reports of the main run.

## Independent entropy estimates

After the main build, run this command from [lean/](lean/). It checks twelve estimates for §8.2 using only the pinned Mathlib dependencies. The same proofs are included as [PaperDisclosure](lean/PaperDisclosure.lean) for use by the clock proof. The comparison script checks that the two files agree after removing the standalone axiom queries.

```text
lake env lean ../checks/Disclosure.lean
```

Compare the twelve axiom reports with [disclosure.log](checks/disclosure.log). The [coverage guide](FORMALIZATION.md#two-independent-finite-estimates-for-82) explains the hypotheses of the step and distance estimates. These standalone statements are separate from the 174 checks in `PaperCheck.lean`.

## Optional finite tests

From the root, run these scripts with the standard library of Python 3.10 or later.

```text
python -B -X utf8 checks/sanity.py
python -B -X utf8 checks/stress.py
python -B -X utf8 checks/symbol.py
python -B -X utf8 corollaries/prefix_check.py
```

[Sanity checks](checks/sanity.py) test certificate mass on all nonempty three-bit supports at selected parameters, integer scales and alternative choices with no table or a dense table. [Stress tests](checks/stress.py) check all 4,064 inputs for 5 ≤ N ≤ 11, 109,504 four-corner cases, 88,050 parameter choices and small examples concerning witnesses, seeds and sign reversal. Compare the [expected output](checks/stress.log). An independent [prefix test](corollaries/prefix_check.py) evaluates both fibers for 5 ≤ N ≤ 16. It checks 228 prefix cases and 886,008 four-corner identities against an independently computed truth table. See [prefix output](corollaries/prefix_check.log). The [symbol-query test](checks/symbol.py) constructs the symbol DAG and compares it with independently computed shortest paths. It covers every two-vertex graph on one bit and a seeded family of two-symbol encodings, for [119,536 comparisons](checks/symbol.log). These finite tests supplement the general Lean proofs.

## Provenance

The [core manifest](lean/verified/rebuild.json) and [transcript](lean/verified/targets.log) cover 150 modules and 14 declarations. The [extension manifest](lean/verified/review.json) and [transcript](lean/verified/review.log) cover three further modules and seven declarations. The [paper manifest](lean/verified/paper.json) covers the 76 extension modules, both check sources and 174 additional declarations. The [corollary manifest](corollaries/manifest.json) binds the new sources and the ordered list of axiom reports. The [clock and simulation manifest](stronger/manifest.json) pins the 12 files in the last stage. The historical `paper_sha256` identifies an earlier manuscript. [SHA256SUMS](SHA256SUMS) covers the present distribution. Git preserves byte-sensitive source and transcript files.
