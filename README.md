# Short Witnesses and State Prediction in Boolean Branching Programs

[Revised full paper (PDF)](output/pdf/short-witnesses-revised.pdf) · [LaTeX source](short-witnesses-revised.tex) · [Revision notes and prior work](REVISION.md) · [Lean coverage](FORMALIZATION.md) · [Matrix attribution](PROVENANCE.md) · [Checksums](SHA256SUMS)

The paper gives two lower bounds for one explicit Boolean quartic. One concerns shortest compatible witnesses in nondeterministic graphs. The other concerns prediction from the state of an adaptive program on a uniform input.

* **Corollary 2.** Let R = N/(S+d+2), where V ≤ 2^S and d = N−log₂|L| for a nonempty set L of positives admitting witnesses of at most T bit tests. Fix η > 0. If at most 2^((1−η)N) negative inputs have a witness at the same cutoff, then T ≥ 2^(−45) N √(ln ln R) / ln ln ln R for all sufficiently large R. The threshold depends only on η. [Fifth](fine/Fifth.lean) checks the resulting exponent 1/5 as well.
* **Corollary 3.** For any a tending to infinity put B = N√a(N)/(2^47 ln a(N)) and U = exp(exp(a(N)/4)). At each integer T < B with the same short-error budget, the early positive probability is strictly below 2^(S+2−N/U) on the cube and 2^(S+6−N/U) within the target fiber, eventually for both signs. At a(N) = ln ln N we have U = exp((ln N)^(1/4)). For every fixed 0 < α < 1 and fixed polynomial size bound, in every exact graph of that size, outside a conditional fraction strictly smaller than 2^(−N^α), every compatible accepting walk costs at least B tests.
* **Proposition 6.** For ⌊N/5⌋ ≥ 4096 the zero slice gives an exact DAG with at most 32N⁴ vertices. More than 2^(−N/5) of its positives are fast by ⌊N/5⌋ tests. A separate DAG for target one uses all unit rows and achieves at least 2^(1−⌊N/5⌋) by N tests. A nine-row construction gives the smaller bound 73728N⁶+2 vertices for either target and a conditional fraction strictly above 2^(−N/5). This excludes c ≥ 1/5 in a uniform exception bound 2^(−cN) at the stated cutoff. The range 0 < c < 1/5 remains open.
* **Appendix A.4, Proposition 7.** Count distinct legal field inputs. For dyadic n and n < q < 2n prime, put ℓ = ⌈log₂ q⌉ and M = nℓ. Let A₊ consist of zeros with an accepting witness by T bit tests, E count nonzeros with such a witness, and P be the zero set. For any local bit functions and any graph, |A₊| ≤ qD_T + CE and |A₊| ≤ q 2^n D_T + 6E. Here D_T sums binom(M,i) for 0 ≤ i ≤ min(T,M), and C = n + binom(n,2)/min((log₂ q)²/4, √q−1). For ordinary digits we also have |A₊| ≤ q 2^T min(H_q^(n−1), 2^n) + CE and |A₊| ≤ q 2^(T+2n) + 6E. The constant error charge costs a factor 2^n in the corresponding leading term.
* **Proposition 8.** At T ≤ δM, E ≤ 2^((1−η)M), the conditional fraction is at most 2^(−λM + O(n)). For 0 < δ < 1/2 the exponent λ = min(1−h₂(δ),η) is sharp over injective codes at the least prime q ≥ n, for every sufficiently large power of two n. Each example chooses a graph and a single code used at every position. Graph size is unrestricted. At δ = 1/2 no uniform positive exponent survives.
* **Proposition 9.** For ordinary binary digits, λ = min(1−δ,η) works for 0 < δ < 1, with remainder 2ℓ + 3n + 2. At every admissible prime one can attain exponent η up to any positive slack for 0 < η ≤ δ. At the least prime, for 21/40 < δ < 1, the exponent 1−δ with zero short errors and the full allowed-error exponent λ are sharp. The proof mixes short tests on a prescribed set of coordinates with full tests elsewhere.
* **Proposition 10.** For the greatest prime below 2n, the exponent improves to min((40/21)(1−δ),η) with remainder 3ℓ + 7n + 2. The separation is strict for 21/40 < δ < 1 and η > 1−δ. At zero short errors and δ = 3/5 the least prime admits exponent 2/5 while the greatest forces at least 16/21, up to terms vanishing after division by M. All rates concern |A₊|/|P| and unrestricted graph size.

The two ordinary-digit prime transfers use [Baker, Harman and Pintz, Theorem 1](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf#page=1). Lean takes the exact published statement as an explicit premise. All finite bounds, the η = δ endpoint, the arbitrary-code result at the least prime and both Boolean lower bounds are independent of it. See the [proof map](FORMALIZATION.md#encoding-bounds-and-attainment).

[Source repository](https://github.com/Inaccessible-Aleph/short-witnesses-lean) · [Run environment](validation/environment.json) · [Full output](validation/full.log) · [Transcript counts](validation/verified.json) · [Kernel replay](validation/kernel.log) · [Additional model checks](FORMALIZATION.md#model-and-statement-checks)

The source repository is private. A recipient of the complete archive can run the checks using the public toolchain and dependency downloads. The regular PDF includes a repository link. Defining `\AnonymousReview` before loading the TeX suppresses that link in the PDF only. For double-anonymous review use a separately screened source package and omit identifying metadata and historical records.

## Reading guide

| Question | Where to look |
| --- | --- |
| Which paths and which error guarantees are covered? | Section 1, Theorems 1–2 and Table 1 |
| Can time grow while long false positives are ignored? | Corollary 2 and §8.3, [direct types](fine/DirectFine.lean), [inversion](fine/FineTime.lean), [finite estimate](fine/FineClock.lean), [entropy price](fine/FinePrice.lean) and [disclosure grid](fine/FineGrid.lean) |
| How many positives have an early witness? | Corollary 3, [rate, joint probabilities and fixed powers](fine/FineTail.lean) |
| Do all equal-marginal mask laws work? | §8.3, [averaging and the grid induction](coding/EqualMarginal.lean) |
| Which grid is used in the fixed-size argument? | §9.3 and Appendix B, [common layer](fine/LayerChoice.lean), [old parameters](fine/OldSlots.lean), [graph contradiction](fine/FixedGraph.lean) and [both endpoints](fine/FixedCube.lean) |
| What limits the error and exception bounds? | §10, [prefix construction](corollaries/PrefixFailure.lean), [rate](corollaries/Explicit.lean), [unit vector](joint/UnitVector.lean), [nine rows](eighth/NineRows.lean), [endpoint](eighth/Endpoint.lean), [finite zero slice](fine/ReviewZero.lean), [linear count](fine/LinearCount.lean) and [simplified endpoint](fine/SimpleEndpoint.lean) |
| What does the symbol result imply for partial coverage? | §1.3 and Appendix A.4, [BJS Corollary 3](https://homes.cs.washington.edu/~beame/papers/branch.pdf#page=9), [Lemma 5](https://homes.cs.washington.edu/~beame/papers/branch.pdf#page=11) and [simulation](stronger/SymbolConversion.lean) |
| Which field inputs can have short witnesses? | [Dimension](fine/BitRank.lean), [two-coordinate decoding](harmonic/PairDecode.lean), [small products](harmonic/CellSplit.lean) and [harmonic bound](harmonic/HarmonicCells.lean) |
| What changes with the code or prime? | [Arbitrary-code sharpness](harmonic/FirstTight.lean), [first prime with ordinary digits](separation/MixedFirst.lean), [η = δ](separation/Equality.lean) and [strict separation](separation/PrimeComparison.lean) |
| Where do 6E and the O(n) remainder come from? | [Two error charges](separation/SixErrors.lean), [digit weights](separation/DigitMoments.lean), [product bound](separation/BinaryVolume.lean) and [normalization](separation/LinearRemainder.lean) |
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

Use `python3` if that is the name of your Python executable. The first run needs network access. The driver runs Lake in [lean/](lean/) and requests the Mathlib imports of the main project and the full-mode companions, together with their transitive dependencies. The [Lake project](lean/lakefile.toml) pins [Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612](https://github.com/leanprover-community/mathlib4/commit/d13f23b723b8a846827a245b89c10fc7d3f11612). The [lockfile](lean/lake-manifest.json) also fixes all eight upstream packages. Keep the lockfile in place. No `lake update` is needed. Full mode also requests `Mathlib.NumberTheory.Chebyshev` for the prime-counting argument. Older partial Mathlib installations may need the new dependency.

To prepare the dependencies separately, run `lake exe cache get` **inside [lean/](lean/)**. This requests the full Mathlib cache for the same revision and uses more disk space. With upstream packages ready, repeat all checks from the repository root with `python -B -X utf8 lean/verify.py --full`.

The driver builds the project modules from source in an empty temporary directory on every default run. It clears inherited Lean search paths and adds only that directory and the locked upstream libraries. Mathlib's binary cache supplies upstream dependencies. To isolate those as well, point `ELAN_HOME` and `MATHLIB_CACHE_DIR` to new empty directories before the first command. The elan shims must remain on PATH. An installed Lean toolchain in your ordinary elan home is unnecessary.

On Windows, use a short checkout path on a local drive that records file ownership. If Git reports “dubious ownership” on an external drive, move the checkout to a directory owned by your account and retry.

### Use previously downloaded upstream libraries

If you already have the matching compiler and dependencies, you can supply either or both paths directly.

```text
python -B -X utf8 lean/verify.py --full --bin LEAN_BIN --packages LAKE_PACKAGES --jobs 4
```

- Replace `LEAN_BIN` with the directory containing the matching Lean executable. The default uses PATH.
- Replace `LAKE_PACKAGES` with a built `.lake/packages` directory containing `mathlib/.lake/build/lib/lean` and the other dependencies. The default is `lean/.lake/packages`. The driver compares available Git revisions with the lockfile. Verify any packages without Git metadata independently. Keep the complete Lake build directories. Manually copying only a subset of the Lean artifacts can cause a missing native implementation during elaboration. On Windows with 4.34.1 that includes the .ir.sig files when present. If a manual copy fails, use the pinned upstream cache via --fetch.
- Use `--jobs 1` for a lower-memory run. Full mode rejects `--core-cache`. That development flag would trust 150 existing project modules.
- To inspect the compiler products after a run, add `--build-dir bp-inspection`. Its parent directory must exist and the target must be new. The driver refuses an existing target, even if empty. Without this option it removes the temporary objects on exit. This option is incompatible with `--core-cache`.
- The full audit uses at most two concurrent supplementary Lean processes. It runs the large [proof traversal](checks/RefereeDependencies.lean) by itself. A failing Lean subprocess reports its arguments, exit status and available output.

### What the driver checks

Full mode builds **364 project objects** in a fresh directory. There are 153 base modules, 76 paper modules, [19 consequence modules](corollaries/manifest.json), [TimeDistribution](checks/endpoints/TimeDistribution.lean), [12 clock and simulation modules](stronger/manifest.json), [9 earlier joint modules](joint/manifest.json), [14 modules for the eighth-root bound and related results](eighth/manifest.json), [34 fine-grid modules](fine/manifest.json), [18 mask and encoding modules](coding/manifest.json), [15 files on multiplicity and sharpness](harmonic/manifest.json) and [13 files on digit bounds and prime separation](separation/manifest.json). The last four stages each use up to three workers. Set `BP_FINE_JOBS=1`, `BP_CODING_JOBS=1`, `BP_HARMONIC_JOBS=1` and `BP_SEPARATION_JOBS=1` to serialize those stages. Two main and eleven supplementary check sources bring the total to **377 Lean sources**. A generated application uses the clock proof at the discrete theorem's type. It contributes one of the **40 reference transcripts**. Comparison normalizes line endings and strips outer whitespace.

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
| [JointChecks](joint/JointChecks.lean) | Earlier exponent 1/160, the joint bound, strict power tails, successor totality, counting on a unit slice, exact DAG and linear obstruction | [58 reports](joint/JointChecks.log) |
| [EighthChecks](eighth/EighthChecks.lean) | Earlier exponent 1/8, both probabilities, explicit types, both endpoint obstructions and the encoded quadratic counting argument | [72 reports](eighth/EighthChecks.log) |
| [Independent checks](fine/manifest.json) | [Zero slice](fine/ReviewZero.lean), [parameter bridge](fine/ReviewBridge.lean), [alternative fifth-root estimates](fine/ReviewStep.lean) | [1](fine/ReviewZero.log), [3](fine/ReviewBridge.log) and [5](fine/ReviewStep.log) reports |
| [FineChecks](fine/FineChecks.lean) | Full time bound, both denominators, fixed masks, endpoint examples and bit bounds | [132 reports](fine/FineChecks.log) |
| [CodingChecks](coding/CodingChecks.lean) | General mask law, reconstruction, ordinary digits, finite and asymptotic bounds, injective codes and graphs on unbounded BJS parameters | [72 reports](coding/CodingChecks.log) |
| [ReviewEndpoints](harmonic/ReviewEndpoints.lean) | 16 expanded checks from the independent review, including the original finite bounds and limiting statements |
| [HarmonicChecks](harmonic/HarmonicChecks.lean) | 46 named results and three direct applications to the Sylvester matrix |
| [Three integrated proofs](separation/manifest.json) | 12 reports for the clock step, field interfaces, mixed construction and endpoint | [Original interfaces](separation/Endpoints.log) · [Least prime](separation/MixedFirst.log) · [Equality](separation/Equality.log) |
| [SeparationChecks](separation/SeparationChecks.lean) | 33 checks from the legal subcubes and decoder to the uniform graph bounds and the strict asymptotic comparison | [Checked types and dependencies](separation/SeparationChecks.log) |

A successful full run includes the following messages.

```text
Matched 14 records with 225 reports (includes the route check).
PASS: 19 consequence files. All 10 transcripts matched (35 axiom reports).
PASS: 153 base modules, 76 extension modules, 21 statements, 5 explicit applications, 174 extension checks.
PASS: TimeDistribution matched (3 axiom reports).
PASS: TimeDistribution compiled and rechecked. 12 strengthening files, 25 axiom reports in 2 further transcripts.
PASS: 9 joint files, 58 axiom reports in 1 matched transcript.
PASS: 14 files for the eighth-root bound and comparisons, 72 axiom reports in 1 matched transcript.
PASS: 34 files for the fine clock, fixed layers and comparisons, 141 axiom reports in 4 matched transcripts.
PASS: 18 files for equal marginals and encoding bounds, 72 axiom reports in 1 matched transcript.
PASS: 15 files for multiplicity and tightness, 62 axiom reports in 2 matched transcripts.
PASS: 13 files for digit bounds and prime separation, 45 axiom reports in 4 matched transcripts.
PASS: Full verification totals 364 project objects, 377 Lean sources, 738 axiom reports and 40 transcripts (including the route check).
```

The combined count is **225 + 35 + 3 + 25 + 58 + 72 + 141 + 72 + 62 + 45 = 738 axiom reports**. They include applications at explicit types and multiple consequences of the same results. The driver rejects compiler errors and warnings, missing or reordered reports, unexpected dependencies in the compared output, and axioms outside `propext`, `Classical.choice` and `Quot.sound`. Full mode leaves the reference logs untouched. Omitting `--full` skips the supplementary checks in `checks/`, refreshes the two main transcripts and still runs the corollary stage. The endpoint, clock, joint, eighth-root, fine-grid, coding, harmonic and separation checks require full mode. Each subdriver reports its own results. Only the parent reports the combined total, after it checks the object sets and reads each stage's counts. With `--build-dir`, the file `verified.json` records the counts per transcript.

The [coverage guide](FORMALIZATION.md) gives the exact hypotheses, proof dependencies and scope of each result. Lean proves both main theorems. For Lemma 4, [the exponential clock proof](lean/PaperContinuous.lean) and [the discrete proof](lean/PaperLemmaFour.lean) each start from the total certificate budget for arbitrary ordered labels. See [the clock proof map](FORMALIZATION.md#the-continuous-proof-in-section-8) for the 24 clock checks and their relation to §§8.2 and 9.6.

| Source | Role |
| --- | --- |
| [MainResults](lean/MainResults.lean), [QThinMain](lean/QThinMain.lean) and their imports | The function and the finite witness and state bounds |
| [VertexGrowth](lean/VertexGrowth.lean) | From a list covering the edges to a vertex bound |
| [PublicClaims](lean/PublicClaims.lean) | One short witness, two consistent-path restrictions and the integer state inequality |
| [RareErrors](lean/RareErrors.lean) | Finite estimate with rare false positives |

Entries 68–126 in [PaperCheck](lean/PaperCheck.lean) cover the [general record bound](lean/PaperTrajectories.lean), the [product inequality](lean/PaperProductLaw.lean), the [three-block tail](lean/PaperColoring.lean), [state normalization](lean/PaperMenuState.lean), [alternative limits](lean/PaperAlternativeLimits.lean), [layered simulation](lean/PaperLayers.lean), [degree](lean/PaperExactDegree.lean), [binary rank](lean/PaperBinaryRank.lean) and [uniform scan cost](lean/PaperBitTime.lean). The last 48 entries cover compilation, Turing machine simulation and direct field evaluation. The earlier 126 targets retain their order. The supplementary and model checks add 19 and six reports. The corollary and endpoint stages add 35 and three reports. The clock and simulation stage adds 25. The joint stage adds 58. The eighth-root stage adds 72. The fine-grid stage adds 141. The mask and encoding stage adds 72. The last two stages add 62 and 45.

## Independent reproduction

The [run record](validation/environment.json), [audit](validation/audit.json), [full output](validation/full.log) and [ledger](validation/verified.json) document this release. The full driver started in a new build directory with five workers for the base build. Only the pinned upstream libraries and compiler were reused. No development object was imported into the project build. The [clock excerpt](validation/stronger.log) comes from the same full run. [SHA256SUMS](SHA256SUMS) identifies the distribution. The [release record](checks/release.json) and [clone report](checks/independent.json) concern earlier versions.

### Optional kernel replay

The separate [kernel diagnostic](validation/KernelAudit.lean) reads the 364 compiled modules as data, imports their external prerequisites and replays the safe, nonpartial project entries using the same version of the Lean kernel. It rejects added project axioms and audits transitive axioms of the safe theorems, then checks selected dependency chains of the quantitative endpoints. It is an optional diagnostic outside the 377 proof and check files. Its [output](validation/kernel.log) records the entries skipped by Lean's replay rules.

For this extra check, start a fresh `--full` build with `--build-dir bp-inspection` from the repository root. After it completes, run the following from `lean/`, using the same Lake dependencies.

```text
lake env lean --run ../validation/KernelAudit.lean ../bp-inspection
```

### Test the verification driver

With the pinned dependencies installed, run the following from the repository root.

```text
python -B -X utf8 checks/stage_regression.py
```

The [driver test](checks/stage_regression.py) checks rejection of a project cache in full mode, a pre-existing output directory and source tampering in temporary copies of the joint, eighth-root, fine-grid, coding, harmonic and separation stages. After a full build with `--build-dir bp-inspection`, append `--objects bp-inspection` to the test command to check the original reporting bug. This optional test copies 248 prerequisite objects to a separate temporary directory and runs the clock stage alone. It requires the local result and rejects any claim of full verification. Use `--bin` and `--packages` as above if needed. This separate diagnostic contributes no entries to the full count.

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

[Events.lean](checks/Events.lean) proves that the ordered local log determines every visited state, applies Proposition 1 with predicates on the state lists and the address–answer logs, and checks both thresholds in equation (10) under a common coloring. Compare the [three type and axiom reports](checks/events.log). For the release run, the imports for this check came directly from the main source build in its isolated directory. The commands above rebuild the same imports through Lake.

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
python -B -X utf8 checks/mask_audit.py
python -B -X utf8 corollaries/prefix_check.py
python -B -X utf8 checks/rectangles.py
python -B -X utf8 checks/CheckBJS.py
python -B -X utf8 harmonic/finite39.py
python -B -X utf8 harmonic/smallprofiles.py
```

[Sanity checks](checks/sanity.py) test certificate mass on all nonempty three-bit supports at selected parameters, integer scales and alternative choices with no table or a dense table. [Stress tests](checks/stress.py) check all 4,064 inputs for 5 ≤ N ≤ 11, 109,504 four-corner cases, 88,050 parameter choices and small examples concerning witnesses, seeds and sign reversal. Compare the [expected output](checks/stress.log). An independent [prefix test](corollaries/prefix_check.py) evaluates both fibers for 5 ≤ N ≤ 16. It checks 228 prefix cases and 886,008 four-corner identities against an independently computed truth table. See [prefix output](corollaries/prefix_check.log). The [symbol-query test](checks/symbol.py) constructs the symbol DAG and compares it with independently computed shortest paths. It covers every two-vertex graph on one bit and a seeded family of two-symbol encodings, for [119,536 comparisons](checks/symbol.log). The [mask audit](checks/mask_audit.py) checks 896 restrictions, 4,480 entropy recurrences and 20,608 distance identities. See [mask output](checks/mask_audit.log). These finite tests supplement the general Lean proofs.

[Encoded quadratic tests](checks/rectangles.py) enumerate two-coordinate rectangles over three prime fields and all 6,561 and 729 partial bit assignments in two examples. The [finite results](checks/rectangles.log) supplement the general Lean proof. The [short-error tests](checks/CheckBJS.py) enumerate compatible patterns on the listed small instances and check all error-set unions for n = 2. They test the line decoder, count unions of thin products and check isolated residues for all alphabet sizes from 2 to 129.

The independent [finite checks](harmonic/finite39.py) and [ordinary digit enumerator](harmonic/smallprofiles.py) test recovery, equal inclusion laws, local multiplicities and reciprocal-product counts. These tests have no role in the Lean proofs. The [numerical log](validation/sanity.log) records all nine runs.

## Provenance

The [core manifest](lean/verified/rebuild.json) and [transcript](lean/verified/targets.log) cover 150 modules and 14 declarations. The [extension manifest](lean/verified/review.json) and [transcript](lean/verified/review.log) cover three further modules and seven declarations. The [paper manifest](lean/verified/paper.json) covers the 76 extension modules, both check sources and 174 additional declarations. The [corollary manifest](corollaries/manifest.json) binds the new sources and the ordered list of axiom reports. The [clock and simulation manifest](stronger/manifest.json) pins 12 files. The [joint manifest](joint/manifest.json) pins nine more sources and 58 reports. The [eighth-root manifest](eighth/manifest.json) adds 14 files and 72 reports. The [fine-grid manifest](fine/manifest.json) pins 34 files and 141 reports. The [mask and coding manifest](coding/manifest.json) pins 18 more files and 72 reports. The [harmonic manifest](harmonic/manifest.json) adds 15 files and 62 reports. The historical `paper_sha256` identifies an earlier manuscript. [SHA256SUMS](SHA256SUMS) covers the present distribution. Git preserves byte-sensitive source and transcript files.
