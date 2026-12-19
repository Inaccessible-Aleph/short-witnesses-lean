# Short Witnesses and State Prediction in Boolean Branching Programs

[Revised full paper (PDF)](output/pdf/short-witnesses-revised.pdf) · [LaTeX source](short-witnesses-revised.tex) · [Revision notes and prior work](REVISION.md) · [Lean coverage](FORMALIZATION.md) · [Checksums](SHA256SUMS)

The paper gives lower bounds for short accepting paths and for prediction from the state of an adaptive Boolean branching program. Both proofs use the same explicit Boolean quartic.

[Source repository](https://github.com/Inaccessible-Aleph/short-witnesses-lean) · [Independent build record](checks/independent.json) · [Original transcript](checks/independent-types.log) · [Extended build](checks/release.json)

The repository is private. The distributed source archive can be checked without access to GitHub except for the public toolchain and dependency downloads. The paper links to this repository by default. Before double-anonymous review, change `\ShowRepositorytrue` to `\ShowRepositoryfalse` and review the supplementary files separately for identifying links.

## Reading guide

| Question | Where to look |
| --- | --- |
| Which paths and which error guarantees are covered? | Section 1, Theorems 1–2 and Table 1 |
| How do the two proofs exploit the quartic? | Sections 2–3 |
| How can an input with many witnesses be handled? | Sections 4 and 8 |
| How does the total budget suffice in Lemma 4? | Sections 8.2, 9.5 and 9.6 and [the proof map](FORMALIZATION.md#lemma-4-from-the-total-budget) |
| What can be proved with no sampled addresses? | Section 5, Proposition 2 |
| Why sample and compress visits? | Section 6, Propositions 3–4 |
| Why is conditioning on a successful record unnecessary? | Sections 5.2, 7 and 9.7, [the two tests](checks/Events.lean) |
| Where is the read-bounded Hölder inequality used? | Appendix A.2, [product laws and the coloring tail](FORMALIZATION.md#the-product-inequality-and-the-coloring-tail) |
| What does the polynomial running time count? | Section 9.8 and [the computation model](FORMALIZATION.md#turing-machine-and-field-operation-counts) |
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
python -B -X utf8 lean/verify.py --fetch
```

Use `python3` if that is the name of your Python executable. The first run needs network access. The driver runs Lake in [lean/](lean/) and requests all direct Mathlib imports detected in the proof sources, together with their transitive dependencies. The [Lake project](lean/lakefile.toml) pins [Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612](https://github.com/leanprover-community/mathlib4/commit/d13f23b723b8a846827a245b89c10fc7d3f11612). The [lockfile](lean/lake-manifest.json) also fixes all eight upstream packages. Keep the lockfile in place. No `lake update` is needed.

To prepare the dependencies separately, run `lake exe cache get` **inside [lean/](lean/)**. This fetches the full Mathlib cache for the same revision and uses more disk space. After either setup, run `python -B -X utf8 lean/verify.py` from the repository root to repeat the checks without requesting downloads.

The driver builds the project modules from source in an empty temporary directory on every default run. It clears inherited Lean search paths and adds only that directory and the locked upstream libraries. Mathlib's binary cache supplies upstream dependencies. To isolate those as well, point `ELAN_HOME` and `MATHLIB_CACHE_DIR` to new empty directories before the first command. The elan shims must remain on PATH. An installed Lean toolchain in your ordinary elan home is unnecessary.

On Windows, use a short checkout path on a local drive that records file ownership. If Git reports “dubious ownership” on an external drive, move the checkout to a directory owned by your account and retry.

### Use previously downloaded upstream libraries

If you already have the matching compiler and dependencies, you can supply either or both paths directly.

```text
python -B -X utf8 lean/verify.py --bin LEAN_BIN --packages LAKE_PACKAGES --jobs 3
```

- Replace `LEAN_BIN` with the directory containing the matching Lean executable. The default uses PATH.
- Replace `LAKE_PACKAGES` with a built `.lake/packages` directory containing `mathlib/.lake/build/lib/lean` and the other dependencies. The default is `lean/.lake/packages`. The driver compares available Git revisions with the lockfile. Verify any packages without Git metadata independently.
- Use `--jobs 1` for a lower-memory run. Omit `--core-cache` for independent reproduction. That optional development flag trusts 150 previously built project modules and skips their recompilation.

### What the driver checks

The driver checks the source digests in all three manifests, the two check files and the exact set of modules. A full run compiles 153 original and 76 additional proof modules. Two more files inspect the resulting declarations.

| Entry point | Checks | Transcript |
| --- | --- | --- |
| [Check.lean](lean/Check.lean) | 14 original declarations, 7 finite corollaries, 5 named applications at explicit types | [check.log](lean/check.log) |
| [PaperCheck.lean](lean/PaperCheck.lean) | 174 additional declarations, including the real witness bound, randomized prediction limit and both proofs of Lemma 4 | [paper-check.log](lean/paper-check.log) |

The expected last line is

```text
PASS: 153 base modules, 76 extension modules, 21 statements, 5 explicit applications, 174 extension checks.
```

Lean elaborates each application at its stated type. The driver rejects compiler errors or warnings, missing, duplicated or reordered axiom reports, and any axiom outside `propext`, `Classical.choice` and `Quot.sound`. It writes both transcripts only after both audits pass. The five applications reuse the original definitions. They guard the intended signatures and count separately from the 21 declarations.

The [coverage guide](FORMALIZATION.md) gives the exact hypotheses, proof dependencies and scope of each result. Lean proves both main theorems. For Lemma 4, [the exponential clock proof](lean/PaperContinuous.lean) and [the discrete proof](lean/PaperLemmaFour.lean) each start from the total certificate budget for arbitrary ordered labels. See [the clock proof map](FORMALIZATION.md#the-continuous-proof-in-section-8) for the 24 clock checks and their relation to §§8.2 and 9.6.

| Source | Role |
| --- | --- |
| [MainResults](lean/MainResults.lean), [QThinMain](lean/QThinMain.lean) and their imports | The function and the finite witness and state bounds |
| [VertexGrowth](lean/VertexGrowth.lean) | From a list covering the edges to a vertex bound |
| [PublicClaims](lean/PublicClaims.lean) | One short witness, two consistent-path restrictions and the integer state inequality |
| [RareErrors](lean/RareErrors.lean) | Finite estimate with rare false positives |

Entries 68–126 in [PaperCheck](lean/PaperCheck.lean) cover the [general record bound](lean/PaperTrajectories.lean), the [product inequality](lean/PaperProductLaw.lean), the [three-block tail](lean/PaperColoring.lean), [state normalization](lean/PaperMenuState.lean), [alternative limits](lean/PaperAlternativeLimits.lean), [layered simulation](lean/PaperLayers.lean), [degree](lean/PaperExactDegree.lean), [binary rank](lean/PaperBinaryRank.lean) and [uniform scan cost](lean/PaperBitTime.lean). The last 48 entries cover compilation, Turing machine simulation and direct field evaluation. The earlier 126 targets retain their order. The separate checks below add 19 reports to the main 200.

## Independent reproduction

The [baseline report](checks/independent.json) identifies the original Git commit, environment, command, package revisions, modules, five applications and all 21 declarations. Its [type transcript](checks/independent-types.log) is preserved byte for byte. The [release report](checks/release.json) identifies the updated source set by digest and records the later build without project objects. See [the revision notes](REVISION.md) for the difference between the runs.

## Check the machine and the direct evaluator

After the main build, run the following commands from [lean/](lean/).

```text
lake build +PaperHeadTime +PaperFieldCost
lake env lean ../checks/Complexity.lean
```

[Independent.complexity](checks/Complexity.lean) puts both bounds in one statement. A single finite control and a single polynomial work for every input. The final bit equals the canonical quartic, and the field evaluator gives the same bit in at most 2N² field operations with every inversion valid. The check also traverses the two proof bodies for 28 required dependencies. Compare the [transcript](checks/complexity.log) and [formalization guide](FORMALIZATION.md#turing-machine-and-field-operation-counts). The release used the newly compiled imports from the main verifier in isolated directories. The commands here rebuild them through Lake.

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

After fetching the dependencies, run these commands from [lean/](lean/). The driver uses a temporary output directory, so Lake builds the dependencies of this theorem again in its own build directory.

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

Run `python -B checks/sanity.py` with Python 3.10 or later. The [standalone script](checks/sanity.py) tests the certificate mass inequality for every nonempty three-bit support at selected product laws and exponents. It checks the integer choices in the precision proof and the alternative scales with no table or a dense table. These finite stress tests cannot establish the general inequalities.

## Provenance

The [core manifest](lean/verified/rebuild.json) and [transcript](lean/verified/targets.log) cover 150 modules and 14 declarations. The [extension manifest](lean/verified/review.json) and [transcript](lean/verified/review.log) cover three further modules and seven declarations. The [paper manifest](lean/verified/paper.json) covers the 76 extension modules, both check sources and 174 additional declarations. The historical `paper_sha256` identifies an earlier manuscript. [SHA256SUMS](SHA256SUMS) covers the present distribution. Git preserves byte-sensitive source and transcript files.
