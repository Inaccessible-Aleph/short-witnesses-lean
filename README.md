# Short Witnesses and State Prediction in Boolean Branching Programs

[Revised full paper (PDF)](output/pdf/short-witnesses-revised.pdf) · [LaTeX source](short-witnesses-revised.tex) · [Revision notes and prior work](REVISION.md) · [Checksums](SHA256SUMS)

The paper gives lower bounds for short accepting paths and for prediction from the state of an adaptive Boolean branching program. Both proofs use the same explicit Boolean quartic.

## Reading guide

| Question | Where to look |
| --- | --- |
| Which paths and which error guarantees are covered? | Section 1, Theorems 1–2 and Table 1 |
| How do the two proofs exploit the quartic? | Sections 2–3 |
| How can an input with many witnesses be handled? | Section 4 and the entropy proof in Section 8 |
| What can be proved with no sampled addresses? | Section 5, Proposition 2 |
| Why sample and compress visits? | Section 6, Propositions 3–4 |
| Why is conditioning on a successful record unnecessary? | Sections 5.2 and 7 |
| Which results have Lean proofs? | Section 9 and the verification instructions below |

## Build the paper

The single source embeds its bibliography. The author and affiliation fields are intentionally blank. The macros `\PaperAuthors` and `\PaperAffiliations` are in the preamble. Use pdfLaTeX for the distributed pagination. From the repository root run the following command three times to resolve links and references.

```text
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=output/pdf short-witnesses-revised.tex
```

The distributed PDF includes the front page and the references. Its checksum identifies the supplied build. A local rebuild may have different creation metadata.

## Reproduce the Lean checks

Use Python 3.10 or later, Lean 4.34.1 and the [pinned Mathlib revision](https://github.com/leanprover-community/mathlib4/commit/d13f23b723b8a846827a245b89c10fc7d3f11612) with its matching, built dependencies. The compiler and third-party packages are external prerequisites. From the repository root run

```text
python -B -X utf8 lean/verify.py --bin LEAN_BIN --packages LAKE_PACKAGES --jobs 3
```

- Replace `LEAN_BIN` with the directory containing the matching Lean executable.
- Replace `LAKE_PACKAGES` with a built `.lake/packages` directory containing `mathlib/.lake/build/lib/lean` and the other dependency directories. Verify the Mathlib revision independently if the checkout lacks Git metadata.
- Use `--jobs 1` for a lower-memory run. Omit `--core-cache` for a clean local build. That flag trusts existing core objects.

The default driver verifies the source digests in both manifests, rebuilds all 153 local proof modules in a temporary directory and runs [Check.lean](lean/Check.lean). It rejects Lean errors and warnings and checks that the 21 listed declarations use only the allowed axioms `propext`, `Classical.choice` and `Quot.sound`. On success it refreshes [check.log](lean/check.log) with their printed types and dependencies.

Five further applications in [Check.lean](lean/Check.lean) check explicit finite target types. They share the definitions of the function and computational models with the proof modules. Section 9 explains how those definitions correspond to the paper. Check the manuscript separately for real-parameter limits, the continuous entropy argument, the simplified and dense variants, and literature comparisons.

| Source | Role |
| --- | --- |
| [MainResults](lean/MainResults.lean), [QThinMain](lean/QThinMain.lean) and their imports | The function and the finite witness and state bounds |
| [VertexGrowth](lean/VertexGrowth.lean) | From a list covering the edges to a vertex bound |
| [PublicClaims](lean/PublicClaims.lean) | One short witness, two consistent-path restrictions and the integer state inequality |
| [RareErrors](lean/RareErrors.lean) | Finite estimate with rare false positives |

## Optional finite tests

Run `python -B checks/sanity.py` with Python 3.10 or later. The [standalone script](checks/sanity.py) tests the certificate mass inequality for every nonempty three-bit support at selected product laws and exponents. It checks the integer choices in the precision proof and the alternative scales with no table or a dense table. These finite stress tests cannot establish the general inequalities.

## Provenance

The [core manifest](lean/verified/rebuild.json) and [transcript](lean/verified/targets.log) cover 150 modules and 14 declarations. The [extension manifest](lean/verified/review.json) and [transcript](lean/verified/review.log) cover three further modules and seven declarations. The historical `paper_sha256` identifies an earlier manuscript. [SHA256SUMS](SHA256SUMS) covers the present distribution. Git preserves byte-sensitive source and transcript files.
