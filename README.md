# Short Witnesses and State Prediction in Boolean Branching Programs

Lean 4 verification supplement. The repository contains the proof sources, a Python verification driver, and archived transcripts. The manuscript is distributed separately.

## Reproduce the checks

Use Python 3.10 or later, Lean 4.34.1, and a **built** [Mathlib checkout at d13f23b](https://github.com/leanprover-community/mathlib4/commit/d13f23b723b8a846827a245b89c10fc7d3f11612) with matching dependencies. The compiler and dependencies are external. Run from the repository root.

```text
python -B -X utf8 lean/verify.py --bin LEAN_BIN --packages LAKE_PACKAGES --jobs 2
```

- Replace `LEAN_BIN` with the directory containing the Lean executable.
- Replace `LAKE_PACKAGES` with a built `.lake/packages` directory containing `mathlib/.lake/build/lib/lean` and the other dependency directories. Check the exact Mathlib revision yourself if the package lacks Git metadata.
- Use `--jobs 1` for a lower-memory run. Leave out `--core-cache` for independent verification. That option trusts prebuilt core modules.

The driver checks source hashes, rebuilds 153 local modules in a temporary directory by default, and runs [Check.lean](lean/Check.lean). It rejects Lean errors, warnings and axiom dependencies outside `propext`, `Classical.choice` and `Quot.sound`. A successful run prints `PASS: 21 statements` and refreshes [check.log](lean/check.log), including the types to inspect manually. The script does not compare those types against a specification of the paper.

## What is checked

| Source | Contents |
| --- | --- |
| [MainResults](lean/MainResults.lean), [QThinMain](lean/QThinMain.lean) and their imports | The Boolean function, witness bounds and state prediction |
| [VertexGrowth](lean/VertexGrowth.lean) | Conversion from an edge cover to a vertex bound |
| [PublicClaims](lean/PublicClaims.lean) | One short witness, two consistent-path restrictions and the integer state inequality |
| [RareErrors](lean/RareErrors.lean) | Finite estimates with rare false positives |

The witness proof uses a discrete disclosure schedule. The continuous entropy proof, asymptotic limits, interpretations of the computational models, and literature comparisons require separate mathematical review.

## Optional finite tests

Run `python -B checks/sanity.py` without Lean or Mathlib. This additional script maximizes the certificate mass sum in Lemma 5 on every nonempty three-bit support for four product measures and five exponents. It also checks selected integer inequalities in Section 6 for scales up to one million. These tests can expose numerical errors and do not prove the general inequalities. The script was added separately from the archived Lean supplement.

## Archived checks

The [core manifest](lean/verified/rebuild.json) and [transcript](lean/verified/targets.log) cover 150 modules and 14 declarations. The [extension manifest](lean/verified/review.json) and [transcript](lean/verified/review.log) cover three further modules and seven declarations. The historical `paper_sha256` field refers to an earlier draft. The source hashes are byte-sensitive, so Git preserves the original line endings under `lean/`.
