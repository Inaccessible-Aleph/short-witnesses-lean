# Short Witnesses and State Prediction in Boolean Branching Programs

Jiale Tang · Southern University of Science and Technology · 1 January 2027

| Paper | PDF | Standalone LaTeX |
| --- | --- | --- |
| Short Witnesses and State Prediction in Boolean Branching Programs | [44 pages](output/pdf/short-witnesses.pdf) | [main.tex](main.tex) |
| Conditional Entropy of Ordered Certificates (technical appendix to Theorem 1) | [122 pages](output/pdf/entropy.pdf) | [entropy.tex](entropy.tex) |
| Bit-Test Coverage for the Beame–Jayram–Saks Quadratic | [12 pages](output/pdf/bjs-quadratic-coverage.pdf) | [bjs-quadratic-coverage.tex](bjs-quadratic-coverage.tex) |

[Statement comparison](COMPARISON.md) · [Formalization map](FORMALIZATION.md) · [Contribution record](PROVENANCE.md)

## Results

[Theorem 1](output/pdf/short-witnesses.pdf#page=2) charges successes and errors by **the same deadline**. For either target, suppose a graph with at most $2^S$ vertices covers $2^{N-d}$ positive inputs and at most $2^{N-D}$ negative inputs by $T$ bit tests. Only one timely witness is required on each covered input. For every integer $1\le D\le N$, as $R_D=D/(S+d+2)$ tends to infinity, write $G=\ln R_D$. For any fixed $\varepsilon>0$ the paper proves

$$T=\Omega_\varepsilon\left(N\frac{G^{2/3}}{(\ln G)^{2/3+\varepsilon}}\right).$$

In particular, every fixed power below 2/3 is attained. [Section 8](output/pdf/short-witnesses.pdf#page=25) proves the square-root case in the main paper. The [technical appendix](output/pdf/entropy.pdf) supplies the stronger entropy estimate under an average load constraint. This includes $D$ below $\sqrt N$. [Three returns](output/pdf/short-witnesses.pdf#page=12) use one coloring and three independent changes on disjoint coordinate pools. Resampling a uniform set is a lazy walk conditioned to choose distinct addresses. A comparison of return counts suffices. After splicing, a moment estimate on the last pool handles small changes even below the rank threshold.

[Theorem 3](output/pdf/short-witnesses.pdf#page=16) counts walks that meet at a midpoint with identical visible labels. It allows two inputs to share a label whenever mixing the relevant pools preserves reachability at the original endpoints. For graphs in which at most $2^{O(S+1)}$ distinct test words match any input between any two vertices within the deadline, it gives $T=\Omega(NG)$. A unique complete accepting walk can still have exponentially many matching words between internal vertices.

[Theorem 4](output/pdf/short-witnesses.pdf#page=18) studies the difficulty of certifying that a site occurs in few selected slot words. Along a sequence with $K=\max(1,\lceil T/N\rceil)=o(G)$, use the partition specified there. In one of the pools, at least $1/64$ of input–site pairs have load at most $1024K$ but need more than $\lfloor R_D\exp(-2\sqrt{KG})\rfloor$ input bits to certify that fact under the endpoint promise. These two obstructions do not prove an unconditional $\Omega(NG^{2/3})$ bound.

**Formal coverage.** The [Lean development](lean/WitnessCovers.lean) proves the two-color bound $\Omega(N\sqrt{\ln R_D}/\ln\ln R_D)$ from the graph assumptions for every error exponent. It also proves the [early fraction of one deterministic evaluator](output/pdf/short-witnesses.pdf#page=34), including the simple-pole estimate and all linear twists. The stronger bounds in Theorem 1 have paper proofs. Lean checks endpoint words as ordered labels, conditional entropy on a chosen bad subset, a return alternative with signed splice count, repeated Cauchy–Schwarz and the matrix moment. The finite proofs of Theorems 3 and 4 include the signed bound for grouped lists and the passage from light restrictions to the original mask. The [formalization map](FORMALIZATION.md) lists the links still missing from the three-color argument.

Any fixed linear test budget forces $S+d+2=\Omega(D)$. [Corollary 3](output/pdf/short-witnesses.pdf#page=4) gives the exceptional fraction for early positives. In a polynomial-size exact graph, for fixed $0<\alpha<1$ and $0<\lambda<2/3$, all but a $2^{-N^\alpha}$ fraction of positives require at least $N(\ln N)^\lambda$ tests on every accepting path for sufficiently large $N$. [Section 1.3](output/pdf/short-witnesses.pdf#page=6) discusses Xiao and Huang’s earlier solution to the two Jukna problems and the SCPmath working paper on distinct rereads.

[Theorem 2](output/pdf/short-witnesses.pdf#page=5) bounds prediction from the final state on uniform inputs. The same polynomial has degree four in all its input variables and supports both results. [Kernel R](https://doi.org/10.5281/zenodo.25227544) obtained a logarithmic time–space bound on a different explicit family. [Table 1 and its discussion](output/pdf/short-witnesses.pdf#page=7) derive the small-advantage consequence of that preprint and explain the overlap in methods. [Proposition 2](output/pdf/short-witnesses.pdf#page=21) specifies the advantage required for the proof without a visit table. [Claude's five-factor result](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000164-branching-program-time-space/branching-program-time-space.pdf) is another comparison for uniform prediction with small advantage. Its error-to-advantage conversion is given in Table 1.

[Corollary 5](output/pdf/short-witnesses.pdf#page=5) connects the two problems. A finite family of deterministic programs can select overlapping subsets of the inputs with witnesses by time $k$. For weights of total mass $M$ giving average weight at least one across the $2^{N-d}$ designated positives, and exponentially small uniform error by $k$, their own running time satisfies the prediction bound at ratio $N/(S+d+\log_2 M+2)$. An input-dependent choice with success probability $q$ must communicate at least $q(\min\{B,D\}-d-\log_2 11)-h_2(q)$ bits of mutual information below the stated prediction threshold. This applies to globally sound selectors. Finding a low-cost family for an arbitrary graph remains open. [Proposition 7](output/pdf/short-witnesses.pdf#page=35) gives an exact entropy estimate on domains closed under active coordinate flips. The main time bound has no such restriction. [Proposition 8](output/pdf/short-witnesses.pdf#page=37) gives a sufficient information bound for selecting a light coordinate set. The addressing example following it rules out getting that condition from load and endpoint data alone. The target and error constraints could still play a role.

[Theorem 1 of the companion](output/pdf/bjs-quadratic-coverage.pdf#page=2) estimates optimal zero-error coverage from the costs of isolating individual words in a fixed common injective code. At logarithmic word length the log-count gap is $O(\log^2 n)$ above the stated threshold and $O_\varepsilon(\log n)$ with constant fractional slack. There is no graph size constraint. [Proposition 1](output/pdf/bjs-quadratic-coverage.pdf#page=4) allows collisions and charges the part above volume $q2^n$ at most $(7/4+2/(3\sqrt n))E$, where $E$ counts all distinct false positives by the same deadline. [Proposition 5](output/pdf/bjs-quadratic-coverage.pdf#page=11) gives the exact soundness criterion. [Two codes with the same cost distribution](output/pdf/bjs-quadratic-coverage.pdf#page=3) have exact optima 0 and 17 at three tests. For ordinary binary digits at the greatest prime in $(n,2n)$ the [optimal coverage exponent](output/pdf/bjs-quadratic-coverage.pdf#page=10) is $\eta$ throughout $0<\eta\le\min\{\delta,(1-\delta)/\theta\}$ under the stated prime-interval hypothesis.

## Choose a proof development

| Command | Lean entry point | Modules | Indexed declarations | Graph applications | Dependency checks |
| --- | --- | ---: | ---: | ---: | ---: |
| `main` | [WitnessCovers](lean/WitnessCovers.lean) | 316 | [476](results/main/declarations.tsv) | 0 | 81 |
| `bjs` | [BinaryExtremes](lean/BinaryExtremes.lean) | 80 | [126](results/bjs/declarations.tsv) | [12](results/bjs/Applications.lean) | 25 |
| `all` | Both | 383 | 602 | 12 | 106 |

The two entry points share 13 modules. The module counts above cover the libraries. The quadratic and combined kernel reports count one additional object for the twelve proofs in `Applications.lean`, giving 81 and 384 objects respectively. Each index gives the section or proposition, the defining module and the fully qualified name of each result. [FORMALIZATION.md](FORMALIZATION.md) explains the mathematical scope, including the external inputs for the prime-interval results. For the main paper the [current results](results/main/current.tsv) and [earlier estimates](results/main/earlier.tsv) partition the stable index. Both are checked.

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

For each entry the driver checks the defining module, a digest of the Lean type including universe parameters, and the axioms. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. [KernelReplay.lean](scripts/KernelReplay.lean) replays safe, nonpartial declarations against the upstream environment and checks selected proof dependencies. In the combined log the 384 objects include the file of applications. All 8,340 theorem entries are roots of the axiom check. The 91 entries classified by Lean as unsafe or partial are outside the replay. The quadratic and combined checks also compile twelve graph results and compare [finite enumerations](results/bjs/finite_cases.py) with fixed counts.

## Verification record

The [main](evidence/main.json), [companion](evidence/bjs.json) and [combined](evidence/summary.json) records report checks against the pinned upstream libraries. The initial project search path contained zero project objects. All 383 modules were compiled from source in this run. The first 123 completed prerequisites were retained across a change in build concurrency. The remaining prerequisites and final root used the same locked dependencies, with a byte-checked local copy of Mathlib. Source and object digests were checked between stages. The three replays use the corresponding subsets of that single clean build, including identical objects for all 13 shared modules. The [main](evidence/main.log), [companion](evidence/bjs.log) and [application](evidence/applications.log) transcripts list the types and axioms. Kernel reports are available for [main](evidence/kernel-main.log), [bjs](evidence/kernel-bjs.log) and [all](evidence/kernel-all.log).

## Reading the source

The direct [linear-budget proof](lean/WitnessLowerBound.lean) makes the common cutoff explicit. For example, [StrongModel](lean/StrongModel.lean) converts the historical ordinary read-once model, [ShortWitness](lean/ShortWitness.lean) gives the read-bound application, and [CutoffBounds](lean/CutoffBounds.lean) gives the finite counting bound. [QuarticPrediction](lean/QuarticPrediction.lean) and [StatePrediction](lean/StatePrediction.lean) address the prediction theorem. [SquareRootTime](lean/SquareRootTime.lean) supplies the time reduction used by `SuperlinearTime.full_budget`. Its proof uses [EntropyPropagation](lean/EntropyPropagation.lean), [LogDistance](lean/LogDistance.lean) and [ProtectedExtraction](lean/ProtectedExtraction.lean). [ProtectedCoverage](lean/ProtectedCoverage.lean) gives the two fractions and every-path conclusion of Corollary 3 at the two-color cutoff. [DeterministicCover](lean/DeterministicCover.lean) proves the finite, asymptotic and randomized cover statements. [ErrorThreshold](lean/ErrorThreshold.lean) and [NineRowCutoff](lean/NineRowCutoff.lean) give the error threshold and exception example. [SubcubeEntropy](lean/SubcubeEntropy.lean) and [ComplementaryLabels](lean/ComplementaryLabels.lean) prove the sharp entropy bound and the local obstruction. [BinaryExtremes](lean/BinaryExtremes.lean) contains the two additional results for the companion.

Run `pdflatex -no-shell-escape main.tex` three times to typeset the main article. Use `pdflatex entropy.tex` separately until the contents and references stabilize. The companion uses `bjs-quadratic-coverage.tex` and includes its own bibliography. The command `python -B -X utf8 scripts/anonymous.py` writes the unsigned main source to standard output. Add `--entropy` for the technical appendix. The public repository and its history identify the author.

Both papers describe the roles of OpenAI Codex (GPT-6.3 Astra) and Undermind in their AI disclosures. [SHA256SUMS](SHA256SUMS) lists the distributed files except the checksum list itself.
