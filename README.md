# Short Witnesses and State Prediction in Boolean Branching Programs

Jiale Tang · Southern University of Science and Technology · 1 January 2027

| Paper | PDF | Standalone LaTeX |
| --- | --- | --- |
| Short Witnesses and State Prediction in Boolean Branching Programs | [51 pages](output/pdf/short-witnesses.pdf) | [main.tex](main.tex) |
| Conditional Entropy of Ordered Certificates (technical appendix to Theorem 1) | [124 pages](output/pdf/entropy.pdf) | [entropy.tex](entropy.tex) |
| Bit-Test Coverage for the Beame–Jayram–Saks Quadratic | [12 pages](output/pdf/bjs-quadratic-coverage.pdf) | [bjs-quadratic-coverage.tex](bjs-quadratic-coverage.tex) |

[Statement comparison](COMPARISON.md) · [Formalization map](FORMALIZATION.md) · [Contribution record](PROVENANCE.md)

## Results

[Theorem 1](output/pdf/short-witnesses.pdf#page=2) charges successes and errors by **the same deadline**. For either target, suppose a graph with at most $2^S$ vertices covers a set of $2^{N-d}$ positive inputs and at most $2^{N-D}$ negative inputs by $T$ bit tests. Only one timely witness is required on each covered input. For every integer $1\le D\le N$, as $R_D=D/(S+d+2)$ tends to infinity, write $G=\ln R_D$. For any fixed $\varepsilon>0$ the paper proves

$$T=\Omega_\varepsilon\left(N\frac{G^{2/3}}{(\ln G)^{2/3+\varepsilon}}\right).$$

This attains every fixed power below $2/3$. The [technical appendix](output/pdf/entropy.pdf) proves the entropy estimate for an average load constraint. [Section 4](output/pdf/short-witnesses.pdf#page=11) of the article gives a shorter proof of $T=\Omega(N\sqrt G)$ using [Section 8](output/pdf/short-witnesses.pdf#page=27). It couples one coloring to three returns on disjoint coordinate pools. A lazy walk with distinct addresses has the resampling law. Comparing it with sampling with replacement allows the use of a row moment even when $D<\sqrt N$.

[Theorem 3](output/pdf/short-witnesses.pdf#page=16) measures the uncertainty of visible labels given the actual midpoint of a walk. In the regime $K=\max(1,\lceil T/N\rceil)=o(G)$ one pool and a set of starts work against every list predictor. At length $s$ the squared success probability is at most $L\exp(-s(G/7-O(K)))$ for mean list size $L$ over the entire cube. Keeping one label at a coincidence and choosing colors a second time improves $1/7$ to $5/34$ with at least a thirty-second of the starts. [Proposition 9](output/pdf/short-witnesses.pdf#page=44) credits the entropy of randomizing the witness itself. A common set of starts works for all admissible laws and all triples of lists in its joint prediction bound. Theorem 3 also gives $T=\Omega(NG)$ when at most $\exp((S+d+2)R_D^{1/4})$ distinct test words match any input between any two vertices with at most $\lceil T/p\rceil$ tests, where $p=\lfloor\sqrt{R_D}\rfloor$. Uniqueness of the complete accepting walk does not ensure this local condition.

[Proposition 10](output/pdf/short-witnesses.pdf#page=47) only asks for names certifying that two sets of strings can be combined. The words themselves may vary across a rectangle. Even with the full endpoint class and independent uniform strings, a sound assignment of names has high conditional mutual information about the hidden strings. [Proposition 11](output/pdf/short-witnesses.pdf#page=48) compares the sets of available words at three perturbed inputs. Two sets always share the original word in each slot. Yet even choosing the best pair separately in each slot leaves an exponentially small product of normalized intersection sizes with high probability when $K=o(G)$.

[Theorem 4](output/pdf/short-witnesses.pdf#page=20) studies the difficulty of certifying that a site occurs in few selected slot words. The two list bounds, the random record estimate and the low-load obstruction hold for the same partition with $\lceil e^{cK}\rceil$ slots for a sufficiently large absolute $c$ when $K=o(G)$. In one of the pools, at least $1/64$ of input–site pairs have load at most $1024K$ but need more than $\lfloor R_D\exp(-2cK)\rfloor$ input bits to certify that fact under the endpoint promise. [Proposition 8](output/pdf/short-witnesses.pdf#page=39) asks how much information is needed to choose many coordinates with a light load tail. A general $\Omega(NG^{2/3})$ bound remains open.

**Formal coverage.** [SquareRootDeadline](lean/SquareRootDeadline.lean) proves Theorem 1(i)–(ii) from the graph assumptions with a common deadline, either target and the full range of $D$. The logarithmically weaker two-color proof is also included. The supplement proves the finite inequalities of Theorems 3–4 and Propositions 8–10, and the [early fraction for a deterministic evaluator](output/pdf/short-witnesses.pdf#page=35), including the simple-pole estimate with linear twists. The stronger rate in Theorem 1(iii) and its consequences beyond the square-root range rely on the written proof. See the [formalization map](FORMALIZATION.md) for the precise statements and dependencies.

Any fixed linear test budget forces $S+d+2=\Omega(D)$. [Corollary 3](output/pdf/short-witnesses.pdf#page=4) gives the exceptional fraction for early positives. In a polynomial-size exact graph, for fixed $0<\alpha<1$ and $0<\lambda<2/3$, all but a $2^{-N^\alpha}$ fraction of positives require at least $N(\ln N)^\lambda$ tests on every accepting path for sufficiently large $N$. [Section 1.3](output/pdf/short-witnesses.pdf#page=6) and [Appendix A.6](output/pdf/short-witnesses.pdf#page=44) compare earlier solutions of the two Jukna problems by [Pothula](https://github.com/abhinavrdy4/semantic-readonce-nbp-lower-bound/blob/e3fa65990f98b188499cf9ff82b5f898f859a976/Semantic.lean) and [Xiao and Huang](https://arxiv.org/abs/2612.38952v2), and the SCPmath manuscript on distinct rereads.

[Theorem 2](output/pdf/short-witnesses.pdf#page=4) bounds prediction from the final state on uniform inputs. The same polynomial has degree four in all its input variables and supports both results. [Kernel R](https://doi.org/10.5281/zenodo.25227544) obtained a logarithmic time–space bound on a different explicit family. [Table 1](output/pdf/short-witnesses.pdf#page=43) derives the small-advantage consequence of that preprint and explains the overlap in methods. [Proposition 2](output/pdf/short-witnesses.pdf#page=23) specifies the advantage required for the proof without a visit table. [Claude's five-factor result](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000164-branching-program-time-space/branching-program-time-space.pdf) is another comparison for uniform prediction with small advantage. Its error-to-advantage conversion is given in Table 1.

[Corollary 5](output/pdf/short-witnesses.pdf#page=5) connects the two problems. A finite family of deterministic programs can select overlapping subsets of the inputs with witnesses by time $k$. For weights of total mass $M$ giving average weight at least one across the $2^{N-d}$ designated positives, and exponentially small uniform error by $k$, their own running time satisfies the prediction bound at ratio $N/(S+d+\log_2 M+2)$. An input-dependent choice with success probability $q$ must communicate at least $q(\min\{B,D\}-d-\log_2 11)-h_2(q)$ bits of mutual information below the stated prediction threshold. This applies to globally sound selectors. Finding a low-cost family for an arbitrary graph remains open. [Proposition 7](output/pdf/short-witnesses.pdf#page=37) gives an exact entropy estimate on domains closed under active coordinate flips. The main time bound has no such restriction.

[Theorem 1 of the companion](output/pdf/bjs-quadratic-coverage.pdf#page=2) estimates optimal zero-error coverage from the costs of isolating individual words in a fixed common injective code. At logarithmic word length the log-count gap is $O(\log^2 n)$ above the stated threshold and $O_\varepsilon(\log n)$ with constant fractional slack. There is no graph size constraint. [Proposition 1](output/pdf/bjs-quadratic-coverage.pdf#page=4) allows collisions and charges the part above volume $q2^n$ at most $(7/4+2/(3\sqrt n))E$, where $E$ counts all distinct false positives by the same deadline. [Proposition 5](output/pdf/bjs-quadratic-coverage.pdf#page=11) gives the exact soundness criterion. [Two codes with the same cost distribution](output/pdf/bjs-quadratic-coverage.pdf#page=3) have exact optima 0 and 17 at three tests. For ordinary binary digits at the greatest prime in $(n,2n)$ the [optimal coverage exponent](output/pdf/bjs-quadratic-coverage.pdf#page=10) is $\eta$ throughout $0<\eta\le\min\{\delta,(1-\delta)/\theta\}$ under the stated prime-interval hypothesis.

## Choose a proof development

| Command | Lean entry point | Modules | Indexed declarations | Graph applications | Dependency checks |
| --- | --- | ---: | ---: | ---: | ---: |
| `main` | [SlotRectangles](lean/SlotRectangles.lean) | 330 | [827](results/main/declarations.tsv) | 0 | 138 |
| `bjs` | [BinaryExtremes](lean/BinaryExtremes.lean) | 80 | [126](results/bjs/declarations.tsv) | [12](results/bjs/Applications.lean) | 25 |
| `all` | Both | 397 | 953 | 12 | 163 |

The two entry points share 13 modules. The module counts above cover the libraries. The quadratic and combined kernel reports count one additional object for the twelve proofs in `Applications.lean`, giving 81 and 398 objects respectively. Each index gives the section or proposition, the defining module and the fully qualified name of each result. [FORMALIZATION.md](FORMALIZATION.md) explains the mathematical scope, including the external inputs for the prime-interval results. For the main paper the [current results](results/main/current.tsv) and [earlier estimates](results/main/earlier.tsv) partition the stable index. Both are checked.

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

For each entry the driver checks the defining module, a digest of the Lean type including universe parameters, and the axioms. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. [KernelReplay.lean](scripts/KernelReplay.lean) replays safe, nonpartial declarations against the upstream environment and checks selected proof dependencies. In the combined log the 398 objects include the file of applications. Every theorem entry is a root of the axiom check. The replay reports unsafe or partial declarations separately. The quadratic and combined checks also compile twelve graph results and compare [finite enumerations](results/bjs/finite_cases.py) with fixed counts.

## Verification record

The [main](evidence/main.json), [companion](evidence/bjs.json) and [combined](evidence/summary.json) records report checks against the pinned upstream libraries. The initial project search path contained zero project objects. The combined run compiles all 397 modules from source with two workers. For the individual runs we used separate empty project directories and the same pinned upstream libraries. The [main](evidence/main.log), [companion](evidence/bjs.log) and [application](evidence/applications.log) transcripts list the types and axioms. Kernel reports are available for [main](evidence/kernel-main.log), [bjs](evidence/kernel-bjs.log) and [all](evidence/kernel-all.log).

## Reading the source

Start with [SquareRootDeadline](lean/SquareRootDeadline.lean) and its theorem `three_return_bound`. [WitnessCovers](lean/WitnessCovers.lean) constructs the ordered endpoint class. [ThreePoolMoments](lean/ThreePoolMoments.lean) proves simultaneous return and cancels the signed splice. For the structural results, [EndpointRestrictions](lean/EndpointRestrictions.lean) gives the per-slot mixing rule, [MidpointLists](lean/MidpointLists.lean) gives the list bound, [RandomWitnesses](lean/RandomWitnesses.lean) treats joint laws and [RecordPrediction](lean/RecordPrediction.lean) bounds simultaneous prediction. [EndpointComplexity](lean/EndpointComplexity.lean) derives the logarithmic time bound from the word cap and chooses the common slots for Theorems 3 and 4. [SpliceInformation](lean/SpliceInformation.lean) proves the conditional information bound for certifying a splice. [SlotRectangles](lean/SlotRectangles.lean) proves the agreement bound and its extension to weighted lists.

The direct [linear-budget proof](lean/WitnessLowerBound.lean) makes the common cutoff explicit. For example, [StrongModel](lean/StrongModel.lean) converts the historical ordinary read-once model, [ShortWitness](lean/ShortWitness.lean) gives the read-bound application, and [CutoffBounds](lean/CutoffBounds.lean) gives the finite counting bound. [QuarticPrediction](lean/QuarticPrediction.lean) and [StatePrediction](lean/StatePrediction.lean) address the prediction theorem. [DeterministicCover](lean/DeterministicCover.lean) proves the finite, asymptotic and randomized cover statements. [ErrorThreshold](lean/ErrorThreshold.lean) and [NineRowCutoff](lean/NineRowCutoff.lean) give the error threshold and exception example. [SubcubeEntropy](lean/SubcubeEntropy.lean) and [ComplementaryLabels](lean/ComplementaryLabels.lean) prove the sharp entropy bound and the local obstruction. [BinaryExtremes](lean/BinaryExtremes.lean) contains the two additional results for the companion.

Run `pdflatex -no-shell-escape main.tex` three times to typeset the main article. Use `pdflatex entropy.tex` separately until the contents and references stabilize. The companion uses `bjs-quadratic-coverage.tex` and includes its own bibliography. The command `python -B -X utf8 scripts/anonymous.py` writes the unsigned main source to standard output. Add `--entropy` for the technical appendix. The public repository and its history identify the author.

Both papers describe the roles of OpenAI Codex (GPT-6.3 Astra) and Undermind in their AI disclosures. [SHA256SUMS](SHA256SUMS) lists the distributed files except the checksum list itself.
