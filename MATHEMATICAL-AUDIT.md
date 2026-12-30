# Mathematical consistency of the split edition

The baseline is the [signed 43-page source](https://github.com/Inaccessible-Aleph/short-witnesses-lean/blob/a865c8ce87da0ab56a47b5d1a85ab4c513b6f30e/short-witnesses-revised.tex) at commit `a865c8ce87da0ab56a47b5d1a85ab4c513b6f30e`. Its SHA-256 is `e21d36dd5d1c41746a148584ba45087fc164103af4a408304c5b4befd6c16672`.

**All 27 statements and 26 proof bodies agree exactly.** The split retains 21 statements in [the main paper](main.tex) and moves six to [the companion](bjs-quadratic-coverage.tex). The comparison includes statements and calculations outside the first eight sections. It measures preservation relative to the signed text. Mathematical validity and the accuracy of citations still require reading the proofs and their sources.

## How to reproduce the comparison

Run from a full Git clone with Python 3.10 or later. No Lean or TeX installation is needed for the text comparison.

```sh
python -B -X utf8 editorial/paper_audit.py
python -B -X utf8 editorial/paper_audit.py --json
```

For a shallow clone supply `--baseline /path/to/old/short-witnesses-revised.tex` from the commit above. Supply `--anonymous /path/to/short-witnesses-anonymous.tex` for the review comparison. [The script](editorial/paper_audit.py) first authenticates the baseline digest. [The result](editorial/audit.json) records full SHA-256 digests, the original and new line numbers, and the ordered blocks. File reads normalize CRLF to LF. Line numbers start at one.

## Statement ledger

Each row compares the full environment including its type, optional heading, label, hypotheses, quantifiers and conclusion. The equality check uses the text directly. The last column abbreviates the digest of that text. Main-paper counters retain their values. Each companion proposition has its own local number.

| Original | Label | Old line | Destination | New line | Check | SHA-256 prefix |
| --- | --- | ---: | --- | ---: | --- | --- |
| Theorem 1 | `thmb` | 176 | Main Theorem 1 | [141](main.tex#L141) | Equal | `b83dc6715da0480e` |
| Corollary 1 | `jukna` | 194 | Main Corollary 1 | [158](main.tex#L158) | Equal | `5ff4a05647d611a2` |
| Corollary 2 | `time` | 233 | Main Corollary 2 | [192](main.tex#L192) | Equal | `539a5518d6f8cb95` |
| Corollary 3 | `early` | 255 | Main Corollary 3 | [211](main.tex#L211) | Equal | `f1bec8e3154bbac1` |
| Theorem 2 | `thma` | 316 | Main Theorem 2 | [254](main.tex#L254) | Equal | `6fdb89b761f59ae5` |
| Corollary 4 | `rand` | 332 | Main Corollary 4 | [270](main.tex#L270) | Equal | `09c0fde779726ea1` |
| Lemma 1 | `rank` | 779 | Main Lemma 1 | [508](main.tex#L508) | Equal | `dcdcab9df17bde10` |
| Lemma 2 | `free` | 801 | Main Lemma 2 | [530](main.tex#L530) | Equal | `e3ca26521532a6a6` |
| Lemma 3 | `degree` | 817 | Main Lemma 3 | [546](main.tex#L546) | Equal | `79b13aaa8b7b8b47` |
| Lemma 4 | `pair` | 869 | Main Lemma 4 | [598](main.tex#L598) | Equal | `684fd30eb870e90b` |
| Proposition 1 | `oneRecord` | 1064 | Main Proposition 1 | [793](main.tex#L793) | Equal | `5f5a867b5b485ae4` |
| Proposition 2 | `without` | 1091 | Main Proposition 2 | [820](main.tex#L820) | Equal | `2f3724fb25b86682` |
| Proposition 3 | `normalize` | 1149 | Main Proposition 3 | [878](main.tex#L878) | Equal | `d1fc6915efda2988` |
| Proposition 4 | `scale` | 1242 | Main Proposition 4 | [971](main.tex#L971) | Equal | `029f7a410c406840` |
| Lemma 5 | `cert` | 1432 | Main Lemma 5 | [1159](main.tex#L1159) | Equal | `7202ed6173122e2d` |
| Lemma 6 | `clockfinite` | 1753 | Main Lemma 6 | [1480](main.tex#L1480) | Equal | `c6932ad6d96a0dfe` |
| Lemma 7 | `gridlemma` | 1923 | Main Lemma 7 | [1650](main.tex#L1650) | Equal | `cf84dfb22cad7a9f` |
| Lemma 8 | `selectdistance` | 1964 | Main Lemma 8 | [1691](main.tex#L1691) | Equal | `a17383c8bfbec842` |
| Lemma 9 | `finiteinterval` | 2208 | Main Lemma 9 | [1919](main.tex#L1919) | Equal | `5f8b6ffc7758b026` |
| Proposition 5 | `prefix` | 2408 | Main Proposition 5 | [2012](main.tex#L2012) | Equal | `c2d230c01a82d5ec` |
| Proposition 6 | `unit` | 2456 | Main Proposition 6 | [2061](main.tex#L2061) | Equal | `2863a5f54faf23dd` |
| Proposition 7 | `codeupper` | 2763 | Companion Proposition 1 | [264](bjs-quadratic-coverage.tex#L264) | Equal | `2140dc572b840d34` |
| Proposition 8 | `codetight` | 2975 | Companion Proposition 2 | [478](bjs-quadratic-coverage.tex#L478) | Equal | `9d1be538efd784ec` |
| Proposition 9 | `digittight` | 3057 | Companion Proposition 3 | [562](bjs-quadratic-coverage.tex#L562) | Equal | `652619ea9a7c92b1` |
| Proposition 10 | `digitsep` | 3117 | Companion Proposition 4 | [622](bjs-quadratic-coverage.tex#L622) | Equal | `39a3c09922aab766` |
| Proposition 11 | `priced` | 3156 | Companion Proposition 5 | [662](bjs-quadratic-coverage.tex#L662) | Equal | `a2787c33311b706d` |
| Proposition 12 | `emptyedge` | 3193 | Companion Proposition 6 | [699](bjs-quadratic-coverage.tex#L699) | Equal | `429d1200baeb304e` |

## Proof text and mathematics

* **Environments.** All 26 proof bodies agree as a multiset with multiplicity. Proof headings can name the result after relocation. In particular the proofs of Corollaries 3 and 4 move intact to §§9.3 and 9.4. The original quartic definition and all 19 lines declaring macros or theorem environments agree in the applicable sources.
* **Arguments outside proof environments.** Ten ordered source spans cover the mathematical blocks of §§3–8, the finite interval calculation, Appendix A.1–A.3 and Appendix B. The replay argument in §7 is included. The separate test for the end of Appendix B allows only removal of the implementation name. The seven transitions in §§3–8 are excluded from the contiguous-text test and included in the formula test.
* **Formulas.** The ordered sequences of inline and displayed TeX math agree in §§3–8 (949 tokens), A.1–A.3 (115), B (123) and the two sections now in C (93). Each token here is an entire formula environment or delimited expression. The companion retains all 491 tokens of the old A.4 in order, with new framing material allowed. Six contiguous blocks protect the accompanying prose. The combined multiset of numbered equation and align environments is unchanged.
* **Model and scope.** Theorem 1 bounds all accepted negatives. Corollaries 2 and 3 use short errors at one common deadline and distinguish cube mass from conditional mass. Prediction uses uniform input and the same time cap for every independent seed. The companion counts legal field inputs, and the analytic short-interval premise remains explicit. The [formalization map](FORMALIZATION.md) describes these boundaries.
* **No new verification run.** All 347 files under `lean/` and `validation/` match the parent commit byte for byte. The 330 source digests match [the archived record](validation/verified.json). The [index by paper](editorial/statement-map.tsv) contains 131 main-paper and 82 companion entries. The [six applications](validation/Applications.lean) for the companion are counted separately. These are classifications of the existing evidence.
* **Review copy.** From the abstract to the final bibliography, the review copy matches the main paper after dropping the identifying hyperlink from the words “Lean supplement”. The title page suppresses the author, affiliation, email and date. The PDF author field is empty.

## References and numbering

The original 30 bibliography entries are preserved verbatim across the pair. The main paper uses 25 and the companion uses six. The only shared entry is Beame, Jayram and Saks. The comparison also checks unique cross-reference labels, coverage of citation keys and the absence of dangling source references.

| Old number | Subject | Main | Companion |
| --- | --- | --- | --- |
| [2] | Baker, Harman and Pintz | — | [1] |
| [3] | Beame, Jayram and Saks | [2] | [2] |
| [9] | Ellis | — | [3] |
| [19], [20] | Li | — | [4], [5] |
| [23] | Meshulam | — | [6] |
| [28] | Xiao and Huang | [23] | — |
| [29] | SCPmath dated working paper | [24] | — |

The [version record](PROVENANCE.md) explains the distinct scopes of the SCPmath working paper and arXiv:2612.42041v1. The matrix manuscript remains unpublished. Its fingerprint is confined to the version record. The paper includes its required interpolation argument.

## Typesetting and links

Three pdfLaTeX passes used a fresh directory per paper with shell escape disabled. All three sources are single-column 11 pt articles on US Letter with one-inch margins. The final logs contain no warnings, missing characters, overfull boxes, underfull boxes or unresolved references. The rendered pages use black text and rules with pure blue linked text.

| Copy | Pages | Fonts embedded | Internal links | External links | Equation links checked |
| --- | ---: | ---: | ---: | ---: | ---: |
| Main | 32 | 22 | 206 | 54 | 56 |
| Anonymous | 32 | 22 | 206 | 52 | 56 |
| Companion | 9 | 19 | 30 | 18 | 3 |

Each internal destination resolved to its named page. Each equation link agreed with the source reference and auxiliary label in reading order. The two Appendix B references target the square-root alternative (23). The hypothesis of (24) begins with N. The companion numbers the former (26)–(27) as (1)–(2). External link counts describe PDF annotations. They do not certify availability of remote sites.

All 73 pages were rasterized. The signed and review copies differ visually only on physical pages 1 and 22. Physical page 5 contains Table 1. Page 10 finishes the proof without a sampling table, and §6 starts on page 11. These page counts include the title page.
