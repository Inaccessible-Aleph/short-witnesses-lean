# Mathematical consistency of the split edition

The baseline is the [signed 43-page source](https://github.com/Inaccessible-Aleph/short-witnesses-lean/blob/a865c8ce87da0ab56a47b5d1a85ab4c513b6f30e/short-witnesses-revised.tex) at commit `a865c8ce87da0ab56a47b5d1a85ab4c513b6f30e`. Its SHA-256 is `e21d36dd5d1c41746a148584ba45087fc164103af4a408304c5b4befd6c16672`.

**All 27 statements and 25 of the 26 proof bodies agree exactly.** The remaining proof has one wording change replacing an implementation identifier. The split retains 21 statements in [the main paper](main.tex) and moves six to [the companion](bjs-quadratic-coverage.tex). The comparison includes statements and calculations outside the first eight sections. It measures preservation relative to the signed text. Mathematical validity and the accuracy of citations still require reading the proofs and their sources.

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
| Lemma 5 | `cert` | 1432 | Main Lemma 5 | [1167](main.tex#L1167) | Equal | `7202ed6173122e2d` |
| Lemma 6 | `clockfinite` | 1753 | Main Lemma 6 | [1488](main.tex#L1488) | Equal | `c6932ad6d96a0dfe` |
| Lemma 7 | `gridlemma` | 1923 | Main Lemma 7 | [1658](main.tex#L1658) | Equal | `cf84dfb22cad7a9f` |
| Lemma 8 | `selectdistance` | 1964 | Main Lemma 8 | [1699](main.tex#L1699) | Equal | `a17383c8bfbec842` |
| Lemma 9 | `finiteinterval` | 2208 | Main Lemma 9 | [1941](main.tex#L1941) | Equal | `5f8b6ffc7758b026` |
| Proposition 5 | `prefix` | 2408 | Main Proposition 5 | [2015](main.tex#L2015) | Equal | `c2d230c01a82d5ec` |
| Proposition 6 | `unit` | 2456 | Main Proposition 6 | [2064](main.tex#L2064) | Equal | `2863a5f54faf23dd` |
| Proposition 7 | `codeupper` | 2763 | Companion Proposition 1 | [264](bjs-quadratic-coverage.tex#L264) | Equal | `2140dc572b840d34` |
| Proposition 8 | `codetight` | 2975 | Companion Proposition 2 | [478](bjs-quadratic-coverage.tex#L478) | Equal | `9d1be538efd784ec` |
| Proposition 9 | `digittight` | 3057 | Companion Proposition 3 | [562](bjs-quadratic-coverage.tex#L562) | Equal | `652619ea9a7c92b1` |
| Proposition 10 | `digitsep` | 3117 | Companion Proposition 4 | [622](bjs-quadratic-coverage.tex#L622) | Equal | `39a3c09922aab766` |
| Proposition 11 | `priced` | 3156 | Companion Proposition 5 | [662](bjs-quadratic-coverage.tex#L662) | Equal | `a2787c33311b706d` |
| Proposition 12 | `emptyedge` | 3193 | Companion Proposition 6 | [699](bjs-quadratic-coverage.tex#L699) | Equal | `429d1200baeb304e` |

## Proof text and mathematics

* **Proof bodies.** The script checks all 26 bodies as a multiset. In the proof beginning at baseline line 1986, the wording referring to `Strong.select_size` now reads “The formal proof maximizes” before the same matching count. This is the only change inside a proof body. The two digests are recorded separately. The proofs of Corollaries 3 and 4 moved intact to §§8.3 and 6.3. Their links target the proof headings on physical pages 22 and 13. The quartic definition and all 19 macro and theorem declaration lines remain unchanged.
* **Arguments outside proof environments.** Ten source spans protect the mathematical blocks of §§3–8, the finite interval calculation, Appendix A.1–A.3 and Appendix B. The replay argument in §7 is included. In the protected blocks the script applies only the literal substitutions in `EDITS` to the baseline (including the two revised A.3 attribution sentences). The separate test for the end of Appendix B allows only removal of the implementation name.
* **Formulas.** The comparison removes the two relocated proofs from the ordered cores only after checking both in full. All 949 formula tokens in §§3–8 and all 123 in B agree with the baseline in order. A.1–A.3 has 114 following removal of the draft's parameter label. C has 94 following the height correction and explicit definition. A token is an entire formula environment or delimited expression. The companion retains the 491 tokens from A.4 in order, including six protected prose blocks. The combined multiset of numbered equation and align environments is unchanged.
* **Two targeted checks.** Equation (23) is the square-root estimate, with the label `oldStep`. Both references in Appendix B resolve to it on printed page 19. The time grid is unnumbered. Appendix C.1 now states A_q = 2^(2q+16) and M = 2^(A_q). This agrees with §9.2 and the [formal height and interval](lean/SemanticScale.lean#L34-L78). The old H(q) was undefined.
* **Model and scope.** Theorem 1 bounds all accepted negatives. Corollaries 2 and 3 use short errors at one common deadline and distinguish cube mass from conditional mass. Prediction uses uniform input and the same time cap for every independent seed. The companion counts legal field inputs, and the analytic short-interval premise remains explicit. The [formalization map](FORMALIZATION.md) describes these boundaries.
* **No new verification run.** All 347 files under `lean/` and `validation/` match the parent commit byte for byte. The 330 source digests match [the archived record](validation/verified.json). The [index by paper](editorial/statement-map.tsv) contains 131 main-paper and 82 companion entries, plus a separate [file of six applications](validation/Applications.lean) for the companion. These are classifications of the existing evidence.
* **Review copy.** The script regenerates the complete review source. It substitutes local archive instructions for the public repository and branch in §9.4. The title page suppresses the author, affiliation, email and date. The PDF author field is empty.

## References and numbering

The two papers retain 29 of the original 30 sources. The main paper uses 24 and the companion uses six. Only the main text drops the SCPmath aside and narrows the BJS links to the three cited results. The companion's entry keeps the original locators. The only shared entry is Beame, Jayram and Saks. The comparison also checks unique cross-reference labels, coverage of citation keys and the absence of dangling source references.

| Old number | Subject | Main | Companion |
| --- | --- | --- | --- |
| [2] | Baker, Harman and Pintz | — | [1] |
| [3] | Beame, Jayram and Saks | [2] | [2] |
| [9] | Ellis | — | [3] |
| [19], [20] | Li | — | [4], [5] |
| [23] | Meshulam | — | [6] |
| [28] | Xiao and Huang | [23] | — |
| [29] | SCPmath dated working paper | — | — |
| [30] | Zhou and Li | [24] | — |

The [version record](PROVENANCE.md) explains the distinct scopes of the SCPmath working paper and arXiv:2612.42041v1. The matrix manuscript remains unpublished. Its fingerprint is confined to the version record. The paper includes its required interpolation argument.

## Typesetting and links

The signed and anonymous sources were each rebuilt with three pdfLaTeX passes in separate empty directories with shell escape disabled. The companion retains its previous three-pass build. All three sources are single-column 11 pt articles on US Letter with one-inch margins. The final logs contain no warnings, missing characters, overfull boxes, underfull boxes or unresolved references. The rendered pages use black text and rules with pure blue linked text.

| Copy | Pages | Fonts embedded | Internal links | External links | Equation links checked |
| --- | ---: | ---: | ---: | ---: | ---: |
| Main | 32 | 22 | 209 | 50 | 56 |
| Anonymous | 32 | 22 | 209 | 47 | 56 |
| Companion | 9 | 19 | 30 | 18 | 3 |

Each internal destination resolved to its named page. Each equation link agreed with the source reference and auxiliary label in reading order. The two Appendix B references target the square-root alternative (23). The hypothesis of (24) begins with N. The companion numbers the former (26)–(27) as (1)–(2). External link counts describe PDF annotations. They do not certify availability of remote sites.

All 64 pages of the main and review copies were rasterized again. The companion PDF and its nine rendered pages are unchanged. The signed and review copies differ visually only on physical pages 1 and 24. Physical page 5 contains Table 1. Page 10 finishes the proof without a sampling table, and §6 starts on page 11. These page counts include the title page.
