"""Check the two papers against the signed 43-page source. Python 3.10+."""
from __future__ import annotations
import argparse
import collections
import hashlib
import json
from pathlib import Path
import re
import subprocess
from anonymous import anonymous

BASE = 'a865c8ce87da0ab56a47b5d1a85ab4c513b6f30e'
SOURCE = 'short-witnesses-revised.tex'
BASE_SHA = 'e21d36dd5d1c41746a148584ba45087fc164103af4a408304c5b4befd6c16672'
ENVS = ('theorem', 'corollary', 'lemma', 'proposition')
ROOT = Path(__file__).resolve().parent.parent


def read(path):
    return path.read_bytes().decode('utf-8').replace('\r\n', '\n')


def sha(text):
    return hashlib.sha256(text.encode('utf-8')).hexdigest()


def check(condition, message):
    if not condition:
        raise ValueError(message)


def line(text, offset):
    return text.count('\n', 0, offset) + 1


def statements(text):
    nums = collections.Counter()
    out = {}
    for m in re.finditer(r'\\begin\{(' + '|'.join(ENVS) + r')\}.*?\\end\{\1\}', text, re.S):
        env = m[1]
        nums[env] += 1
        key = re.search(r'\\label\{([^}]+)\}', m[0])[1]
        check(key not in out, 'Duplicate label ' + key)
        out[key] = (env, nums[env], m[0], line(text, m.start()))
    return out


def proofs(text):
    return [(m[1], line(text, m.start())) for m in re.finditer(
        r'\\begin\{proof\}(?:\[[^\n]*\])?\n(.*?)\\end\{proof\}', text, re.S)]


def maths(text):
    # Ordered formula tokens. Nested aligned environments are carried by the outer display.
    return [m[0] for m in re.finditer(
        r'(?<!\\)\\\(.*?\\\)|(?<!\\)\\\[.*?\\\]|\\begin\{(equation|align|gather|multline)\*?\}.*?\\end\{\1\*?\}', text, re.S)]


def citations(text):
    return {v.strip() for m in re.finditer(r'\\cite(?:\[[^\]]*\])?\{([^}]+)\}', text)
            for v in m[1].split(',')}


def bibliography(text):
    return {m[1]: m[0].strip() for m in re.finditer(
        r'\\bibitem\{([^}]+)\}.*?(?=\\bibitem\{|\\end\{thebibliography\})', text, re.S)}


# Exact before/after pairs, in order: implementation identifier, manuscript
# attribution, unit weights, and the discrete height notation in Appendix C.1.
EDITS = (
    (r"""Lean's
\code{Strong.select\_size} instead maximizes""",
     r"""The formal proof maximizes"""),
    (r"""We derive row three of Table~\ref{baselines} for the member \(f=1,g=0\)
of Theorem 3.1 of the internal draft in Section~\ref{prior}.
This comparison uses BSSV's
Theorem~6.3 as an external theorem. Neither the larger space of
quadratics there nor its dimension is needed.""",
     r"""We derive the third row of Table~\ref{baselines} for the quadratic
from the unpublished matrix manuscript mentioned in
Section~\ref{prior}. We give the construction here and apply the
time--space tradeoff of Beame, Saks, Sun and Vee~\cite[Theorem~6.3]{bssv}."""),
    (r"""least \(s/32\) by Lemma~\ref{rank}. This uses only the first kernel
of the precursor on disjoint sets and with unit weights.""",
     r"""least \(s/32\) by Lemma~\ref{rank} with unit row weights."""),
    (r"""Put \(S=2^{q+8}(q+8)\), \(M=2^{H(q)}\), and""",
     r"""With \(A_q=2^{2q+16}\) as in Section~\ref{integers}, put
\(S=2^{q+8}(q+8)\), \(M=2^{A_q}\), and"""),
)


def revised(text):
    for before, after in EDITS:
        text = text.replace(before, after)
    return text


def compare(old, main, companion, anon=None):
    check(sha(old) == BASE_SHA, 'Baseline source does not match the recorded version')
    # Match definitions as well as their uses inside unchanged formulas.
    def definitions(s):
        return [l for l in s.splitlines() if l.startswith(
            (r'\newcommand', r'\newtheorem', r'\DeclareMathOperator', r'\def'))]

    for doc in (main, companion):
        check(definitions(old) == definitions(doc), 'Macro or theorem declarations')
    for doc in (main, companion):
        check('6893bad014a0bc16' not in doc, 'Internal fingerprint in the paper')
        check(not re.search(r'\\code\{[A-Za-z]+\.[A-Za-z]+\.', doc), 'Qualified code name in article')
    check('scripts/verify.py main --fetch' in main, 'Main reproduction command')
    check('scripts/verify.py bjs --fetch' in companion, 'Companion reproduction command')
    a, b, c = map(statements, (old, main, companion))
    check(len(a) == 27 and len(b) == 21 and len(c) == 6, 'Unexpected statement count')
    check(not b.keys() & c.keys() and a.keys() == b.keys() | c.keys(), 'Statement labels')
    data = []
    for key, (env, n, body, at) in a.items():
        part, table = ('main', b) if key in b else ('companion', c)
        e, num, other, start = table[key]
        check(other == body and e == env and num == (n if part == 'main' else n - 6),
              'Changed statement or numbering for ' + key)
        data.append(dict(label=key, kind=env, before=n, after=num, paper=part,
                         baseline_line=at, new_line=start, sha256=sha(body)))
    for before, after in EDITS:
        check(old.count(before) == main.count(after) == 1 and before not in main,
              'Unexpected revision near ' + before[:24])
    old_proofs = proofs(old)
    observed = [(s, part, at) for part, doc in [('main', main), ('companion', companion)]
                for s, at in proofs(doc)]
    seen = {sha(s): (part, at) for s, part, at in observed}
    check(len(old_proofs) == len(seen) == 26 and
          collections.Counter(revised(s) for s, _ in old_proofs) ==
          collections.Counter(s for s, _, _ in observed), 'Changed or missing proof body')
    proof_data = [dict(baseline_line=i, paper=seen[sha(revised(s))][0],
                       new_line=seen[sha(revised(s))][1], baseline_sha256=sha(s),
                       sha256=sha(revised(s)), identical=(s == revised(s)))
                  for s, i in old_proofs]
    check(sum(p['identical'] for p in proof_data) == 25, 'Proof wording exception')
    lines = old.splitlines()

    def span(start, end):
        return '\n'.join(lines[start - 1:end]).strip()

    # Protect arguments outside proof environments, e.g. the replay in Section 7.
    # The two corollary proofs moved in full and are checked above and below.
    core = main
    for name, head, next_head in [('rand', 'Eliminating the sampling parameters', 'Cancellation for one fixed record'),
                                  ('early', 'Finite bounds for a growing time multiplier', 'Finite statements and formal verification')]:
        marker = (r'\begin{proof}[\phantomsection\label{proof' + name +
                  r'}Proof of Corollary~\ref{' + name + '}]')
        check(core.count(marker) == 1, 'Proof target ' + name)
        start = core.index(marker)
        stop = core.index(r'\end{proof}', start) + len(r'\end{proof}')
        check(core.index(r'\subsection{' + head + '}') < start < stop <
              core.index(r'\section{' + next_head + '}'), 'Proof placement ' + name)
        # Leave the original paragraph break in place.
        core = core[:start] + core[stop:].lstrip('\n')
    protected = []
    offset = 0
    for lo, hi in [(779,883), (888,998), (1001,1132), (1138,1303), (1311,1420),
                   (1430,1736), (1742,2118), (2208,2219), (2535,2668), (3225,3358)]:
        part = revised(span(lo, hi))
        pos = core.find(part, offset)
        check(pos >= 0, 'Changed protected text at original lines %d-%d' % (lo, hi))
        protected.append(dict(start=lo, end=hi, sha256=sha(part)))
        offset = pos + len(part)
    # The final sentence of the original is an implementation pointer.
    final_b, marker, _ = span(3359, 3360).partition(r' This is the check \code{')
    check(marker, 'Final implementation pointer in the baseline')
    check(final_b.rstrip() in core[offset:], 'Appendix B ending')
    pairs = [('Sections 3-8', span(771,2118), core[core.index(r'\section{Cancellation on four inputs}'):core.index(r'\section{Finite statements')]),
             ('Appendix A', span(2535,2668), main[main.index(r'\section{Auxiliary estimates'):main.index(r'\section{A fixed-size mask')]),
             ('Appendix B', span(3225,3360), main[main.index(r'\section{A fixed-size mask'):main.index(r'\section{Two details')]),
             ('Appendix C', span(2268,2329)+'\n'+span(2353,2400), main[main.index(r'\section{Two details'):main.index(r'\section*{AI Disclosure}')])]
    formula_counts = {}
    for label, u, v in pairs:
        check(maths(revised(u)) == maths(v), 'Changed formula sequence in ' + label)
        formula_counts[label] = len(maths(v))
    check(span(518,529) in main, 'Quartic definition')
    # All formulas from the former Appendix A.4 occur in order in the companion.
    prev = maths(span(2669,3223))
    stream = iter(maths(companion))
    check(all(any(m == token for m in stream) for token in prev), 'Missing companion formula')
    formula_counts['A.4 retained in companion'] = len(prev)
    for lo, hi in [(2670,2677), (2680,2743), (2745,2973), (2975,3048), (3050,3149),
                   (3152,3222)]:
        check(span(lo, hi) in companion, 'BJS text changed at %s' % lo)
    for typ in ('equation', 'align'):
        pat = r'\\begin\{' + typ + r'\}.*?\\end\{' + typ + r'\}'
        check(collections.Counter(re.findall(pat, old, re.S)) ==
              collections.Counter(re.findall(pat, main + companion, re.S)),
              'Numbered displays in ' + typ)
    check(r'A_p&=2^{2p+16}' in main and 'H(q)' not in main, 'Height notation')
    check(r"\begin{equation}\label{oldStep}" + '\n' +
          r" f_{s+h'}\ge(1-c)f_s-\frac3{\ln2}e^{-A/2}-66z ." in main and
          main[main.index(r'\section{A fixed-size mask'):].count(r'\eqref{oldStep}') == 2,
          'Square-root estimate and references')
    check(not any(w in main for w in ('Strong.select', 'RationalLog.lean',
                   'Theorem 3.1 of the internal draft', 'Lemma 2.1 of the')),
          'Residual draft references')
    refs = bibliography(old)
    main_bjs = '\n'.join(l for l in refs['bjs'].splitlines()
                         if not (r'branch.pdf\#page=' in l and
                                 ('Section~2.2' in l or 'Corollary~3' in l)))
    for text, count in [(main, 24), (companion, 6)]:
        bib = bibliography(text)
        check(len(bib) == count and bib.keys() == citations(text), 'Bibliography/citations')
        expected = dict(refs, bjs=main_bjs) if text is main else refs
        check(all(expected[k] == v for k, v in bib.items()), 'Bibliographic record changed')
        lab = re.findall(r'\\label\{([^}]+)\}', text)
        check(len(set(lab)) == len(lab), 'Duplicate cross-reference label')
        used = set(re.findall(r'\\(?:eqref|pageref|ref)\{([^}]+)\}', text))
        used.update(re.findall(r'\\hyperref\[([^\]]+)\]', text))
        check(not used.difference(lab), 'Dangling reference')
    check(citations(main) | citations(companion) == citations(old) - {'xiao'}, 'Unexpected citation change')
    check(citations(main) & citations(companion) == {'bjs'}, 'Shared references')
    if anon is not None:
        check(anonymous(main) == anon, 'Anonymous source mismatch')
    return dict(baseline=BASE, baseline_sha256=BASE_SHA, main_sha256=sha(main),
                companion_sha256=sha(companion), statements=data, proofs=proof_data,
                protected_blocks=protected, formulas=formula_counts,
                references=dict(main=sorted(citations(main)), companion=sorted(citations(companion))))


def cli():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--baseline', type=Path, help='Local copy of the original TeX for a shallow clone')
    p.add_argument('--main', type=Path, default=ROOT/'main.tex')
    p.add_argument('--companion', type=Path, default=ROOT/'bjs-quadratic-coverage.tex')
    p.add_argument('--anonymous', type=Path)
    p.add_argument('--json', action='store_true')
    arg = p.parse_args()
    original = read(arg.baseline) if arg.baseline else subprocess.check_output(
        ['git', 'show', BASE + ':' + SOURCE], cwd=ROOT).decode('utf-8').replace('\r\n', '\n')
    summary = compare(original, read(arg.main), read(arg.companion),
                    read(arg.anonymous) if arg.anonymous else None)
    if arg.json:
        print(json.dumps(summary, ensure_ascii=True, indent=2))
    else:
        print('PASS 27 statements, 25 exact proof bodies and one identifier edit, protected text, formulas and bibliography')
        if arg.anonymous:
            print('PASS anonymous source and repository redaction')


if __name__ == '__main__':
    cli()
