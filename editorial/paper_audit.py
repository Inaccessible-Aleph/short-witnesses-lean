"""Check the two papers against the signed 43-page source. Python 3.10+."""
from __future__ import annotations
import argparse
import collections
import hashlib
import json
from pathlib import Path
import re
import subprocess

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


def audit(old, main, companion, anon=None):
    check(sha(old) == BASE_SHA, 'Baseline source does not match the recorded version')
    # Match definitions as well as their uses inside unchanged formulas.
    def definitions(s):
        return [l for l in s.splitlines() if l.startswith(
            (r'\newcommand', r'\newtheorem', r'\DeclareMathOperator', r'\def'))]

    for doc in (main, companion):
        check(definitions(old) == definitions(doc), 'Macro or theorem declarations')
    check(all(not any(s in doc for s in ('RefereeJR', 'Paper.Referee',
              'TimeAudit.finite', '6893bad014a0bc16')) for doc in (main, companion)),
          'Internal names in the paper')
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
    old_proofs = proofs(old)
    seen = {sha(s): (part, at) for part, doc in (('main', main), ('companion', companion))
            for s, at in proofs(doc)}
    check(len(old_proofs) == len(seen) == 26 and
          collections.Counter(s for s, _ in old_proofs) ==
          collections.Counter(s for doc in [main, companion] for s, _ in proofs(doc)),
          'A proof body changed or was lost')
    proof_data = [dict(baseline_line=i, paper=seen[sha(s)][0], new_line=seen[sha(s)][1],
                       sha256=sha(s)) for s, i in old_proofs]
    lines = old.splitlines()

    def span(start, end):
        return '\n'.join(lines[start - 1:end]).strip()

    # Protect arguments outside proof environments, e.g. the replay in Section 7.
    # Only the seven enumerated transitions are editable within Sections 3-8.
    protected = []
    offset = 0
    for lo, hi in [(779,883), (888,998), (1001,1132), (1138,1303), (1311,1420),
                   (1430,1736), (1742,2118), (2208,2219), (2535,2668), (3225,3358)]:
        part = span(lo, hi)
        pos = main.find(part, offset)
        check(pos >= 0, 'Changed protected text at original lines %d-%d' % (lo, hi))
        protected.append(dict(start=lo, end=hi, sha256=sha(part)))
        offset = pos + len(part)
    final_b = span(3359,3360).replace(r' This is the check \code{TimeAudit.finite\_count}.', '')
    check(final_b in main[offset:], 'Appendix B ending')
    pairs = [('Sections 3-8', span(771,2118), main[main.index(r'\section{Cancellation on four inputs}'):main.index(r'\section{Finite statements')]),
             ('Appendix A', span(2535,2668), main[main.index(r'\section{Auxiliary estimates'):main.index(r'\section{A fixed-size mask')]),
             ('Appendix B', span(3225,3360), main[main.index(r'\section{A fixed-size mask'):main.index(r'\section{Two details')]),
             ('Appendix C', span(2268,2329)+'\n'+span(2353,2400), main[main.index(r'\section{Two details'):main.index(r'\section*{AI Disclosure}')])]
    formula_counts = {}
    for label, u, v in pairs:
        check(maths(u) == maths(v), 'Changed formula sequence in ' + label)
        formula_counts[label] = len(maths(u))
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
    refs = bibliography(old)
    for text, count in [(main, 25), (companion, 6)]:
        bib = bibliography(text)
        check(len(bib) == count and bib.keys() == citations(text), 'Bibliography/citations')
        check(all(refs[k] == v for k, v in bib.items()), 'Bibliographic record changed')
        lab = re.findall(r'\\label\{([^}]+)\}', text)
        check(len(set(lab)) == len(lab), 'Duplicate cross-reference label')
        used = set(re.findall(r'\\(?:eqref|pageref|ref)\{([^}]+)\}', text))
        check(not used.difference(lab), 'Dangling reference')
    check(citations(main) | citations(companion) == citations(old), 'Lost citation')
    check(citations(main) & citations(companion) == {'bjs'}, 'Shared references')
    if anon is not None:
        clean = re.sub(r'\\href\{https://github.com/Inaccessible-Aleph/[^}]+\}\{Lean supplement\}',
                       'Lean supplement', main)
        check(clean[clean.index(r'\begin{abstract}'):] == anon[anon.index(r'\begin{abstract}'):],
              'Review and signed text differ')
        check(not any(k in anon.lower() for k in ['jiale tang', 'inaccessible-aleph',
                  'mail.sustech', 'southern university', 'short-witnesses-lean']), 'Review identity')
    return dict(baseline=BASE, baseline_sha256=BASE_SHA, main_sha256=sha(main),
                companion_sha256=sha(companion), statements=data, proofs=proof_data,
                unchanged_blocks=protected, formulas=formula_counts,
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
    summary = audit(original, read(arg.main), read(arg.companion),
                    read(arg.anonymous) if arg.anonymous else None)
    if arg.json:
        print(json.dumps(summary, ensure_ascii=True, indent=2))
    else:
        print('PASS 27 statements, 26 proof bodies, protected text, formulas and bibliography')
        if arg.anonymous:
            print('PASS review text from abstract through bibliography')


if __name__ == '__main__':
    cli()
