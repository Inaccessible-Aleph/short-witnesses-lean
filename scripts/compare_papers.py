"""Compare the two articles with their preceding public texts. Python 3.10+."""
from __future__ import annotations
import argparse
import collections
import hashlib
import json
from pathlib import Path
import re
import subprocess
from anonymous import anonymous

BASE = 'df1daad9a0eee522392d0569a7f657103af29124'
ORIGINALS = {
    'main.tex': 'd9e690dff2f05e64ae644e3a23f4ff87832d4939b26e0b3fbcc3d2e7c1e630bc',
    'bjs-quadratic-coverage.tex': '78d1ebc88b34cf8b15a7588be4b277c2f953673a39e919cab7a5110460ba98d6',
}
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


def check_references(s):
    labels = re.findall(r'\\label\{([^}]+)\}', s)
    check(len(labels) == len(set(labels)), 'Duplicate label')
    refs = re.findall(r'\\(?:ref|eqref|pageref)\{([^}]+)\}|\\hyperref\[([^\]]+)\]', s)
    missing = {k or h for k, h in refs} - set(labels)
    check(not missing, f'Unresolved labels {missing}')
    bib = bibliography(s)
    check(s.count(r'\bibitem{') == len(bib), 'Duplicate bibliography item')
    check(citations(s) == set(bib), f'Citation mismatch {citations(s) ^ set(bib)}')
    return len(labels), len(refs)


def compare(file, original, revised):
    check(sha(original) == ORIGINALS[file], 'Incorrect baseline for ' + file)
    main = file == 'main.tex'
    allowed = {'without'} if main else {'codeupper'}
    a, b = statements(original), statements(revised)
    added = set() if main else {'volume'}
    check(a.keys() | added == b.keys() and len(b) == (21 if main else 7), 'Statement labels')
    check({k for k in a if a[k][2] != b[k][2]} == allowed, 'Unexpected statement edit')
    records = []
    for k, (env, n, text, at) in b.items():
        if k in added:
            check((env,n) == ('theorem',1), 'Number of the codebook theorem')
            prior, same = None, False
        else:
            prev, number, before, old_line = a[k]
            check((env,n) == (prev,number), 'Unexpected renumbering of ' + k)
            prior, same = [prev, number, old_line], before == text
        records.append(dict(label=k, before=prior, after=[env, n, at],
                            unchanged=same, sha256=sha(text)))
    old, new = proofs(original), proofs(revised)
    offset = 0 if main else 1
    check(len(old) == (20 if main else 6) and len(new) == len(old)+offset, 'Proof count')
    edited = {i for i, (x, y) in enumerate(zip(old, new[offset:]), 1) if x[0] != y[0]}
    check(edited == (set() if main else {1}), f'Unexpected proof edits in {file} at {sorted(edited)}')
    proof_data = [dict(position=i, line=at, previous=i-offset if i>offset else None,
                       unchanged=i>offset and i-offset not in edited, sha256=sha(body))
                  for i, (body, at) in enumerate(new, 1)]
    additions = {'kernel'} if main else set()
    check(citations(revised) == citations(original) | additions, 'References changed')
    for k, v in bibliography(original).items():
        if k == 'crz' and not main:
            check('978-3-540-87448-5_5' in bibliography(revised)[k], 'Missing conference citation')
        else:
            check(bibliography(revised)[k] == v, 'Changed reference ' + k)
    labels, references = check_references(revised)
    before = collections.Counter(maths(original))
    after = collections.Counter(maths(revised))
    check(all(s in revised for s in (
        (r'\label{filter}', r'A_T\ge\delta>0', r'\label{precisiontransfer}', r'\beta/9-o(1)', r'c_\star=2^{-45}', r'B_a=(c_\star/4)', r'M=2^{A_q}',
         r'\label{oldStep}', r'\psi(y)\le 2^{45}T/N', 'scripts/verify.py main --fetch')
        if main else
        (r'\kappa_n=\frac74+\frac{2}{3\sqrt n}', r'\label{charge-tangent}',
         r'C_D(x)\le T', r'H^\top H=nI', r'3\ell+7n+2', r'\label{discount}', r'\label{compatible}', r'\label{sandwich}', 'scripts/verify.py bjs --fetch')
    )), 'Missing mathematical or reproduction text')
    if main:
        check(revised.count(r'\eqref{oldStep}') == 2 and 'H(q)' not in revised,
              'Check the alternative entropy estimate and discrete scale')
        check(r'Theorem~\ref{thmb}' not in revised and r'Corollary~\ref{time}' not in revised,
              'Inconsistent theorem name')
        check(anonymous(revised) != revised, 'Anonymous version')
    else:
        check(r'\kappa E' not in revised and revised.count(r'\kappa_n E') >= 5,
              'Spectral coefficient at the two volume thresholds')
    return dict(file=file, previous_sha256=sha(original), sha256=sha(revised),
                statements=records, proofs=proof_data,
                formulas=dict(original=before.total(), revised=after.total(),
                              unchanged=(before & after).total()),
                labels=labels, cross_references=references, citations=sorted(citations(revised)))


def cli():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--baseline', type=Path, help='Directory with both earlier TeX files')
    p.add_argument('--anonymous', type=Path, help='Compare a supplied anonymous TeX file')
    p.add_argument('--json', action='store_true')
    args = p.parse_args()
    docs = []
    for filename in ORIGINALS:
        old = read(args.baseline / filename) if args.baseline else subprocess.check_output(
            ['git', 'show', BASE + ':' + filename], cwd=ROOT).decode('utf-8').replace('\r\n', '\n')
        current = read(ROOT/filename)
        docs.append(compare(filename, old, current))
        if filename == 'main.tex' and args.anonymous:
            check(read(args.anonymous) == anonymous(current), 'Anonymous copy differs')
    if args.json:
        print(json.dumps(dict(base=BASE, documents=docs), indent=2))
    else:
        print('PASS comparison of 28 statements, 27 proof environments and both bibliographies')
        if args.anonymous:
            print('PASS anonymous manuscript')


if __name__ == '__main__':
    cli()
