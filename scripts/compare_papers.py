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

BASE = 'eaef1256cf73480d1f205b8ff4c59f7945184f4f'
ORIGINALS = {
    'main.tex': '338f548be06eb94b695d6f4963d0f4a12951903f13e39d875009b86c4efed3fe',
    'bjs-quadratic-coverage.tex': 'cf5863867b735f65d9a12a5deb38e8c6a41f3c64a8b5aeb62fe7455ca7349183',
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
    allowed = {'time', 'thmb', 'early', 'clockfinite'} if main else {'codeupper'}
    changed_proofs = {1, 4, 8, 15, 16} if main else {1, 2, 4}
    a, b = statements(original), statements(revised)
    check(a.keys() == b.keys() and len(b) == (21 if main else 6), 'Statement labels')
    moved = {'time': ('theorem', 1), 'thmb': ('corollary', 1), 'jukna': ('corollary', 2)}
    check({k for k in b if a[k][2] != b[k][2]} == allowed, 'Unexpected statement edit')
    records = []
    for k, (env, n, text, at) in b.items():
        prev, number, before, old_line = a[k]
        check((env, n) == moved.get(k, (prev, number)), 'Unexpected renumbering of ' + k)
        records.append(dict(label=k, before=[prev, number, old_line], after=[env, n, at],
                            unchanged=before == text, sha256=sha(text)))
    old, new = proofs(original), proofs(revised)
    check(len(old) == len(new) == (20 if main else 6), 'Proof count')
    edited = {i for i, (x, y) in enumerate(zip(old, new), 1) if x[0] != y[0]}
    check(edited == changed_proofs, f'Unexpected proof edits in {file} at {sorted(edited)}')
    proof_data = [dict(position=i, line=at, unchanged=i not in edited, sha256=sha(body))
                  for i, (body, at) in enumerate(new, 1)]
    additions = {'scpmath'} if main else {'aaronson', 'klrs', 'crz'}
    check(citations(revised) == citations(original) | additions, 'References changed')
    for k, v in bibliography(original).items():
        check(bibliography(revised)[k] == v, 'Changed reference ' + k)
    labels, references = check_references(revised)
    before = collections.Counter(maths(original))
    after = collections.Counter(maths(revised))
    check(all(s in revised for s in (
        (r'\label{filter}', r'c_\star=2^{-45}', r'B_a=(c_\star/4)', r'M=2^{A_q}',
         r'\label{oldStep}', r'\psi(y)\le 2^{45}T/N', 'scripts/verify.py main --fetch')
        if main else
        (r'\kappa_n=2+\frac{2}{3\sqrt n}', r'\label{charge-tangent}',
         r'C_D(x)\le T', r'H^\top H=nI', r'3\ell+7n+2', 'scripts/verify.py bjs --fetch')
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
        print('PASS comparison of 27 statements, 26 proofs and both bibliographies')
        if args.anonymous:
            print('PASS anonymous manuscript')


if __name__ == '__main__':
    cli()
