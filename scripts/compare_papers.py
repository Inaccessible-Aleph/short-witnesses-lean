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

BASE = '488cb338a72dc97a3b8b774eb816dc12b17e7f13'
ORIGINALS = {
    'main.tex': 'be4ececd5ea40a1691769918a5aeea04cd29a11bb653e89ceba0a1cd8c65116e',
    'bjs-quadratic-coverage.tex': 'fa53bd95473ec2715e4bf8b70b1febd1d47d57e679cc74233a8ead611f48f0a2',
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
    allowed = {'time','early','clockfinite','gridlemma','selectdistance'} if main else set()
    a, b = statements(original), statements(revised)
    check(a.keys() == b.keys() and len(b) == (21 if main else 7), 'Statement labels')
    check({k for k in a if a[k][2] != b[k][2]} == allowed, 'Unexpected statement edit')
    records = []
    for k, (env, n, text, at) in b.items():
        prev, number, before, old_line = a[k]
        check((env,n) == (prev,number), 'Unexpected renumbering of ' + k)
        records.append(dict(label=k, before=[prev, number, old_line], after=[env,n,at],
                            unchanged=before == text, sha256=sha(text)))
    old, new = proofs(original), proofs(revised)
    check(len(old) == len(new) == (20 if main else 7), 'Proof count')
    edited = {i for i, (x,y) in enumerate(zip(old,new), 1) if x[0] != y[0]}
    expected = {6,12,13,14,15,16} if main else set()
    check(edited == expected, f'Unexpected proof edits in {file} at {sorted(edited)}')
    proof_data = [dict(position=i, line=at, previous=i, unchanged=i not in edited, sha256=sha(body))
                  for i, (body, at) in enumerate(new, 1)]
    check(citations(revised) == citations(original), 'Citations changed')
    check(bibliography(revised) == bibliography(original), 'Bibliography changed')
    labels, references = check_references(revised)
    before = collections.Counter(maths(original))
    after = collections.Counter(maths(revised))
    check(all(s in revised for s in (
        (r'\label{filter}', r'A_T\ge\delta>0', r'\label{precisiontransfer}', r'\beta/9-o(1)', r'c_\star=2^{-86}', r'B_a=(c_\star/4)', r'M=2^{A_q}',
         r'\label{oldStep}', r'\psi(y)\le 2^{86}T/N', r'\label{relativeprice}', r'\label{supportgap}', r'\label{rampstep}', 'scripts/verify.py main --fetch')
        if main else
        (r'\kappa_n=\frac74+\frac{2}{3\sqrt n}', r'\label{charge-tangent}',
         r'C_D(x)\le T', r'H^\top H=nI', r'3\ell+7n+2', r'\label{discount}', r'\label{compatible}', r'\label{sandwich}', r'\label{matching}',r'\label{relabel}',r'1+4(5-1)=17','scripts/verify.py bjs --fetch')
    )), 'Missing mathematical or reproduction text')
    if main:
        check(revised.count(r'\eqref{oldStep}') == 3 and 'H(q)' not in revised,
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
