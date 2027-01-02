"""Compare the two articles with their preceding public texts. Python 3.10+."""
from __future__ import annotations
import argparse
import collections
import hashlib
import json
from pathlib import Path
import re
import subprocess
from anonymous import anonymous, anonymous_entropy

BASE = 'e5c0e59f1d86e285fd749f3fe699edf99b9c2bd3'
ORIGINALS = {
    'main.tex': '9a5eda551b2f0c9cde4807760d54b5be92ba1403fc457010b08a8a75942b1dda',
    'bjs-quadratic-coverage.tex': '2ad2fb64036478b0936154fa07209fa3c2663dcf199ce5f27c150e431e755cac',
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
    # Unroll the estimate shorthands before the same duplicate and target checks.
    text = re.sub(r'\\eql\{([^{}]+)\}', r'\\tag{\1}\\label{eq:\1}', s)
    text = re.sub(r'\\est\{([^{}]+)\}', r'\\hyperref[eq:\1]{(\1)}', text)
    text = text.replace(r'\label{eq:#1}', '').replace(r'\hyperref[eq:#1]', '')
    labels = re.findall(r'\\label\{([^}]+)\}', text)
    check(len(labels) == len(set(labels)), 'Duplicate label')
    refs = re.findall(r'\\(?:ref|eqref|pageref)\{([^}]+)\}|\\hyperref\[([^\]]+)\]', text)
    missing = {k or h for k, h in refs} - set(labels)
    check(not missing, f'Unresolved labels {missing}')
    bib = bibliography(s)
    check(s.count(r'\bibitem{') == len(bib), 'Duplicate bibliography item')
    check(citations(s) == set(bib), f'Citation mismatch {citations(s) ^ set(bib)}')
    return len(labels), len(refs)


def compare(file, original, revised):
    check(sha(original) == ORIGINALS[file], 'Incorrect baseline for ' + file)
    main = file == 'main.tex'
    allowed = {'multiplicity', 'lightsection', 'locality'} if main else set()
    additions = {'randomlaw', 'internal', 'agreement', 'dispersion', 'disclosure', 'collective'} if main else set()
    deleted = set()
    a, b = statements(original), statements(revised)
    check(a.keys()-b.keys() == deleted and b.keys()-a.keys() == additions, 'Statement labels')
    check(len(b) == (31 if main else 7), 'Statement count')
    check({k for k in a.keys() & b.keys() if a[k][2] != b[k][2]} == allowed,
          'Unexpected statement edit')
    if main:
        check(r'B_N(z)=c_\star N\sqrt{\ln z}' in original and
              r'B_N(z)=c_\star N\sqrt{\ln z}' in revised and
              r'B_a=c_\star N\sqrt{a(N)}' in revised and
              r'P=\mathcal W(9K\ln3)' in revised and r'(\ln G)^{2/3+\varepsilon}' in revised, 'Deadline function and exceptional cutoff')
    records = []
    for k, (env,n,text,at) in b.items():
        before = None
        if k in a:
            prev,number,source,old_line = a[k]
            new_number = number
            check((env,n) == (prev,new_number), 'Unexpected numbering for ' + k)
            before = [prev, number, old_line]
        records.append(dict(label=k, before=before, after=[env,n,at],
                            body_unchanged=k in a and a[k][2] == text, sha256=sha(text)))
    old, new = proofs(original), proofs(revised)
    check(len(old) == (23 if main else 7) and len(new) == (29 if main else 7), 'Proof count')
    pairs = list(range(1, 24)) + [None] * 6 if main else list(range(1, 8))
    changed = {6, 18, 22, 24, 25, 26, 27, 28, 29} if main else set()
    proof_data = []
    for i, (body, at) in enumerate(new, 1):
        j = pairs[i-1]
        kept = j is not None and old[j-1][0] == body
        check(kept == (i not in changed), f'Unexpected proof edit in {file} at {i}')
        proof_data.append(dict(position=i, line=at, previous=j, unchanged=kept, sha256=sha(body)))
    extra = {'li', 'pothula', 'bw'} if main else set()
    check(citations(revised) == citations(original) | extra, 'Citations changed')
    retained = {k: v for k, v in bibliography(revised).items() if k not in extra}
    check(retained == bibliography(original.replace('2612.38952v1', '2612.38952v2')), 'Bibliography changed')
    if not main:
        check(original == revised, 'Unexpected change to the companion article')
    labels, references = check_references(revised)
    before = collections.Counter(maths(original))
    after = collections.Counter(maths(revised))
    check(all(s in revised for s in (
        (r'\label{simultaneous}', r'\label{polebias}', r'\label{scales}', r'\label{profile}',
         r'\label{selectorbits}', r'\label{light}', r'\label{cutcost}', r'\label{exactball}',
         r'\label{rowmoment}', r'\label{multiplicity}', r'\label{listcost}', r'\label{guardbound}',
         r'\label{manywords}', r'\label{publicmean}', r'\label{hintcost}', r'\label{directcharge}',
         r'\label{listhit}', r'\label{fibreroom}', r'\label{fibreinfo}',
         r'\label{rowposterior}', r'\label{rowcoverage}', r'\label{rowtest}', r'\label{oneway}', r'\label{jointlists}',
         r'\label{slotprob}', r'\label{boxbound}', r'\label{relativeprice}', r'\label{randomprice}', r'\label{earliererrors}', r'\label{route}', r'A_T\ge\delta>0', r'\label{precisiontransfer}', r'\label{near}', r'\label{lightsection}',
         r'\label{gridlemma}', r'\label{splicelow}', r'\label{cover}', r'\label{edgesurvival}',
         r'\label{neighbor}', r'\label{supportgap}', r'\label{reportedStep}', 'scripts/verify.py main --fetch')
        if main else
        (r'\kappa_n=\frac74+\frac{2}{3\sqrt n}', r'\label{charge-tangent}',
         r'C_D(x)\le T', r'H^\top H=nI', r'3\ell+7n+2', r'\label{discount}', r'\label{compatible}', r'\label{sandwich}', r'\label{matching}',r'\label{relabel}',r'1+4(5-1)=17','scripts/verify.py bjs --fetch')
    )), 'Missing mathematical or reproduction text')
    if main:
        check(r'Theorem~\ref{thmb}' not in revised and r'Corollary~\ref{time}' not in revised,
              'Inconsistent theorem name')
        check(anonymous(revised) != revised, 'Anonymous version')
    else:
        check(r'\kappa E' not in revised and revised.count(r'\kappa_n E') >= 5,
              'Spectral coefficient at the two volume thresholds')
    return dict(file=file, previous_sha256=sha(original), sha256=sha(revised),
                statements=records, removed=sorted(deleted), proofs=proof_data,
                formulas=dict(original=before.total(), revised=after.total(),
                              unchanged=(before & after).total()),
                labels=labels, cross_references=references, citations=sorted(citations(revised)))


def cli():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--baseline', type=Path, help='Directory with the two earlier articles and technical appendix')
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
    appendix = read(ROOT / 'entropy.tex')
    labels, references = check_references(appendix)
    for key in ('A0', 'PK3', 'PK5', 'IN3', 'E15', 'E16', 'P13', 'PK14', 'FP11', 'B10', 'D19', 'AP11', 'AP14'):
        check('{' + key + '}' in appendix, 'Missing estimate ' + key)
    if args.anonymous:
        check(read(args.anonymous.with_name('entropy.tex')) == anonymous_entropy(appendix),
              'Anonymous appendix differs')
    old_app = read(args.baseline / 'entropy.tex') if args.baseline else subprocess.check_output(
        ['git', 'show', BASE + ':entropy.tex'], cwd=ROOT).decode('utf-8').replace('\r\n', '\n')
    check(sha(old_app) == '39c4ded9bd35a3cc1fc097b9b4eed66124e9fbe053ad2c2547b3a02a9d610b12',
          'Incorrect appendix baseline')
    check(r"\beta_q(D_q,T')" in appendix and r"\sigma'_X(T')" in appendix and
          r"\tau P'_0" in appendix, 'Missing individual choice or threshold in AP11')
    def sections(text):
        return re.findall(r'\\sect\{([^\n]*)', text)

    check(sections(old_app) == sections(appendix), 'Appendix section headings changed')
    check(bibliography(old_app) == bibliography(appendix), 'Appendix bibliography changed')
    before, after = map(lambda t: collections.Counter(maths(t)), (old_app, appendix))
    ta = dict(file='entropy.tex', previous_sha256=sha(old_app), sha256=sha(appendix),
              labels=labels, references=references, sections=len(sections(appendix)),
              formulas=dict(original=before.total(), revised=after.total(),
                            unchanged=(before & after).total()))
    if args.json:
        print(json.dumps(dict(base=BASE, documents=docs, appendix=ta), indent=2))
    else:
        print('PASS comparison of 37 statements, 35 proof environments and both bibliographies')
        if args.anonymous:
            print('PASS anonymous manuscript')


if __name__ == '__main__':
    cli()
