"""Build and check the Lean proofs for one paper or both papers (Python 3.10+)."""
from __future__ import annotations

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent.parent
LEAN = ROOT / 'lean'
RESULTS = ROOT / 'results'
TARGETS = {'main': (('ConditionalDisclosure', 'CollectiveMultiplicity'), 336, 1141), 'bjs': (('BinaryExtremes',), 80, 126)}
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def read(p):
    return p.read_text(encoding='utf-8-sig')


def write(p, text):
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(text, encoding='utf-8', newline='\n')


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def run(args, cwd, env, *, strict=True):
    proc = subprocess.run(args, cwd=cwd, env=env, text=True, encoding='utf-8',
                          errors='replace', stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    out = proc.stdout
    if proc.returncode or (strict and re.search(r'warning:|error[:(]', out)):
        raise SystemExit(f'{Path(str(args[0])).name} in {cwd} exited {proc.returncode}\n{out[:6000]}')
    return out


def select(scope):
    files = {p.stem: p for p in LEAN.glob('*.lean')}
    imports = {m: set(re.findall(r'^import\s+([\w.]+)', read(p), re.M)) for m, p in files.items()}
    edges = {m: im & files.keys() for m, im in imports.items()}
    closures, claims = {}, {}
    topics = list(TARGETS) if scope == 'all' else [scope]
    for topic in topics:
        roots, count, expected = TARGETS[topic]
        reachable, stack = set(), list(roots)
        while stack:
            m = stack.pop()
            if m in reachable:
                continue
            require(m in edges, f'Missing module {m}')
            reachable.add(m)
            stack.extend(edges[m])
        require(len(reachable) == count, f'Unexpected import closure for {topic}')
        closures[topic] = reachable
        rows = read(RESULTS / topic / 'declarations.tsv').splitlines()
        require(rows[0] == 'location\tmodule\tdeclaration', f'Invalid header for {topic}')
        data = [row.split('\t') for row in rows[1:]]
        require(len(data) == expected and all(len(r) == 3 and r[1] in reachable for r in data),
                f'Bad declaration index for {topic}')
        if topic == 'main':
            for name, earlier, size in (('current', False, 1069), ('earlier', True, 72)):
                part = [row for row in rows[1:] if row.startswith('Earlier ') == earlier]
                view = read(RESULTS / topic / (name + '.tsv')).splitlines()
                require(len(part) == size and view == [rows[0], *part],
                        f'Inconsistent {name} statement index')
        claims[topic] = data
    selected = set().union(*(closures[t] for t in topics))
    names = [n for rows in claims.values() for _, _, n in rows]
    require(len(set(names)) == len(names), 'Duplicate declaration')
    if scope == 'all':
        require(selected == files.keys() and len(selected) == 403, 'Incomplete module coverage')
        require(len(names) == sum(TARGETS[t][2] for t in topics), 'Incomplete declaration coverage')
    libs = set().union(*(imports[m] for m in selected)) - selected
    require(all(i == 'Std' or i.startswith('Mathlib.') for i in libs), 'Unexpected import')
    sources = {m: files[m] for m in sorted(selected)}
    for path in sources.values():
        require(not re.search(r'\b(sorry|admit|sorryAx|native_decide|axiom)\b', read(path)),
                f'Unexpected proof token in {path}')
    return sources, {m: edges[m] for m in sources}, sorted(libs - {'Std'}), claims


def dependencies(args, env, externals, sources):
    version = read(LEAN/'lean-toolchain').strip()
    env['ELAN_TOOLCHAIN'] = version
    actual = run([args.lean, '--version'], LEAN, env)
    require('version ' + version.split(':v')[-1] + ',' in actual, 'Lean toolchain mismatch')
    print(actual.strip(), flush=True)
    lock = LEAN/'lake-manifest.json'
    manifest = json.loads(read(lock))
    if args.fetch:
        subprocess.run(['lake', 'exe', 'cache', 'get', *externals], cwd=LEAN, env=env, check=True)
        require(json.loads(read(lock)) == manifest, 'Lake changed the package lock')
    pkg = args.packages.resolve() if args.packages else LEAN/'.lake/packages'
    libraries = []
    for item in manifest['packages']:
        path = pkg/item['name']
        revision = run(['git', '-C', path, 'rev-parse', 'HEAD'], LEAN, env, strict=False)
        require(revision.strip() == item['rev'], f'Wrong revision for {path}')
        lib = path/'.lake/build/lib/lean'
        require(lib.is_dir() or item['name'] == 'Cli', f'Missing {lib}. Use --fetch.')
        if lib.is_dir():
            libraries.append(lib)
    for lib in libraries:
        for m in [*sources, 'Applications']:
            require(not (lib/(m+'.olean')).exists(), f'Project object in upstream library: {m}')
    return libraries


def lean_env(env, *paths):
    return dict(env, LEAN_PATH=os.pathsep.join(map(str, paths)))


def build(args, files, graph, obj, env):
    require(not obj.exists(), '--build-dir must be a new directory')
    obj.mkdir(parents=True)
    work = set(files)
    active, done = {}, set()
    height = {}

    def priority(m):
        if m not in height:
            height[m] = None
            height[m] = 1 + max((priority(a) for a, deps in graph.items() if m in deps), default=0)
        require(height[m] is not None, f'Cyclic imports at {m}')
        return height[m]

    def compile_module(m):
        path = obj/(m+'.olean')
        out = run([args.lean, '-j2', '-o', path, files[m].name], LEAN, env)
        require(path.is_file() and not out.strip(), f'Unexpected diagnostics in {m}\n{out}')

    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while active or work:
            for m in sorted(work, key=lambda k: (-priority(k), k)):
                if len(active) == args.jobs:
                    break
                if graph[m] <= done:
                    work.remove(m)
                    active[pool.submit(compile_module, m)] = m
            require(active, 'Cyclic import graph')
            for task in wait(active, return_when=FIRST_COMPLETED).done:
                m = active.pop(task)
                task.result()
                done.add(m)
                print(f'{len(done)}/{len(files)} {m}', flush=True)
    require(done == set(files), 'Incomplete build')


def term_probe(roots, rows):
    pairs = ',\n    '.join('(\x60' + n + ', \x60' + m + ')' for _, m, n in rows)
    return ('import Lean\nimport ' + '\nimport '.join(roots) + '\n' + """
open Lean
set_option maxHeartbeats 0
run_cmd do
  let names : Array (Name × Name) := #[
    """ + pairs + """]
  let f ← IO.FS.Handle.mk "types.txt" .write
  let e ← getEnv
  for (n, expected) in names do
    let some c := e.find? n | throwError "Unknown declaration {n}"
    let some i := e.getModuleIdxFor? n | throwError "No defining module for {n}"
    let owner := e.header.moduleNames[i.toNat]!
    unless owner == expected do
      throwError "Found {n} in {owner}, expected {expected}"
    f.putStrLn (Json.compress (toJson (reprStr (c.levelParams,c.type))))
""" + ''.join(f'#check {n}\n#print axioms {n}\n' for _, _, n in rows))


def inspect(args, topic, rows, temp, env, roots, fingerprint):
    names = [n for _, _, n in rows]
    temp.mkdir()
    write(temp/'Signatures.lean', term_probe(roots, rows))
    text = run([args.lean, '-j2', 'Signatures.lean'], temp, env)
    lines = re.findall(r"'([^'\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|"
                       r"does not depend on any axioms)", text)
    require([n for n, _ in lines] == names, f'Incomplete axiom reports for {topic}')
    for n, ax in lines:
        require(not ax or {s.strip() for s in ax.split(',')} <= ALLOWED, f'Axioms in {n}')
    raw = (temp/'types.txt').read_bytes().splitlines()
    require(len(raw) == len(names), f'Incomplete types for {topic}')
    hashes = [n + '\t' + hashlib.sha256(t).hexdigest() for n, t in zip(names, raw)]
    expected = read(fingerprint).splitlines()
    require(len(hashes) == len(expected), f'Wrong length for {fingerprint.name}')
    changed = [n for n, x, y in zip(names, expected, hashes) if x != y]
    require(not changed, f'Changed names or types in {topic}: {changed}')
    if args.log_dir:
        write(args.log_dir/(topic+'.log'), text)
    print(f'PASS {topic}: {len(names)} declarations, types, owners and axiom reports', flush=True)


def applications(args, tmp, obj, env, libs):
    directory = RESULTS/'bjs'
    app = directory/'Applications.lean'
    src = read(app)
    require(not re.search(r'\b(sorry|admit|sorryAx|native_decide|axiom|unsafe|partial)\b', src),
            'Unexpected token in application proofs')
    names = re.findall(r'^(?:lemma|theorem) (\w+)', src, re.M)
    require(len(names) == len(set(names)) == 12, 'Expected twelve distinct applications')
    rows = [('', 'Applications', 'Branching.Program.Encoded.Applications.'+n) for n in names]
    target = tmp/'application-objects'
    target.mkdir()
    output = target/'Applications.olean'
    out = run([args.lean, '-j2', '-o', output, app.name], directory, lean_env(env, obj, *libs))
    require(output.is_file() and src == read(app) and not out.strip(), 'Application diagnostics')
    inspect(args, 'applications', rows, tmp/'applications', lean_env(env, target, obj, *libs),
            ('Applications',), directory/'applications.sha256')
    return target


def verify(args, tmp):
    env = os.environ.copy()
    for k in ('LEAN_PATH', 'LEAN_SRC_PATH', 'LEAN_SYSROOT', 'LEAN_OPTS', 'LEAN_ARGS'):
        env.pop(k, None)
    files, edges, externals, groups = select(args.scope)
    count = sum(len(rs) for rs in groups.values())
    print(f'{args.scope}: {len(files)} modules and {count} indexed declarations', flush=True)
    if args.list:
        print('\n'.join(files))
        return
    libs = dependencies(args, env, externals, files)
    sources = {m: sha(p) for m, p in files.items()}
    obj = (args.objects or args.build_dir or tmp/'objects').resolve()
    report = None
    if args.objects:
        report = json.loads(read(obj/'verified.json'))
        require(report['scope'] == args.scope and report['sources_sha256'] == sources,
                'Existing objects have a different scope or source snapshot')
        print('Rechecking existing objects', flush=True)
    else:
        print('Initial project objects on search path: 0', flush=True)
        build(args, files, edges, obj, lean_env(env, obj, *libs))
    check_proofs(args, tmp, env, files, groups, libs, sources, obj, report)


def check_proofs(args, tmp, env, files, groups, libs, sources, obj, report):
    count = sum(len(rs) for rs in groups.values())
    require({p.stem for p in obj.glob('*.olean')} == set(files), 'Wrong project objects')
    objects = {m: sha(obj/(m+'.olean')) for m in files}
    if report is not None:
        require(objects == report['objects_sha256'], 'Object digest mismatch')
    for topic, rows in groups.items():
        inspect(args, topic, rows, tmp/topic, lean_env(env, obj, *libs),
                TARGETS[topic][0], RESULTS/topic/'types.sha256')
    paths = [obj]
    if 'bjs' in groups:
        paths.append(applications(args, tmp, obj, env, libs))
    output = run([args.lean, '--run', 'KernelReplay.lean', args.scope, *paths],
                 ROOT/'scripts', lean_env(env, *libs))
    chains = {'main': 237, 'bjs': 25, 'all': 262}[args.scope]
    require('PASS kernel replay' in output and output.count('required dependencies') == chains,
            'Incomplete replay or dependency report')
    print(output, end='', flush=True)
    if args.log_dir:
        write(args.log_dir/'kernel.log', output)
    if 'bjs' in groups:
        command = [sys.executable, '-B', '-X', 'utf8', 'finite_cases.py']
        actual = run(command, RESULTS/'bjs', env)
        require(json.loads(actual) == json.loads(read(RESULTS/'bjs/finite_cases.json')),
                'Finite regression differs from the saved counts')
        print('PASS finite enumeration and threshold regression', flush=True)
    require(sources == {m: sha(p) for m, p in files.items()}, 'Changed proof sources')
    require(objects == {m: sha(obj/(m+'.olean')) for m in files}, 'Changed objects')
    record = dict(scope=args.scope, modules=len(files), declarations=count,
                  matching_types=count, axiom_reports=count, module_owners=count,
                  applications=12 if 'bjs' in groups else 0, dependency_chains=chains,
                  upstream_revisions=len(json.loads(read(LEAN/'lake-manifest.json'))['packages']),
                  build_mode='from_source' if report is None else 'existing_objects',
                  initial_project_objects=0 if report is None else len(objects),
                  original_build_initial_objects=0 if report is None else
                  report.get('original_build_initial_objects', report['initial_project_objects']),
                  sources_sha256=sources)
    if args.log_dir:
        write(args.log_dir/'summary.json', json.dumps(record, indent=2)+'\n')
    if report is None:
        write(obj/'verified.json', json.dumps(dict(record, objects_sha256=objects), indent=2)+'\n')
    print(f'PASS {args.scope}: {count} indexed declarations, {record["applications"]} applications, '
          f'{chains} dependency checks', flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('scope', choices=['main', 'bjs', 'all'], nargs='?', default='main')
    p.add_argument('--list', action='store_true', help='List the local import closure without building')
    p.add_argument('--jobs', type=int, default=2, help='Parallel Lean processes')
    p.add_argument('--lean', default='lean', help='Path to the pinned Lean executable')
    group = p.add_mutually_exclusive_group()
    group.add_argument('--fetch', action='store_true', help='Fetch upstream packages and Mathlib cache')
    group.add_argument('--packages', type=Path, help='Locked Lake packages with upstream libraries')
    keep = p.add_mutually_exclusive_group()
    keep.add_argument('--build-dir', type=Path, help='New directory to retain project objects')
    keep.add_argument('--objects', type=Path, help='Recheck a completed build for this same scope')
    p.add_argument('--log-dir', type=Path, help='Save type, axiom and kernel reports')
    args = p.parse_args()
    require(args.jobs > 0, '--jobs must be positive')
    require(not (args.objects and args.fetch), 'Use --fetch with a fresh build')
    with tempfile.TemporaryDirectory(prefix='branching-') as tmp:
        verify(args, Path(tmp))


if __name__ == '__main__':
    main()
