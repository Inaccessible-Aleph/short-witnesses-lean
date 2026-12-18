"""Rebuild the paper's Lean modules and print the types and axioms of 21 results."""
from pathlib import Path
import argparse, concurrent.futures as pool, hashlib, json, os, re, subprocess, tempfile

root = Path(__file__).resolve().parent
archive = root/'verified'
cli = argparse.ArgumentParser(description=__doc__)
cli.add_argument('--bin', type=Path, required=True, help='directory of Lean 4.34.1 executables')
cli.add_argument('--packages', type=Path, required=True, help='built Lake packages including mathlib')
cli.add_argument('--jobs', type=int, default=3)
cli.add_argument('--core-cache', type=Path, help='optional trusted directory of previously built core modules')
args = cli.parse_args()
if args.jobs < 1: cli.error('jobs must be positive')
lean = (args.bin/('lean.exe' if os.name == 'nt' else 'lean')).resolve(strict=True)
pkg = args.packages.resolve(strict=True)
libs = [d/'.lake/build/lib/lean' for d in sorted(pkg.iterdir())]
libs = [p for p in libs if p.is_dir()]
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
records = [json.loads((archive/f).read_text(encoding='utf8')) for f in ['rebuild.json','review.json']]
if records[1]['source_rebuild'] != sha(archive/'rebuild.json'):
    raise ValueError('Inconsistent build records')
modules = set()
goals = []
for rec in records:
    for name,digest in rec['module_sha256'].items():
        if sha(root/(name+'.lean')) != digest: raise ValueError('Source mismatch: '+name)
        modules.add(name)
    goals.extend(rec['targets'])
if len(modules)!=153 or len(set(goals))!=21: raise ValueError('Unexpected manifest')
env = dict(os.environ)
for key in ['LEAN_PATH','LEAN_SRC_PATH','LEAN_SYSROOT','LEAN_OPTS']: env.pop(key,None)
v = subprocess.check_output([lean,'--version'],cwd=root,env=env,encoding='utf8').strip()
if 'version 4.34.1,' not in v: raise ValueError(v)
print(v,flush=True)
print('Expected Mathlib commit:',records[0]['mathlib_head'],flush=True)
head = pkg/'mathlib/.git/HEAD'
if head.is_file():
    commit = head.read_text(encoding='utf8').strip()
    if commit.startswith('ref: '):
        commit = subprocess.check_output(['git','-C',str(pkg/'mathlib'),'rev-parse','HEAD'],encoding='utf8').strip()
    if commit!=records[0]['mathlib_head']: raise ValueError('Mathlib HEAD: '+commit)
deps = {}
for m in modules:
    src = (root/(m+'.lean')).read_text(encoding='utf-8-sig')
    deps[m] = set()
    for line in re.findall(r'(?m)^\s*(?:(?:public|meta|private)\s+)*import[ \t]+([^\n]+)',src):
        for imp in line.split('--')[0].split():
            if imp in modules: deps[m].add(imp)
            elif imp!='Std' and not imp.startswith('Mathlib.'): raise ValueError('Unexpected import: '+imp)
def run(*cmd):
    p = subprocess.run([lean,'-j','2','-M','4800',*cmd],cwd=root,env=env,encoding='utf8',
                       stdout=subprocess.PIPE,stderr=subprocess.STDOUT,errors='replace')
    if p.returncode or re.search(r'\b(?:error|warning|sorryAx)\b',p.stdout):
        raise RuntimeError(p.stdout)
    return p.stdout
with tempfile.TemporaryDirectory(prefix='bp-lean-') as tmp:
    out = Path(tmp)
    path = [out]
    done = set()
    if args.core_cache:
        cache = args.core_cache.resolve(strict=True)
        done.update(records[0]['module_sha256'])
        for m in done:
            if not (cache/(m+'.olean')).is_file(): raise ValueError('Missing cached module: '+m)
        path.append(cache)
        print('Using trusted core cache for',len(done),'modules',flush=True)
    env['LEAN_PATH'] = os.pathsep.join(map(str,path+libs))
    todo = modules-done
    active = {}
    with pool.ThreadPoolExecutor(max_workers=args.jobs) as workers:
        while active or todo:
            ready = sorted(m for m in todo if deps[m]<=done)
            for m in ready[:args.jobs-len(active)]:
                todo.remove(m)
                active[workers.submit(run,'-o',str(out/(m+'.olean')),m+'.lean')] = m
            if not active: raise RuntimeError('Dependency cycle')
            for f in pool.wait(active,return_when=pool.FIRST_COMPLETED)[0]:
                m=active.pop(f)
                f.result()
                done.add(m)
                print(f'{len(done)}/153 {m}',flush=True)
    report = run('Check.lean')
    for g in goals:
        if "'"+g+"' does not depend on any axioms" in report: continue
        m = re.search(re.escape("'"+g+"' depends on axioms:")+r"\s*\[([^\]]*)\]",report)
        if not m or {x.strip() for x in m.group(1).split(',')}-{'Classical.choice','propext','Quot.sound'}:
            raise RuntimeError('Check failed: '+g)
    (root/'check.log').write_text(report,encoding='utf8')
    print('PASS: 21 statements. See check.log for types and axioms.',flush=True)
