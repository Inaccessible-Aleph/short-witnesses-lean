"""Rebuild the paper's Lean modules and print the types and axioms of 21 results."""
from pathlib import Path
import argparse, concurrent.futures as pool, hashlib, json, os, re, subprocess, tempfile

root = Path(__file__).resolve().parent
archive = root/'verified'
cli = argparse.ArgumentParser(description=__doc__)
cli.add_argument('--bin', type=Path, help='Lean 4.34.1 bin directory (default: use PATH in lean/)')
source = cli.add_mutually_exclusive_group()
source.add_argument('--packages', type=Path, help='prebuilt packages (default: lean/.lake/packages)')
source.add_argument('--fetch', action='store_true', help='use Lake to fetch the pinned Mathlib imports first')
cli.add_argument('--jobs', type=int, default=3)
cli.add_argument('--core-cache', type=Path, help='optional trusted directory of previously built core modules')
args = cli.parse_args()
if args.jobs < 1: cli.error('jobs must be positive')
def executable(name):
    if args.bin is None: return name
    return args.bin.absolute()/(name+'.exe' if os.name == 'nt' else name)

lean = executable('lean')
pkg = (args.packages or root/'.lake/packages').resolve()
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
records = [json.loads((archive/f).read_text(encoding='utf8')) for f in ['rebuild.json','review.json']]
if records[1]['source_rebuild'] != sha(archive/'rebuild.json'):
    raise ValueError('Inconsistent build records')
lock = json.loads((root/'lake-manifest.json').read_text(encoding='utf8'))
pins = {dep['name']: dep['rev'] for dep in lock['packages']}
if pins.get('mathlib') != records[0]['mathlib_head']:
    raise ValueError('Lake manifest and recorded Mathlib commit disagree')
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
print('Expected Mathlib commit:',pins['mathlib'],flush=True)
deps = {}
imports = set()
for m in modules:
    src = (root/(m+'.lean')).read_text(encoding='utf-8-sig')
    deps[m] = set()
    for line in re.findall(r'(?m)^\s*(?:(?:public|meta|private)\s+)*import[ \t]+([^\n]+)',src):
        for imp in line.split('--')[0].split():
            if imp in modules: deps[m].add(imp)
            elif imp.startswith('Mathlib.'): imports.add(imp)
            elif imp!='Std': raise ValueError('Unexpected import: '+imp)
if args.fetch:
    subprocess.run([executable('lake'),'exe','cache','get',*sorted(imports)],
                   cwd=root,env=env,check=True)
    if json.loads((root/'lake-manifest.json').read_text(encoding='utf8')) != lock:
        raise ValueError('Lake changed the dependency lock during setup')
libs = [pkg/name/'.lake/build/lib/lean' for name in pins]
libs = [p for p in libs if p.is_dir()]
mathlib = pkg/'mathlib'
for imp in sorted(imports):
    obj = (mathlib/'.lake/build/lib/lean'/Path(*imp.split('.'))).with_suffix('.olean')
    if not obj.is_file():
        cli.error(f'Missing {obj}. Run with --fetch or supply a matching --packages directory.')
for name,pin in pins.items():
    meta = pkg/name/'.git'
    if not meta.exists():
        if name == 'mathlib': print('Mathlib Git metadata unavailable. Check the revision independently.',flush=True)
        continue
    head = meta/'HEAD'
    commit = head.read_text(encoding='utf8').strip() if head.is_file() else ''
    if not commit or commit.startswith('ref: '):
        commit = subprocess.check_output(['git','-C',str(pkg/name),'rev-parse','HEAD'],encoding='utf8').strip()
    if commit != pin: raise ValueError(f'{name} HEAD: {commit}, expected {pin}')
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
