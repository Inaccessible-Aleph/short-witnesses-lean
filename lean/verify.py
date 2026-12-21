"""Rebuild the paper proofs. Check finite interfaces, explicit applications and extensions."""
from pathlib import Path
import contextlib, argparse, concurrent.futures as pool, hashlib, json, os, re, subprocess, sys, tempfile

root = Path(__file__).resolve().parent
archive = root/'verified'
cli = argparse.ArgumentParser(description=__doc__)
cli.add_argument('--bin', type=Path, help='Lean 4.34.1 bin directory (default: use PATH in lean/)')
source = cli.add_mutually_exclusive_group()
source.add_argument('--packages', type=Path, help='prebuilt packages (default: lean/.lake/packages)')
source.add_argument('--fetch', action='store_true', help='use Lake to fetch the pinned Mathlib imports first')
cli.add_argument('--jobs', type=int, default=3)
cli.add_argument('--core-cache', type=Path, help='optional trusted directory of previously built core modules')
cli.add_argument('--full', action='store_true', help='check all supplementary sources and reference logs')
cli.add_argument('--build-dir', type=Path, help='retain fresh objects for inspection in a new directory')
args = cli.parse_args()
if args.build_dir and args.core_cache: cli.error('--build-dir requires a fresh project build')
if args.full and args.core_cache: cli.error('--full requires a fresh project build')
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
paper = json.loads((archive/'paper.json').read_text(encoding='utf8'))
interfaces = [f'Branching.Program.PaperChecks.{name}' for name in (
    'oneWitness', 'compatibleReadOnce', 'compatibleLength', 'rareFalsePositives', 'predictionTime')]
for name in ['Check', 'PaperCheck']:
    if sha(root/(name+'.lean')) != paper['checks'][name]:
        raise ValueError('Check source mismatch: '+name)
modules = set()
goals = []
for rec in records:
    for name,digest in rec['module_sha256'].items():
        if sha(root/(name+'.lean')) != digest: raise ValueError('Source mismatch: '+name)
        modules.add(name)
    goals.extend(rec['targets'])
if len(modules)!=153 or len(goals)!=21 or len(set(goals))!=21:
    raise ValueError('Unexpected core manifest')
base = frozenset(modules)
for name,digest in paper['module_sha256'].items():
    if name in base or sha(root/(name+'.lean')) != digest:
        raise ValueError('Extension source mismatch: '+name)
    modules.add(name)
extra = paper['targets']
if not extra or len(set(extra)) != len(extra):
    raise ValueError('Missing or duplicate extension targets')
if {f.stem for f in root.glob('*.lean')} != modules | {'Check','PaperCheck'}:
    raise ValueError('The manifests do not cover the source tree exactly')
goals.extend(interfaces)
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
checks = root.parent/'checks'
companions = {'Complexity': 1, 'Disclosure': 12, 'Events': 3, 'Sampling': 2, 'Dependencies': 0,
              'RefereeBlock': 1, 'RefereeClaims': 2, 'RefereeClock': 1, 'RefereeOrdinary': 1,
              'RefereeTransition': 1, 'RefereeDependencies': 0}
if args.full:
    if {p.stem for p in checks.glob('*.lean')} != set(companions):
        raise ValueError('Supplementary check list does not match checks/')
    if len(extra) != 174:
        raise ValueError('Unexpected paper target count')
    for name in companions:
        code = (checks/(name+'.lean')).read_text(encoding='utf-8-sig')
        for imp in re.findall(r'(?m)^import\s+([\w.]+)',code):
            if imp.startswith('Mathlib.'):
                imports.add(imp)
            elif imp != 'Std' and imp not in modules:
                raise ValueError('Unexpected check import: '+imp)
    print('Full audit. Initial project objects: 0. Compiler jobs:',args.jobs,flush=True)
    imports.add('Mathlib.NumberTheory.Bertrand')
    for src in [p for d in ['coding','harmonic'] for p in (root.parent/d).glob('*.lean')]:
        imports.update(re.findall(r'(?m)^import (Mathlib\.[\w.]+)',src.read_text(encoding='utf8')))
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
        raise RuntimeError(f'Lean {cmd} exited with status {p.returncode} (0x{p.returncode & 0xffffffff:08x})\n{p.stdout}')
    return p.stdout
def fresh_build():
    if args.build_dir is None:
        return tempfile.TemporaryDirectory(prefix='bp-lean-')
    dest = args.build_dir.resolve()
    if dest.exists():
        cli.error('--build-dir must name a new directory')
    dest.mkdir()
    return contextlib.nullcontext(dest)
with fresh_build() as tmp:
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
                print(f'{len(done)}/{len(modules)} {m}',flush=True)
    def audit(name, expected):
        report = run(name+'.lean')
        found = re.findall(r"(?m)^'([^']+)' (?:does not depend on any axioms|depends on axioms:)",report)
        if found != expected:
            raise RuntimeError(f'{name}: unexpected declarations or order: {found!r}')
        for g in expected:
            if "'"+g+"' does not depend on any axioms" in report:
                continue
            m = re.search(re.escape("'"+g+"' depends on axioms:")+r"\s*\[([^\]]*)\]",report)
            if not m or {x.strip() for x in m.group(1).split(',')}-{'Classical.choice','propext','Quot.sound'}:
                raise RuntimeError('Check failed: '+g)
        return report

    finite = audit('Check',goals)
    supplement = audit('PaperCheck',extra)
    matched = {}
    def compare(log, actual):
        if actual.strip() != log.read_text(encoding='utf8').strip():
            raise RuntimeError('Transcript mismatch: '+log.name)
        matched[log] = len(re.findall(r"(?m)^'[^']+' (?:does not depend on any axioms|depends on axioms:)",actual))

    def check_companion(name):
        log = checks/((name if name.startswith('Referee') else name.lower())+'.log')
        expected = re.findall(r"(?m)^'([^']+)' (?:does not depend on any axioms|depends on axioms:)",
                              log.read_text(encoding='utf8'))
        if len(expected) != companions[name] or len(set(expected)) != len(expected):
            raise ValueError('Unexpected reference report count: '+name)
        report = audit('../checks/'+name,expected)
        # This comparison also pins the selected proof-body references for both traversals.
        compare(log,report)
        return len(expected)

    if args.full:
        compare(root/'check.log',finite)
        compare(root/'paper-check.log',supplement)
        print('Matched both main type and axiom transcripts.',flush=True)
        # Limit simultaneous import closures. The broadest proof traversal runs alone.
        traversal = 'RefereeDependencies'
        with pool.ThreadPoolExecutor(max_workers=min(2, args.jobs)) as workers:
            tests = {name: workers.submit(check_companion,name) for name in companions if name != traversal}
            for name,task in tests.items():
                print(f'{name} matched ({task.result()} axiom reports).',flush=True)
        print(f'{traversal} matched ({check_companion(traversal)} axiom reports).',flush=True)
        routes = subprocess.check_output(
            [sys.executable,'-B','-X','utf8',str(checks/'routes.py'),'--lean',str(lean)],
            cwd=root,env=env,encoding='utf8')
        compare(checks/'routes.log',routes)
        print(routes.strip(),flush=True)
        print(f'Matched {len(matched)} records with {sum(matched.values())} reports '
              '(includes the route check).',flush=True)
    else:
        (root/'check.log').write_text(finite,encoding='utf8',newline='\n')
        (root/'paper-check.log').write_text(supplement,encoding='utf8',newline='\n')
    # These sources are compiled after the two base transcripts so their imports
    # resolve only against this run's objects and the pinned upstream libraries.
    stages = {}
    def stage(name, driver):
        report = out/(name+'.json')
        if report.exists(): raise FileExistsError(report)
        before = set(out.glob('*.olean'))
        subprocess.run([sys.executable, '-B', '-X', 'utf8', str(root.parent/name/driver),
                        '--out', str(out), '--lean', str(lean), '--stats', str(report)],
                       cwd=root, env=env, check=True)
        result = json.loads(report.read_text(encoding='utf8'))
        created = {p.stem for p in set(out.glob('*.olean'))-before}
        if created != {p.stem for p in (root.parent/name).glob('*.lean')} | (
                {'TimeDistribution'} if name=='stronger' else set()):
            raise RuntimeError('Unexpected objects in '+name)
        if not result or not all(type(n) is int and n >= 0 for n in result.values()):
            raise RuntimeError('Invalid stage report for '+name)
        stages[name] = result

    stage('corollaries','audit.py')
    print(f'PASS: {len(base)} base modules, {len(modules-base)} extension modules, '
          f'21 statements, 5 explicit applications, {len(extra)} extension checks.',flush=True)

    if args.full:
        # These direct applications use both sets of theorems in the current fresh build.
        endpoint = checks/'endpoints'
        if {p.name for p in endpoint.glob('*.lean')} != {'TimeDistribution.lean'}:
            raise ValueError('Endpoint check list mismatch')
        names = ['Branching.Program.Paper.Time.' + t for t in ('cap','short_time','almost_all')]
        report = audit('../checks/endpoints/TimeDistribution', names)
        compare(endpoint/'TimeDistribution.log', report)
        print('PASS: TimeDistribution matched (3 axiom reports).', flush=True)
        stage('stronger','verify.py')
        stage('joint','verify.py')
        stage('eighth','verify.py')
        stage('fine','verify.py')
        stage('coding','verify.py')
        stage('harmonic','verify.py')
        stages['main'] = {str(p.relative_to(root.parent).as_posix()):v for p,v in matched.items()}
        nobj = len(list(out.glob('*.olean')))
        nsrc = sum(len(list(d.glob('*.lean'))) for d in [root,checks,endpoint,
                   *(root.parent/x for x in ('corollaries','stronger','joint','eighth','fine','coding','harmonic'))])
        nlog = sum(len(t) for t in stages.values())
        nax = sum(sum(t.values()) for t in stages.values())
        totals = dict(objects=nobj, sources=nsrc, reports=nax, transcripts=nlog)
        ext = json.loads((root.parent/'harmonic/manifest.json').read_text(encoding='utf8'))
        added = len(ext['order'])
        checks_expected = {name:len(v) for name,v in ext['checks'].items()}
        if stages['harmonic'] != checks_expected:
            raise RuntimeError('The harmonic stage did not check all registered conclusions')
        if totals != dict(objects=336+added, sources=349+added,
                          reports=631+sum(checks_expected.values()), transcripts=34+len(checks_expected)):
            raise RuntimeError('Incomplete full run: '+str(totals))
        (out/'verified.json').write_text(json.dumps(dict(totals=totals, stages=stages),
                                           indent=2)+'\n',encoding='utf8')
        print(f'PASS: Full verification totals {nobj} project objects, {nsrc} Lean sources, '
              f'{nax} axiom reports and {nlog} transcripts (including the route check).',flush=True)
