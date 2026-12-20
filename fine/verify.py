"""Fine clock, fixed-mask repair, endpoint and bit-test comparison stage of lean/verify.py --full. Use only the objects of the current build."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import argparse, hashlib, json, os, re, subprocess

root = Path(__file__).resolve().parent
cli = argparse.ArgumentParser(description=__doc__)
cli.add_argument('--out', type=Path, required=True)
cli.add_argument('--lean', required=True)
cli.add_argument('--stats',type=Path,help='write matched transcript counts for the parent')
args = cli.parse_args()
tally = {}
out = args.out.resolve(strict=True)
if Path(os.environ['LEAN_PATH'].split(os.pathsep)[0]).resolve() != out:
    raise ValueError('Expected the fresh project output directory first on LEAN_PATH')
# Resolve elan relative to lean/lean-toolchain before changing the compiler's cwd.
prefix = subprocess.check_output([args.lean,'--print-prefix'],cwd=root.parent/'lean',
                                 encoding='utf8').strip()
lean = Path(prefix)/'bin'/('lean.exe' if os.name == 'nt' else 'lean')
manifest = json.loads((root/'manifest.json').read_text(encoding='utf8'))
modules = manifest['order']
if sorted(p.stem for p in root.glob('*.lean')) != sorted(modules):
    raise ValueError('Unexpected set of proof files')
if len(modules) != 34 or len(set(modules)) != len(modules):
    raise ValueError('Unexpected number or duplication of files')
for name in modules:
    source = (root/(name+'.lean')).read_text(encoding='utf8')
    plain = re.sub(r'/\-.*?\-/|--[^\n]*', '', source, flags=re.S)
    if re.search(r'\b(?:sorry|admit|sorryAx|axiom|native_decide)\b',plain):
        raise ValueError('Proof escape in '+name)
    digest = hashlib.sha256((root/(name+'.lean')).read_bytes()).hexdigest()
    if manifest['sha256'][name] != digest:
        raise ValueError('Source hash mismatch for '+name)
if {n:len(t) for n,t in manifest['checks'].items()} != {
        'ReviewZero':1,'ReviewBridge':3,'ReviewStep':5,'FineChecks':132}:
    raise ValueError('Expected 141 checks across four transcripts')

def compile_module(folder, name):
    output = out/(name+'.olean')
    if output.exists():
        raise ValueError('Refusing a previous object for '+name)
    cmd = [lean, '-j', '2', '-M', '5600', '-o', str(output), name+'.lean']
    proc = subprocess.run(cmd, cwd=folder, encoding='utf8', errors='replace',
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if proc.returncode or re.search(r'\b(?:error|warning|sorryAx)\b',proc.stdout):
        raise RuntimeError(f'Lean failed on {name} (exit {proc.returncode})\n{proc.stdout}')
    if not output.is_file():
        raise RuntimeError('Missing object '+name)
    return proc.stdout.strip()

if modules[-1] != 'FineChecks' or set(manifest['sha256']) != set(modules):
    raise ValueError('Invalid end of manifest or inconsistent source list')
all_names = [n for seq in manifest['checks'].values() for n in seq]
if len(set(all_names)) != len(all_names):
    raise ValueError('Repeated theorem')
if {p.stem for p in root.glob('*.log')} != set(manifest['checks']):
    raise ValueError('Unexpected fine transcript list')
def check(name):
    report = compile_module(root, name)
    if name in manifest['checks']:
        pattern = r"(?m)^'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])"
        hits = re.findall(pattern,report)
        if [h[0] for h in hits] != manifest['checks'][name]:
            raise RuntimeError('Unexpected declaration sequence: '+name)
        for target, deps in hits:
            used = {s.strip() for s in deps.split(',') if s.strip()}
            if used - {'propext','Quot.sound','Classical.choice'}:
                raise RuntimeError('Unexpected axioms for '+target)
        if (root/(name+'.log')).read_text(encoding='utf8').strip() != report:
            raise RuntimeError('Transcript mismatch for '+name)
        return len(hits)
    elif report:
        raise RuntimeError('Unexpected messages in '+name+'\n'+report)

# Only start a compilation once its local imports have been checked. Keep
# the transcript and status order deterministic even if jobs finish early.
prereq = {}
for i,name in enumerate(modules):
    imports = re.findall(r'(?m)^import (\w+)', (root/(name+'.lean')).read_text(encoding='utf8'))
    prereq[name] = set(imports).intersection(modules)
    if prereq[name] - set(modules[:i]):
        raise ValueError('Dependency order: '+name)
jobs = int(os.environ.get('BP_FINE_JOBS','3'))
if jobs < 1:
    raise ValueError('BP_FINE_JOBS must be positive')
done, running = {}, {}
pending = list(modules)
printed = 0
with ThreadPoolExecutor(max_workers=jobs) as pool:
    while pending or running:
        for name in list(pending):
            if len(running) == jobs:
                break
            if prereq[name].issubset(done):
                pending.remove(name)
                running[pool.submit(check,name)] = name
        if not running:
            raise RuntimeError('Missing dependency')
        for future in wait(running,return_when=FIRST_COMPLETED).done:
            name = running.pop(future)
            done[name] = future.result()
        while printed < len(modules) and modules[printed] in done:
            name = modules[printed]
            if done[name] is not None:
                tally[name] = done[name]
            printed += 1
            print(f'{printed}/{len(modules)} {name}',flush=True)
if args.stats: args.stats.write_text(json.dumps(tally),encoding='utf8')
print(f'PASS: {len(modules)} files for the fine clock, fixed layers and comparisons, {sum(tally.values())} axiom reports in '
      f'{len(tally)} matched transcripts.',flush=True)
