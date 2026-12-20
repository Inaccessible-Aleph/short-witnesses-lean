"""Eighth-root clock, endpoint examples and the encoded quadratic comparison stage of lean/verify.py --full. Use only the objects of the current build."""
from pathlib import Path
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
if len(modules) != 14 or len(set(modules)) != len(modules):
    raise ValueError('Unexpected number or duplication of files')
for name in modules:
    source = (root/(name+'.lean')).read_text(encoding='utf8')
    plain = re.sub(r'/\-.*?\-/|--[^\n]*', '', source, flags=re.S)
    if re.search(r'\b(?:sorry|admit|sorryAx|axiom|native_decide)\b',plain):
        raise ValueError('Proof escape in '+name)
    digest = hashlib.sha256((root/(name+'.lean')).read_bytes()).hexdigest()
    if manifest['sha256'][name] != digest:
        raise ValueError('Source hash mismatch for '+name)
if {n:len(t) for n,t in manifest['checks'].items()} != {'EighthChecks':72}:
    raise ValueError('Expected 72 eighth checks')

def compile_module(folder, name):
    output = out/(name+'.olean')
    if output.exists():
        raise ValueError('Refusing a previous object for '+name)
    cmd = [lean, '-j', '2', '-M', '4800', '-o', str(output), name+'.lean']
    proc = subprocess.run(cmd, cwd=folder, encoding='utf8', errors='replace',
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if proc.returncode or re.search(r'\b(?:error|warning|sorryAx)\b',proc.stdout):
        raise RuntimeError(f'Lean failed on {name} (exit {proc.returncode})\n{proc.stdout}')
    if not output.is_file():
        raise RuntimeError('Missing object '+name)
    return proc.stdout.strip()

if modules[-1] != 'EighthChecks' or set(manifest['sha256']) != set(modules):
    raise ValueError('Invalid end of manifest or inconsistent source list')
if len(set(manifest['checks']['EighthChecks'])) != 72:
    raise ValueError('Repeated theorem')
if list(root.glob('*.log')) != [root/'EighthChecks.log']:
    raise ValueError('Unexpected eighth transcript list')
for i,name in enumerate(modules,1):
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
        tally[name] = len(hits)
    elif report:
        raise RuntimeError('Unexpected messages in '+name+'\n'+report)
    print(f'{i}/{len(modules)} {name}',flush=True)
if args.stats: args.stats.write_text(json.dumps(tally),encoding='utf8')
print(f'PASS: {len(modules)} files for the eighth-root bound and comparisons, {sum(tally.values())} axiom reports in '
      f'{len(tally)} matched transcript.',flush=True)
