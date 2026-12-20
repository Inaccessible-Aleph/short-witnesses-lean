"""Last stage of lean/verify.py --full. Use only the objects of the current build."""
from pathlib import Path
import argparse, hashlib, json, os, re, subprocess

root = Path(__file__).resolve().parent
cli = argparse.ArgumentParser(description=__doc__)
cli.add_argument('--out', type=Path, required=True)
cli.add_argument('--lean', required=True)
args = cli.parse_args()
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
if len(modules) != 12 or len(set(modules)) != len(modules):
    raise ValueError('Unexpected number or duplication of files')
for name in modules:
    source = (root/(name+'.lean')).read_text(encoding='utf8')
    plain = re.sub(r'/\-.*?\-/|--[^\n]*', '', source, flags=re.S)
    if re.search(r'\b(?:sorry|admit|sorryAx|axiom|native_decide)\b',plain):
        raise ValueError('Proof escape in '+name)
    digest = hashlib.sha256((root/(name+'.lean')).read_bytes()).hexdigest()
    if manifest['sha256'][name] != digest:
        raise ValueError('Source hash mismatch for '+name)
if {n:len(t) for n,t in manifest['checks'].items()} != {'TimeAudit':2,'StrongerChecks':23}:
    raise ValueError('Expected two review results and 23 further checks')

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

# The endpoint was typechecked above without -o. Recompile it here as an import.
endpoints = root.parent/'checks'/'endpoints'
report = compile_module(endpoints, 'TimeDistribution')
if report != (endpoints/'TimeDistribution.log').read_text(encoding='utf8').strip():
    raise RuntimeError('Endpoint transcript changed on compilation')
for i, name in enumerate(modules,1):
    report = compile_module(root, name)
    if name in manifest['checks']:
        expected = manifest['checks'][name]
        hits = re.findall(r"(?m)^'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",report)
        if [h[0] for h in hits] != expected:
            raise RuntimeError('Unexpected declarations in '+name)
        for target, deps in hits:
            used = {s.strip() for s in deps.split(',') if s.strip()}
            if used - {'propext','Quot.sound','Classical.choice'}:
                raise RuntimeError('Unexpected axioms for '+target)
        if (root/(name+'.log')).read_text(encoding='utf8').strip() != report:
            raise RuntimeError('Transcript mismatch for '+name)
    elif report:
        raise RuntimeError('Unexpected messages in '+name+'\n'+report)
    print(f'{i}/{len(modules)} {name}',flush=True)
if len(list(out.glob('*.olean'))) != 261:
    raise RuntimeError('Unexpected final project object count')
print('PASS: 12 strengthening files, 25 axiom reports in 2 matched transcripts.',flush=True)
print('PASS: Full verification totals 261 project objects, 274 Lean sources, '
      '288 axiom reports and 27 transcripts.',flush=True)
