"""Check the additional consequences in the build environment of lean/verify.py."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

root = Path(__file__).resolve().parent
cli = argparse.ArgumentParser(description=__doc__)
cli.add_argument('--out', type=Path, required=True)
cli.add_argument('--lean', required=True)
cli.add_argument('--stats',type=Path,help='write matched transcript counts for the parent')
args = cli.parse_args()
tally = {}
dest = args.out.resolve(strict=True)
if Path(os.environ['LEAN_PATH'].split(os.pathsep)[0]).resolve() != dest:
    raise RuntimeError('The first import directory must be the current build.')
prefix = subprocess.check_output([args.lean, '--print-prefix'], cwd=root.parent/'lean',
                                 encoding='utf-8').strip()
lean = Path(prefix)/'bin'/('lean.exe' if os.name == 'nt' else 'lean')
rec = json.loads((root/'manifest.json').read_text(encoding='utf-8'))
modules = rec['order']
if len(modules) != 19 or len(set(modules)) != 19 or modules[-1] != 'ProofLinks':
    raise ValueError('Unexpected extensions')
if {p.stem for p in root.glob('*.lean')} != set(modules) or set(rec['sources']) != set(modules):
    raise ValueError('The corollary manifest must cover every source exactly.')
logs = rec['reports']
if {p.stem for p in (root/'logs').glob('*.log')} != set(logs) or len(logs) != 10:
    raise ValueError('Transcript list mismatch')
targets = [n for name in modules for n in logs.get(name, [])]
if len(targets) != 35 or len(set(targets)) != len(targets):
    raise ValueError('Unexpected target list')
permitted = {'propext', 'Classical.choice', 'Quot.sound'}
for name in modules:
    src = root/(name+'.lean')
    obj = dest/(name+'.olean')
    if obj.exists():
        raise FileExistsError(obj)
    if hashlib.sha256(src.read_bytes()).hexdigest() != rec['sources'][name]:
        raise ValueError('Source digest mismatch: '+name)
    if re.search(r'\b(sorry|admit|sorryAx|axiom|native_decide)\b',
                 re.sub(r'/\-.*?\-/|--[^\n]*', '', src.read_text(encoding='utf-8-sig'), flags=re.S)):
        raise ValueError('Unexpected proof escape: '+name)
    proc = subprocess.run([lean, '-j', '2', '-M', '4800', '-o', obj, src.name],
                          cwd=root, encoding='utf-8', stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT)
    output = proc.stdout.strip()
    if proc.returncode or re.search(r'\b(error|warning|sorryAx)\b', output):
        raise RuntimeError(f'{name} failed ({proc.returncode})\n{output}')
    ref = (root/'logs'/(name+'.log')).read_text(encoding='utf-8').strip() if name in logs else ''
    if ref != output:
        raise RuntimeError('Transcript mismatch: '+name+'\n'+output)
    matches = re.findall(r"(?m)^'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])", output)
    if [n for n, _ in matches] != logs.get(name, []):
        raise RuntimeError('Unexpected axiom reports: '+name)
    for n, deps in matches:
        if {a.strip() for a in deps.split(',') if a.strip()} - permitted:
            raise RuntimeError('Unexpected axiom: '+n)
    if name in logs: tally[name] = len(matches)
    print(f'{name} checked ({len(matches)} axiom reports).', flush=True)
print('PASS: 19 consequence files. All 10 transcripts matched (35 axiom reports).', flush=True)

if args.stats: args.stats.write_text(json.dumps(tally),encoding='utf8')
