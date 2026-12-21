"""Exercise the verifier's failure paths and optional standalone clock build.

Use a fresh temporary directory for each test. Nothing is written to the input
object directory. This diagnostic does not contribute to the full-run counts.
"""
from pathlib import Path
import argparse
import json
import os
import shutil
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parents[1]
cli = argparse.ArgumentParser(description=__doc__)
cli.add_argument('--objects',type=Path,help='also replay the clock stage on these fresh build products')
cli.add_argument('--packages',type=Path,default=root/'lean/.lake/packages')
cli.add_argument('--bin',type=Path,help='directory of the pinned lean executable')
args = cli.parse_args()
compiler = str(args.bin.resolve()/('lean.exe' if os.name == 'nt' else 'lean')) if args.bin else 'lean'
lock = json.loads((root/'lean/lake-manifest.json').read_text(encoding='utf8'))
libs = [args.packages.resolve()/dep['name']/'.lake/build/lib/lean' for dep in lock['packages']]
env = dict(os.environ)
for key in ('LEAN_PATH','LEAN_SRC_PATH','LEAN_SYSROOT','LEAN_OPTS'):
    env.pop(key,None)
parent = ['lean/verify.py','--full','--packages',str(args.packages.resolve())]
if args.bin:
    parent += ['--bin',str(args.bin.resolve())]

def run(argv, expected_error=None):
    p = subprocess.run([sys.executable,'-B','-X','utf8',*argv],cwd=root,env=env,
                       encoding='utf8',errors='replace',stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    if 'Full verification totals' in p.stdout or 'PASS: Full verification' in p.stdout:
        raise RuntimeError('A partial run printed a global verification message')
    if expected_error is None:
        if p.returncode:
            raise RuntimeError(p.stdout)
    elif p.returncode == 0 or expected_error not in p.stdout:
        raise RuntimeError('Expected failure for '+str(argv[0])+'\n'+p.stdout)
    return p.stdout

with tempfile.TemporaryDirectory(prefix='bp-test-') as t:
    scratch = Path(t).resolve()
    out = scratch/'out'
    out.mkdir()
    run(parent+['--core-cache',str(out)],'--full requires a fresh project build')
    print('PASS full mode rejected a core cache',flush=True)
    run(parent+['--build-dir',str(out)],'--build-dir must name a new directory')
    print('PASS full mode rejected a pre-existing empty directory',flush=True)
    if list(out.iterdir()):
        raise RuntimeError('The refused build wrote files to the output directory')
    env['LEAN_PATH'] = os.pathsep.join(str(p) for p in [out,*libs] if p.is_dir())
    scratch_lean = scratch/'lean'
    scratch_lean.mkdir()
    shutil.copyfile(root/'lean/lean-toolchain',scratch_lean/'lean-toolchain')
    shutil.copytree(root/'joint',scratch/'joint',ignore=shutil.ignore_patterns('*.olean*','__pycache__'))
    with (scratch/'joint/JointBounds.lean').open('ab') as f:
        f.write(b'\n-- hash check\n')
    run([str(scratch/'joint/verify.py'),'--out',str(out),'--lean',compiler],
        'Source hash mismatch for JointBounds')
    print('PASS joint stage rejected an altered source before compilation',flush=True)
    shutil.copytree(root/'eighth',scratch/'eighth',ignore=shutil.ignore_patterns('*.olean*','__pycache__'))
    with (scratch/'eighth/DirectEighth.lean').open('ab') as f:
        f.write(b'\n-- hash check\n')
    run([str(scratch/'eighth/verify.py'),'--out',str(out),'--lean',compiler],
        'Source hash mismatch for DirectEighth')
    print('PASS eighth stage rejected an altered source before compilation',flush=True)
    shutil.copytree(root/'coding',scratch/'coding',ignore=shutil.ignore_patterns('*.olean*','__pycache__'))
    with (scratch/'coding/TightCodes.lean').open('ab') as f:
        f.write(b'\n-- hash check\n')
    run([str(scratch/'coding/verify.py'),'--out',str(out),'--lean',compiler],
        'Source hash mismatch for TightCodes')
    print('PASS coding stage rejected an altered source before compilation',flush=True)
    shutil.copytree(root/'harmonic',scratch/'harmonic',ignore=shutil.ignore_patterns('*.olean*','__pycache__'))
    with (scratch/'harmonic/PrimeTransfer.lean').open('ab') as f:
        f.write(b'\n-- hash check\n')
    run([str(scratch/'harmonic/verify.py'),'--out',str(out),'--lean',compiler],
        'Source hash mismatch for PrimeTransfer')
    print('PASS harmonic stage rejected an altered source before compilation',flush=True)
    shutil.copytree(root/'separation',scratch/'separation',ignore=shutil.ignore_patterns('*.olean*','__pycache__'))
    with (scratch/'separation/DigitMoments.lean').open('ab') as f:
        f.write(b'\n-- hash check\n')
    run([str(scratch/'separation/verify.py'),'--out',str(out),'--lean',compiler],
        'Source hash mismatch for DigitMoments')
    print('PASS separation stage rejected an altered source before compilation',flush=True)
    shutil.copytree(root/'fine',scratch/'fine',ignore=shutil.ignore_patterns('*.olean*','__pycache__'))
    with (scratch/'fine/DirectFine.lean').open('ab') as f:
        f.write(b'\n-- hash check\n')
    run([str(scratch/'fine/verify.py'),'--out',str(out),'--lean',compiler],
        'Source hash mismatch for DirectFine')
    print('PASS fine stage rejected an altered source before compilation',flush=True)
    if args.objects:
        sources = [p.stem for p in (root/'lean').glob('*.lean') if p.stem not in ('Check','PaperCheck')]
        sources += [p.stem for p in (root/'corollaries').glob('*.lean')]
        if len(set(sources)) != 248:
            raise RuntimeError('Unexpected input modules')
        for stem in sources:
            name = stem+'.olean'
            shutil.copyfile(args.objects/name,out/name)
        report = run(['stronger/verify.py','--out',str(out),'--lean',compiler])
        if not ('12 strengthening files, 25 axiom reports in 2 further transcripts.' in report
                and len(list(out.glob('*.olean'))) == 261 and not (out/'verified.json').exists()):
            raise RuntimeError('Standalone clock stage reported incorrect results\n'+report)
        print(report.rstrip())
        print('PASS standalone clock stage reported only its local results')
