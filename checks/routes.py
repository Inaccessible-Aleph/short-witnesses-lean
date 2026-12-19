"""Check the two Lemma 4 import closures and apply the clock proof at the discrete type."""
import argparse
from pathlib import Path
import re
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
lean = root / 'lean'
cli = argparse.ArgumentParser(description=__doc__)
cli.add_argument('--sources-only', action='store_true', help='omit the final Lake type check')
cli.add_argument('--lean', help='use this Lean executable on the caller-provided LEAN_PATH')
args = cli.parse_args()


def read(path):
    return path.read_text(encoding='utf-8-sig')


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def closure(module):
    seen = set()
    todo = [module]
    while todo:
        name = todo.pop()
        if name in seen:
            continue
        seen.add(name)
        code = read(lean / (name + '.lean'))
        for line in re.findall(r'(?m)^\s*(?:(?:public|meta|private)\s+)*import[ \t]+([^\n]+)', code):
            for dep in line.split('--')[0].split():
                if dep != 'Std' and not dep.startswith('Mathlib.'):
                    todo.append(dep)
    return seen


def statement(code, name):
    start = 'theorem ' + name + ' (K₀ δ : ℝ)'
    require(code.count(start) == 1, 'Cannot identify ' + name)
    return code.split(start)[1].split(' := by')[0]


clocks = closure('PaperContinuous')
schedule = closure('PaperLemmaFour')
require({'PaperClock', 'PaperGrid', 'PaperHistory', 'PaperDisclosure', 'PaperEntropy',
         'PaperUniform', 'PaperClockStep', 'PaperTruncated', 'PaperExtraction'} <= clocks,
        'Missing part of the clock proof')
require({'PaperInvisible', 'PaperDistance', 'PaperBuckets', 'ShortSchedule'} <= schedule,
        'Missing part of the discrete proof')
require(clocks & schedule <= {'PaperLimits'}, 'Unexpected shared project module')
print('Clock imports including root', len(clocks))
print('Discrete imports including root', len(schedule))
print('Shared project modules', sorted(clocks & schedule))
standalone = read(root / 'checks' / 'Disclosure.lean')
require(re.sub(r'(?m)^#print axioms .*\n', '', standalone).rstrip()
        == read(lean / 'PaperDisclosure.lean').rstrip(), 'Disclosure sources diverge')
sample = statement(read(root / 'checks' / 'Sampling.lean'), 'many_changes')
clock = statement(read(lean / 'PaperContinuous.lean'), 'clock_lemma4')
require(sample.replace('(_min :', '(hk :') == clock, 'Different statements')
print('The finite-sum statements agree up to one binder name.')
if args.sources_only:
    sys.exit(0)

# Require actual references in the proof bodies, including the main steps from §8.1.
steps = re.findall(r'(?m)^#print axioms (Branching\.Program\.Paper\.ClockProof\.\S+)$',
                   read(lean / 'PaperCheck.lean'))
require(len(steps) == len(set(steps)) == 24, 'Expected the 24 clock targets')
earlier = ['Branching.Program.Paper.' + n for n in (
    'Ordered.kraft', 'Ordered.certificate_cost', 'Ordered.uniform_cost',
    'Clock.common_scale', 'Clock.stop', 'Clock.propagate', 'History.entropy_derivative')]
helpers = ['Disclosure.symbol', 'Disclosure.truncate', 'Disclosure.distance']
modules = ', '.join('`' + name for name in sorted(clocks))
targets = ', '.join('``' + name for name in steps + earlier + helpers)

# Parse the actual discrete statement using just the clock proof and its imports.
source = f"""import PaperContinuous
open Filter Real
open scoped Topology Classical

theorem atSamplingType (K₀ δ : ℝ){sample} :=
  Branching.Program.Paper.ClockProof.clock_lemma4 K₀ δ _min pos _max

#print axioms atSamplingType

open Lean in
run_cmd do
  let env ← getEnv
  let localModules : Array Name := #[{modules}]
  let required : Array Name := #[{targets}]
  let mut seen : NameSet := {{}}
  let mut stack := [``atSamplingType]
  while !stack.isEmpty do
    let n :: tail := stack | break
    stack := tail
    if seen.contains n then continue
    seen := seen.insert n
    let some info := env.checked.get.find? n | throwError "Missing declaration {{n}}"
    let some body := info.value? true | continue
    for c in body.getUsedConstants do
      let some idx := env.getModuleIdxFor? c | continue
      if localModules.contains env.header.moduleNames[idx.toNat]! then
        stack := c :: stack
  for n in required do
    unless seen.contains n do throwError "Unreached proof {{n}}"
  IO.println s!"Proof bodies reach all {{required.size}} required declarations."
"""
command = [args.lean, '-j', '2', '-M', '4800'] if args.lean else ['lake', 'env', 'lean']
proc = subprocess.run([*command, '--stdin'], input=source, cwd=lean,
                      encoding='utf8', stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
print(proc.stdout.strip())
require(proc.returncode == 0, 'Lean rejected the application')
require(not re.search(r'\b(?:error|warning|sorryAx)\b', proc.stdout), 'Lean diagnostic')
require('Proof bodies reach all 34 required declarations.' in proc.stdout,
        'Missing proof dependency check')
match = re.search(r"'atSamplingType' depends on axioms:\s*\[([^\]]*)\]", proc.stdout)
require(match and set(match[1].replace(' ', '').split(',')) <=
        {'propext', 'Classical.choice', 'Quot.sound'}, 'Axiom check failed')
print('PASS: Lean accepted the clock proof at the discrete finite-sum type.')
