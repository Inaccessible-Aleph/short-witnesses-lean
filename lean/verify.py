"""Rebuild this paper's Lean modules in a new directory, then audit the theorem list."""
import argparse, concurrent.futures as futures, hashlib, json, os, re, subprocess, tempfile, time
from pathlib import Path
from contextlib import nullcontext

here = Path(__file__).resolve().parent
read = lambda p: p.read_text(encoding="utf-8-sig")
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
def check(b, msg):
    if not b:
        raise SystemExit(msg)

def term_source(modules,names):
    qs = ",\n    ".join("`"+s for s in names)
    return "import Lean\n"+"".join(f"import {m}\n" for m in modules)+"""
open Lean
set_option maxHeartbeats 0
run_cmd do
  let names : Array Name := #[
    """+qs+"""]
  let f ← IO.FS.Handle.mk "term-types.txt" .write
  let e ← getEnv
  for n in names do
    let some c := e.find? n | throwError "Unknown declaration {n}"
    f.putStrLn (Json.compress (toJson (reprStr (c.levelParams,c.type))))
"""
def term_rows(obj,names):
    vals=(obj/"term-types.txt").read_bytes().splitlines()
    check(len(vals) == len(names),"Missing terms")
    return "".join(n+"\t"+hashlib.sha256(t).hexdigest()+"\n" for n,t in zip(names,vals))

def verify(a):
    check(a.jobs > 0, "--jobs must be positive")
    env = os.environ.copy()
    for k in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LEAN_OPTS", "LEAN_ARGS"):
        env.pop(k, None)
    def run(cmd, cwd=here):
        return subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, text=True,
                              encoding="utf-8", errors="replace")
    lock = here / "lake-manifest.json"
    version = read(here / "lean-toolchain").strip().split(":v")[-1]
    if a.fetch:
        check(not a.packages, "Use either --packages or --fetch.")
        saved = json.loads(read(lock))
        externals = {i for p in here.glob("*.lean") for i in re.findall(r"(?m)^import\s+(Mathlib\.[\w.]+)",read(p))}
        subprocess.run(["lake", "exe", "cache", "get", *sorted(externals)], cwd=here, env=env, check=True)
        check(json.loads(read(lock)) == saved, "Lake rewrote the locked manifest")
    pkg = (a.packages or here / ".lake/packages").resolve()
    libs = []
    for d in json.loads(read(lock))["packages"]:
        path = pkg / d["name"]
        lib = path / ".lake/build/lib/lean"
        check(lib.is_dir() or d["name"] == "Cli", f"Missing {lib}. Use --fetch.")
        git = run(["git", "-C", path, "rev-parse", "HEAD"])
        check(not git.returncode and git.stdout.strip() == d["rev"], f"Wrong revision for {path}")
        if lib.is_dir():
            libs.append(lib)
    lean = a.lean
    v = run([lean, "--version"])
    check(not v.returncode and ("version " + version + ",") in v.stdout, v.stdout+v.stderr)
    print(v.stdout.strip(), flush=True)
    files = {p.stem:p for p in here.glob("*.lean")}
    deps = {}
    for m,p in files.items():
        src = read(p)
        check(not re.search(r"\b(sorry|admit|sorryAx|native_decide|axiom)\b", src), f"Unreviewed proof token in {p}")
        deps[m] = {i for i in re.findall(r"(?m)^import\s+([\w.]+)", src) if i in files}
    for p in libs:
        check(not any((p/(m+".olean")).is_file() for m in files),
              f"Local project object in upstream search directory {p}")
    records = [r.split("\t") for r in read(here / "results.tsv").splitlines()[1:]]
    names = [r[2] for r in records]
    check(len(names)==len(set(names)) and names and all(r[1] in files for r in records), "Bad result list")
    check(len(files)==330 and len(names)==213, "Wrong module or statement count")
    reachable = set()
    def visit(m):
        if m in reachable:
            return
        reachable.add(m)
        for child in deps[m]:
            visit(child)
    visit("Paper")
    check(reachable == set(files), "Modules missing from Paper.lean")
    expected = read(here / "types.sha256").splitlines()
    check([s.split("\t",1)[0] for s in expected]==names, "Incomplete or reordered type list")
    snapshot = {m:sha(p) for m,p in files.items()}
    print("Initial project objects on the search path = 0",flush=True)
    audit = term_source(["Paper"],names)+"\n\n" + "".join(
        f"#check {n}\n#print axioms {n}\n" for n in names)
    start = time.monotonic()
    if a.build_dir:
        target = a.build_dir.resolve()
        check(not target.exists(), "--build-dir must name a new directory")
        target.mkdir(parents=True)
        dest = nullcontext(target)
    else:
        dest = tempfile.TemporaryDirectory(prefix="proof-")
    with dest as temp:
        obj = Path(temp)
        print(f"Fresh directory, {len(libs)} upstream libraries, {len(files)} modules, {a.jobs} workers", flush=True)
        env["LEAN_PATH"] = os.pathsep.join(map(str, [obj]+libs))
        inputs = {}
        def compile_one(m):
            inputs[m] = sha(files[m])
            return run([lean, "-j", "2", "-o", obj/(m+".olean"), files[m].name])
        done, todo, running, bad = set(), set(files), {}, set()
        with futures.ThreadPoolExecutor(max_workers=a.jobs) as pool:
            while todo or running:
                for m in sorted(todo):
                    if len(running) >= a.jobs:
                        break
                    if deps[m] <= done:
                        todo.remove(m)
                        running[pool.submit(compile_one, m)] = m
                if not running:
                    break
                for f in futures.wait(running, return_when=futures.FIRST_COMPLETED).done:
                    m = running.pop(f)
                    p = f.result()
                    output = p.stdout + p.stderr
                    if p.returncode or output.strip() or not (obj/(m+".olean")).is_file():
                        bad.add(m)
                        print(f"FAIL {m}\n{output}",flush=True)
                    else:
                        done.add(m)
                        print(f"{len(done)}/{len(files)} {m}",flush=True)
        check(done == set(files), f"Failed {sorted(bad)}, blocked {len(todo)}")
        check(inputs == snapshot == {m:sha(p) for m,p in files.items()}, "Changed source during compilation")
        (obj / "Statements.lean").write_text(audit,encoding="utf8")
        p = run([lean, "-j", "2", "Statements.lean"],obj)
        out = p.stdout + p.stderr
        if a.transcript:
            a.transcript.write_text(out, encoding="utf8",newline="\n")
        check(not p.returncode and not re.search("warning:|error[:(]",out),out[:2500])
        allowed = {"propext","Classical.choice","Quot.sound"}
        lines = re.findall(r"'([^'\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",out)
        check([n for n,_ in lines] == names, "Missing or unexpected axiom reports")
        for n,ax in lines:
            check(not ax or {s.strip() for s in ax.split(",")} <= allowed, "Unexpected axioms for "+n)

        actual = term_rows(obj,names).splitlines()
        (obj / "types.sha256").write_text("\n".join(actual)+"\n",encoding="utf8",newline="\n")
        if expected != actual:
            miss = [n for n,x,y in zip(names,expected,actual) if x!=y]
            raise SystemExit("Type mismatch: "+str(miss))
        counts = dict(modules=len(done), declarations=len(names), axiom_reports=len(lines),
                      matching_types=len(actual), upstream_revisions=len(json.loads(read(lock))["packages"]),
                      initial_project_objects=0, sources_sha256={m:inputs[m] for m in sorted(inputs)})
        (obj/"verified.json").write_text(json.dumps(counts,indent=2)+"\n",encoding="utf8",newline="\n")
        print(f"PASS {len(done)} modules, {len(names)} declarations, {len(lines)} axiom checks, {len(actual)} matching types, {time.monotonic()-start:.1f}s",flush=True)

if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--jobs",type=int,default=2)
    cli.add_argument("--lean",default="lean")
    cli.add_argument("--fetch",action="store_true")
    cli.add_argument("--packages",type=Path)
    cli.add_argument("--transcript",type=Path)
    cli.add_argument("--build-dir",type=Path, help="Leave checked objects in a newly created directory")
    verify(cli.parse_args())
