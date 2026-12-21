"""Verify the six graph-level applications and replay a completed clean build."""
import argparse
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
proof = here.parent / "lean"
tools = runpy.run_path(str(proof / "verify.py"), run_name="interface_tools")
check, read, sha = (tools[x] for x in ("check", "read", "sha"))

def main():
    p = argparse.ArgumentParser(description=__doc__)
    opt = p.add_mutually_exclusive_group()
    opt.add_argument("--objects", type=Path, help="Audit an existing completed --build-dir from lean/verify.py")
    opt.add_argument("--build-dir", type=Path, help="Keep new project objects in this new directory")
    p.add_argument("--jobs", type=int, default=2)
    p.add_argument("--fetch", action="store_true", help="Fetch pinned upstream dependencies before the build")
    p.add_argument("--packages", type=Path)
    p.add_argument("--lean", default="lean")
    p.add_argument("--log-dir", type=Path, help="Save the statement and replay transcripts here")
    a = p.parse_args()
    if a.log_dir:
        a.log_dir.mkdir(parents=True, exist_ok=True)

    def record(name, val):
        if a.log_dir:
            (a.log_dir/name).write_text(val, encoding="utf8", newline="\n")

    os.environ["ELAN_TOOLCHAIN"] = read(proof/"lean-toolchain").strip()
    if a.objects:
        check(not a.fetch, "--fetch requires a new build")
        audit(a,a.objects.resolve(),record)
        return
    check(not (a.fetch and a.packages),"Choose one of --fetch or --packages")
    with tempfile.TemporaryDirectory(prefix="verify-") as tmp:
        obj = (a.build_dir or Path(tmp)/"objects").resolve()
        cmd = [sys.executable,"-B","-X","utf8",proof/"verify.py","--lean",a.lean,
               "--jobs",str(a.jobs),"--build-dir",obj]
        if a.fetch:
            cmd += ["--fetch"]
        if a.packages:
            cmd += ["--packages",a.packages.resolve()]
        if a.log_dir:
            cmd += ["--transcript",a.log_dir.resolve()/"statements.log"]
        subprocess.run(cmd,check=True)
        audit(a,obj,record)

def audit(a,obj,record):
    manifest = json.loads(read(obj/"verified.json"))
    sources = {f.stem:sha(f) for f in proof.glob("*.lean")}
    check(len(sources)==330 and manifest["sources_sha256"] == sources, "Wrong source snapshot")
    check({p.stem for p in obj.glob("*.olean")}==set(sources), "Wrong project objects")
    check(manifest["initial_project_objects"]==0 and manifest["matching_types"]==213,
          "Wrong build report")
    check(sha(obj/"types.sha256")==sha(proof/"types.sha256"), "Wrong type list")
    lib = []
    for dep in json.loads(read(proof/"lake-manifest.json"))["packages"]:
        root = (a.packages or proof/".lake/packages").resolve()/dep["name"]
        rev = subprocess.check_output(["git","-C",root,"rev-parse","HEAD"], text=True)
        check(rev.strip()==dep["rev"], "Wrong revision for "+dep["name"])
        path = root/".lake/build/lib/lean"
        check(path.is_dir() or dep["name"]=="Cli", "Missing "+str(path))
        if path.is_dir():
            check(not (path/"Applications.olean").exists(), "Unexpected application module")
            lib.append(path)
    env = os.environ.copy()
    for k in ("LEAN_PATH","LEAN_SRC_PATH","LEAN_SYSROOT","LEAN_OPTS","LEAN_ARGS"):
        env.pop(k,None)

    def run(args, wd, extra=()):
        env["LEAN_PATH"] = os.pathsep.join(map(str, [*extra,*lib]))
        r = subprocess.run([a.lean,*args],cwd=wd,env=env,capture_output=True,text=True,
                           encoding="utf8",errors="replace")
        txt = r.stdout+r.stderr
        check(not r.returncode and not re.search(r"warning:|error[:(]",txt), txt[:3000])
        return txt

    version = read(proof/"lean-toolchain").strip().split(":v")[-1]
    check("version "+version+"," in run(["--version"],proof), "Unexpected Lean version")
    app = here/"Applications.lean"
    src = read(app)
    check(not re.search(r"\b(sorry|admit|sorryAx|native_decide|axiom|unsafe|partial)\b",src),
          "Unexpected application proof token")
    names = ["Branching.Program.Paper.Encoded.Article."+s for s in re.findall(r"(?m)^theorem (\w+)",src)]
    check(len(names)==len(set(names))==6,"Expected six distinct application theorems")
    body = tools["term_source"](["Applications"],names) + "\n\n" + "".join(
        f"#check {n}\n#print axioms {n}\n" for n in names)
    with tempfile.TemporaryDirectory(prefix="apps-") as td:
        target = Path(td)
        out = target/"Applications.olean"
        text = run(["-j2","-o",out,app.name],here,[obj])
        check(not text.strip() and out.is_file() and src==read(app),"Application build changed or produced messages")
        (target/"Test.lean").write_text(body,encoding="utf8")
        txt = run(["-j2","Test.lean"],target,[target,obj])
        record("applications.log",txt)
        lines = re.findall(r"'([^'\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",txt)
        check([n for n,_ in lines]==names,"Missing application reports")
        for n,ax in lines:
            check(not ax or {s.strip() for s in ax.split(",")} <= {"propext","Classical.choice","Quot.sound"},
                  "Unexpected axiom for "+n)
        check(tools["term_rows"](target,names)==read(here/"applications.sha256"),"Changed application type")
        print("PASS 6 applications, 6 axiom reports, 6 matching types",flush=True)
        txt = run(["--run","KernelAudit.lean",obj,target],here)
        record("kernel.log",txt)
        check("PASS kernel replay" in txt, "Missing replay report")
        print(txt,end="",flush=True)
    result = subprocess.check_output([sys.executable,"-B","-X","utf8",here/"exact_test.py"],text=True)
    check(json.loads(result)==json.loads(read(here/"exact-test.json")), "Enumeration changed")
    print("PASS finite enumeration and threshold regression")

if __name__=="__main__":
    main()
