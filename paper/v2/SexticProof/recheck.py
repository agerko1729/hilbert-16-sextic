"""Offline verification against prebuilt dependencies. Normally use Lake.
Arguments: lean_executable packages_directory new_output_directory [jobs]
"""
import concurrent.futures as tasks
from graphlib import TopologicalSorter
from hashlib import sha256
from pathlib import Path
import json
import os
import re
import subprocess
import sys

here = Path(__file__).resolve().parent
sys.stdout.reconfigure(encoding="utf-8")
lean, pkg, out = (Path(a).resolve() for a in sys.argv[1:4])
version = subprocess.check_output([lean, "--version"], text=True).strip()
if "version 4.19.0" not in version:
    raise RuntimeError(version)
jobs = int(sys.argv[4]) if len(sys.argv)>4 else 4
out.mkdir(parents=True, exist_ok=False)
lib = out/"lib"
lib.mkdir()
manifest = json.loads((here/"lake-manifest.json").read_text("utf-8"))
deps = [pkg/q["name"]/".lake"/"build"/"lib"/"lean" for q in manifest["packages"]]
env = dict(os.environ, LEAN_PATH=os.pathsep.join(str(t) for t in [lib,*deps] if t.exists()))

def digest(f):
    return sha256((here/f).read_bytes()).hexdigest()

inputs = [path.relative_to(here).as_posix() for path in sorted((here/"Sextic").rglob("*.lean"))]
inputs.append("Sextic.lean")
audits = ["Audit.lean", "Statement.lean", "FullStatement.lean"]
other = ["Replay.lean", *audits, "lake-manifest.json","lean-toolchain","lakefile.toml","recheck.py"]
snapshot = {f:digest(f) for f in inputs + other}
mod = {path[:-5].replace("/","."):path for path in inputs}
graph = {name:re.findall(r"^import (Sextic(?:\.\w+)*)\s*$",(here/path).read_text("utf-8"),re.M)
         for name,path in mod.items()}
missing = set(mod)-{"Sextic"}-set(dep for ds in graph.values() for dep in ds)
if missing:
    raise RuntimeError(f"Modules missing from root imports: {missing}")

def run(*args):
    cmd = [lean,"--trust=0","-DautoImplicit=false","-DwarningAsError=true",*args]
    proc = subprocess.run(cmd,env=env,cwd=here,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                          encoding="utf-8",errors="replace")
    if proc.returncode:
        print(proc.stdout,flush=True)
        raise RuntimeError(f"Lean returned {proc.returncode} for {cmd[-1]}")
    return proc.stdout

def compile_module(name):
    src = mod[name]
    dst = (lib/src).with_suffix(".olean")
    dst.parent.mkdir(parents=True,exist_ok=True)
    output = run("-o",str(dst),src)
    if output.strip(): print(output, flush=True)

print(version, flush=True)
order = TopologicalSorter(graph)
order.prepare()
active = {}
n = 0
with tasks.ThreadPoolExecutor(jobs) as pool:
    while order.is_active():
        for name in order.get_ready():
            active[pool.submit(compile_module,name)] = name
        done,_ = tasks.wait(active,return_when=tasks.FIRST_COMPLETED)
        for f in done:
            f.result()
            name = active.pop(f)
            order.done(name)
            n += 1
            print(f"{n}/{len(mod)} {name}",flush=True)

audit = "\n".join(f + "\n" + run(f) for f in audits)
checks = re.findall(r"'(\S+)' depends on axioms:\s*\[([^\]]+)\]",audit)
expected = {t for f in audits for t in
            re.findall(r"^#print axioms (\S+)", (here/f).read_text("utf-8"), re.M)}
required = {"Sextic.theorem_1_1", "Sextic.exact_nested", "Sextic.sextic", "nested_trajectories"}
if {name for name,_ in checks} != expected or not required <= expected:
    raise ValueError("Incomplete axiom report.")
for name, axioms in checks:
    if set(re.findall(r"[\w.]+",axioms))-{"propext","Classical.choice","Quot.sound"}:
        raise ValueError(f"Unexpected axiom in {name}: {axioms}")
print("Axiom audit passed. Replaying declarations.",flush=True)
replay = run("--run","Replay.lean")
if f"in {len(mod)} project modules." not in replay:
    raise ValueError(replay)
print(replay,flush=True)
for path,h in snapshot.items():
    if digest(path)!=h:
        raise RuntimeError("Changed during build: "+path)
(out/"verification.txt").write_text("\n".join([version,"",
    "All project modules compiled from source with --trust=0, -DautoImplicit=false,",
    "and -DwarningAsError=true. The external dependencies are trusted.","",
    "Replay",replay,"Statement and axiom audit",audit,"SHA-256 source digests",
    *(f"{h}  {path}" for path,h in snapshot.items()),""]),encoding="utf-8")

