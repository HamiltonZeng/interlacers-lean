"""Rebuild all project modules, replay them and inspect every exported proof.
Uses only Python 3.9+ standard library, Lean, Lake and the locked dependencies.
Use --fetch on the first run in a fresh checkout to get selected mathlib artifacts.
"""
from pathlib import Path
import os
import sys
import re
import subprocess
import tempfile
import hashlib

ROOT = Path(__file__).resolve().parent
os.chdir(ROOT)
os.environ["PATH"] = str(Path.home()/".elan"/"bin") + os.pathsep + os.environ["PATH"]


def run(*args, quiet=False):
    print("$", *args, flush=True)
    p = subprocess.run(args, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if p.returncode or not quiet:
        print(p.stdout.rstrip(), flush=True)
    p.check_returncode()
    return p.stdout


def check(cond, msg):
    if not cond:
        raise SystemExit(msg)


run("lean", "--version")
run("lake", "--version")
files = sorted(Path("SAC").glob("*.lean"))
modules = {"SAC." + f.stem for f in files}
exposed = set(re.findall(r'(?m)^(?:public )?import (SAC\.\w+)',Path("SAC.lean").read_text()))
check(modules and modules == exposed, "Project imports do not match source modules")
deps = set()
names = []
for f in files:
    text = f.read_text()
    deps.update(re.findall(r'(?m)^(?:public )?import (Mathlib\.[\w.]+)',text))
    names.extend("SAC."+n for n in re.findall(r"(?m)^(?:theorem|lemma)\s+([\w']+)",text))
    check(not re.search(r'\b(?:sorry|admit|sorryAx|native_decide|unsafe|axiom)\b',text),
          f"Unexpected proof bypass or axiom in {f}")
check(len(set(names)) == len(names) and len(names)>0, "Unexpected declaration list")
targets = ["SAC.connected_pole_removal", "SAC.theorem_3_1", "SAC.rayleigh_sos_length"]
check(set(targets) <= set(names), "Missing main claims")
if "--fetch" in sys.argv:
    run("lake","exe","cache","get",*sorted(deps),quiet=True)

out = run("lake","build",quiet=True)
check("Build completed successfully" in out, "Missing Lake success signal")
print(out.strip().splitlines()[-1])
for line in out.splitlines():
    if line.startswith("warning: SAC"):
        print(line)
replay = run("lake","env","leanchecker","-v","SAC")
seen = set(re.findall(r"(?m)^replaying ([\w.]+)",replay))
check(seen==modules|{"SAC"}, "Missing or unexpected modules. Use a fresh project build.")
# 'import SAC' checks that the declarations are exported through the package root.
with tempfile.TemporaryDirectory(prefix="sac-lean-") as d:
    auditfile=Path(d)/"Audit.lean"
    auditfile.write_text("import SAC\n" + "".join("#check "+name+"\n" for name in targets)
                         + "".join("#print axioms "+name+"\n" for name in names))
    raw = subprocess.run(["lake","env","lean", str(auditfile)],text=True,
                         stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    print(raw.stdout.rstrip())
    raw.check_returncode()
allowed={"propext","Classical.choice","Quot.sound"}
for name in names:
    m = re.search(re.escape("'"+name+"' depends on axioms: ")+r"\[([^\]]*)\]",raw.stdout)
    if m:
        actual = {x.strip() for x in m[1].split(",") if x.strip()}
        check(actual <= allowed, f"Unexpected dependency {actual-allowed} in {name}")
    else:
        check("'"+name+"' does not depend on any axioms" in raw.stdout,
              f"No axiom report found for {name}")
print(f"OK: {len(names)} exported theorem/lemma declarations in {len(modules)} source modules")
print("No unlisted axioms in those declarations. Kernel replay covered SAC modules only.")
print("SHA256")
for path in [Path("lean-toolchain"),Path("lakefile.toml"),Path("lake-manifest.json"),Path("SAC.lean"),*files]:
    print(hashlib.sha256(path.read_bytes()).hexdigest(),path)
