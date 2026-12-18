"""Check the three files against a separate, already built Lean workspace."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

here = Path(__file__).resolve().parent
ap = argparse.ArgumentParser(description=__doc__)
ap.add_argument("workspace", type=Path, help="directory containing .lake/packages")
root = ap.parse_args().workspace.resolve()
def read(p):
    return p.read_text(encoding="utf-8-sig").strip()

if read(root / "lean-toolchain") != read(here / "lean-toolchain"):
    raise SystemExit("lean-toolchain mismatch")
dirs = []
for pkg in json.loads(read(here / "lake-manifest.json"))["packages"]:
    src = root / ".lake/packages" / pkg["name"]
    rev = subprocess.check_output(["git", "-C", str(src), "rev-parse", "HEAD"],
                                  text=True).strip()
    if rev != pkg["rev"]:
        raise SystemExit(f'{pkg["name"]} revision mismatch: {rev}')
    if pkg["name"] == "mathlib":
        print("mathlib", rev, flush=True)
    dirs.append(str(src / ".lake/build/lib/lean"))
with tempfile.TemporaryDirectory(prefix="sphere-statements-") as td:
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([td, *dirs]))
    def run(*args):
        subprocess.run(["lean", "-j4", *args], cwd=here, env=env, check=True)
    run("--version")
    for stem in ("SphereSpace", "SphereStatements", "SphereFinite", "SphereAudit", "SphereAssembly"):
        src = stem + ".lean"
        print(src, hashlib.sha256((here / src).read_bytes()).hexdigest(), flush=True)
        run("-j2", "-o", str(Path(td) / (stem + ".olean")), src)
print("Statement and conditional assembly checks passed.")
